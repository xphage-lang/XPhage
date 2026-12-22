// xphage_sema — capsule (split from semantic_analyzer.cpp, structural refactor 2026-12-22)
#include <cctype>
#include <climits>
#include "trait_expand.hpp"
#include "semantic_analyzer.hpp"
#include "sema_detail.hpp"
#include "xphage/fn_type.hpp"
#include <sstream>
#include <unordered_set>
#include <algorithm>
#include <functional>
#include <fstream>

namespace xphage::sema {

using diag::Diagnostic;
using diag::Severity;
using namespace detail;



// ── Lysogen Phase 2: capsule ownership helpers ───────────────

void SemanticAnalyzer::capsule_escape_error(const Span& span,
                                            const std::string& what) {
    std::string name = capsule_names_.empty() ? "" : capsule_names_.back();
    error("XP3009", span,
          what + " escapes capsule" +
              (name.empty() ? std::string() : " `" + name + "`") +
              ": aggregates allocated inside a capsule are released "
              "in bulk when the capsule ends",
          7,
          "compute a scalar result inside the capsule and store "
          "that, beam the value inside the capsule, or move the "
          "allocation outside the capsule and mutate it there");
}

int SemanticAnalyzer::root_capsule_depth(const ASTNodePtr& expr) {
    std::string root = root_name_of(expr);
    if (root.empty()) return capsule_depth_;
    if (auto* sym = symtab_.lookup(root)) return sym->capsule_depth;
    return 0; // global / unknown: shallower than any capsule
}

int SemanticAnalyzer::value_capsule_depth(const ASTNodePtr& expr) {
    if (!expr) return 0;
    switch (expr->kind) {
        case NodeKind::SpawnExpr:
        case NodeKind::TupleExpr:
        case NodeKind::CallExpr:
        case NodeKind::LambdaExpr:
            return capsule_depth_;
        case NodeKind::BinaryOp:
            return expr->value == "+" ? capsule_depth_ : 0;
        case NodeKind::Identifier:
        case NodeKind::MemberExpr:
        case NodeKind::IndexExpr:
            return root_capsule_depth(expr);
        default:
            return 0; // literal / scalar expression
    }
}

ASTNodePtr SemanticAnalyzer::visible_lambda_of(
    const ASTNodePtr& expr) {
    if (!expr) return nullptr;
    if (expr->kind == NodeKind::LambdaExpr) return expr;
    if (expr->kind == NodeKind::Identifier) {
        if (auto* sym = symtab_.lookup(expr->value))
            return sym->lambda_literal;
        return nullptr;
    }
    if (expr->kind == NodeKind::MemberExpr)
        return closure_field_lambda_of(expr);
    if (expr->kind == NodeKind::CallExpr)
        return returned_lambda_of(expr);
    return nullptr;
}

void SemanticAnalyzer::note_alloc_binding(const Symbol& sym) {
    if (sym.kind != SymbolKind::Variable || sym.is_parameter) return;
    if (sym.type.empty() || sym.type == "auto" || lys_is_scalar(sym.type))
        return;
    // Stdlib bindings are not the user's allocation decisions.
    if (sym.declared_at.file.find("/library/") != std::string::npos)
        return;
    AllocEntry e;
    e.site_var = "a" + std::to_string(alloc_entries_.size());
    e.pulse = current_fn_name_.empty() ? "<top-level>" : current_fn_name_;
    e.name = sym.name;
    e.type = fntype::strip_qualifiers(sym.type);
    e.line = sym.declared_at.line;
    e.cls = sym.is_global_storage ? "global-escape"
          : sym.capsule_depth > 0 ? "capsule"
                                  : "no-escape";
    if (sym.is_global_storage) e.region = "global";
    else if (sym.capsule_depth > 0) {
        std::string nm = (size_t)sym.capsule_depth <= capsule_names_.size()
            ? capsule_names_[sym.capsule_depth - 1] : "";
        e.region = "capsule:" + (nm.empty() ? std::string("<unnamed>") : nm) +
                   "@" + std::to_string(sym.capsule_depth);
    } else e.region = "caller";
    alloc_entries_.push_back(std::move(e));
}

void SemanticAnalyzer::note_alloc_escape(const ASTNodePtr& expr,
                                         const std::string& cls) {
    if (!expr) return;
    std::string root = root_name_of(expr);
    if (root.empty()) return;
    // Upgrade the most recent binding of this name in this pulse;
    // capsule bindings keep their class (escape is XP3009 there).
    for (auto it = alloc_entries_.rbegin(); it != alloc_entries_.rend(); ++it) {
        if (it->name == root &&
            it->pulse == (current_fn_name_.empty() ? "<top-level>"
                                                  : current_fn_name_)) {
            if (it->cls == "no-escape") it->cls = cls;
            return;
        }
    }
}

std::string SemanticAnalyzer::build_allocation_report() const {
    static const std::unordered_map<std::string, std::string> kStrategy = {
        {"no-escape",     "deterministic free at scope exit"},
        {"capsule",       "arena, bulk release at capsule exit"},
        {"caller-escape", "ownership transfer to caller"},
        {"global-escape", "owned heap allocation"},
        {"thread-escape", "owned transfer to task"},
        {"ffi-escape",    "FFI boundary"},
    };
    std::string out = "XPhage allocation report (Lysogen Phase 2)\n";
    // Inferred region signatures (region polymorphism): each
    // aggregate parameter is quantified over its own region
    // r<i> (self is rself); the result region, allocation and
    // storing effects are inferred from the body — no lifetime
    // annotation is written or needed. Unknown summaries
    // (extern/closure boundaries) are named as trusted
    // boundaries instead of passing silently. Stdlib pulses
    // are omitted: they are not the user's region decisions.
    {
        auto region_line = [&](const std::string& name,
                               const PulseSummary& sum, bool is_method) {
            if (sum.decl_file.find("/library/") != std::string::npos)
                return;
            std::string line = "  pulse " + name + ":";
            std::vector<std::string> vars;
            if (is_method) vars.push_back("rself");
            for (size_t i = 0; i < sum.param_types.size(); i++)
                if (!lys_is_scalar(sum.param_types[i]))
                    vars.push_back("r" + std::to_string(i));
            if (!vars.empty()) {
                line += " forall";
                for (auto& v : vars) line += " " + v;
                line += ".";
            }
            line += " (";
            bool first = true;
            if (is_method) { line += "self@rself"; first = false; }
            for (size_t i = 0; i < sum.param_types.size(); i++) {
                if (!first) line += ", ";
                first = false;
                line += sum.param_types[i];
                if (!lys_is_scalar(sum.param_types[i]))
                    line += "@r" + std::to_string(i);
            }
            line += ") -> " +
                (sum.return_type.empty() ? std::string("void")
                                         : sum.return_type);
            if (!lys_is_scalar(sum.return_type)) {
                std::vector<std::string> srcs;
                if (sum.return_region_caller) srcs.push_back("caller");
                for (int idx : sum.return_region_params)
                    srcs.push_back("r" + std::to_string(idx));
                if (sum.return_region_self) srcs.push_back("rself");
                if (sum.return_region_global) srcs.push_back("global");
                if (sum.return_region_unknown || srcs.empty())
                    srcs.push_back("unknown");
                line += "@";
                for (size_t i = 0; i < srcs.size(); i++)
                    line += (i ? "+" : "") + srcs[i];
            }
            if (!sum.known) line += "  [region unknown: trusted boundary]";
            else {
                if (sum.allocates_aggregate) line += "  [allocates]";
                if (!sum.stores_params.empty()) {
                    line += "  [stores";
                    for (int idx : sum.stores_params)
                        line += " r" + std::to_string(idx);
                    line += "]";
                }
                if (sum.stores_self) line += "  [stores rself]";
                for (auto& kv : sum.stores_params_into)
                    for (int tj : kv.second)
                        line += "  [stores r" + std::to_string(kv.first) +
                                " into " +
                                (tj == -1 ? std::string("rself")
                                          : "r" + std::to_string(tj)) +
                                "]";
                for (auto& kv : sum.stores_params_via_closure)
                    for (auto& pr : kv.second)
                        line += "  [stores r" +
                                std::to_string(kv.first) +
                                " via closure r" +
                                std::to_string(pr.first) + "]";
                if (sum.return_lambda)
                    line += "  [returns closure]";
                if (sum.return_param_field_param >= 0)
                    line += "  [returns closure field r" +
                            std::to_string(
                                sum.return_param_field_param) +
                            "." + sum.return_param_field_name +
                            "]";
                if (!sum.return_self_field_name.empty())
                    line += "  [returns closure field rself." +
                            sum.return_self_field_name + "]";
                if (sum.calls_unknown)
                    line += "  [calls unknown region boundary]";
            }
            out += line + "\n";
        };
        std::vector<std::string> names;
        for (auto& kv : pulse_summaries_) names.push_back(kv.first);
        std::sort(names.begin(), names.end());
        std::set<std::string> seen_bare;
        for (auto& name : names) {
            // Realm-qualified and bare alias share one summary;
            // print the qualified name once.
            size_t cc = name.rfind("::");
            std::string bare = cc == std::string::npos
                ? name : name.substr(cc + 2);
            if (cc == std::string::npos) {
                bool qualified_exists = false;
                for (auto& other : names)
                    if (other.size() > bare.size() + 2 &&
                        other.compare(other.size() - bare.size(),
                                      bare.size(), bare) == 0 &&
                        other[other.size() - bare.size() - 1] == ':' )
                        qualified_exists = true;
                if (qualified_exists) continue;
            }
            if (!seen_bare.insert(name).second) continue;
            if (method_sigs_.count(name)) continue; // printed below
            region_line(name, pulse_summaries_.at(name), false);
        }
        std::vector<std::string> mnames;
        for (auto& kv : method_sigs_) mnames.push_back(kv.first);
        std::sort(mnames.begin(), mnames.end());
        for (auto& name : mnames) {
            auto& mi = method_sigs_.at(name);
            if (!mi.summary.known && mi.summary.decl_file.empty())
                continue;
            region_line(name, mi.summary, !mi.is_assoc);
        }
    }
    if (alloc_entries_.empty()) {
        out += "  no aggregate bindings\n";
        return out;
    }
    std::unordered_map<std::string, int> counts;
    for (auto& e : alloc_entries_) {
        counts[e.cls]++;
        out += "  " + e.pulse + "  " + e.name + ": " + e.type +
               "  line " + std::to_string(e.line) + "  " + e.cls +
               "  -> " + kStrategy.at(e.cls) +
               "  region=" + e.region +
               "  site=" + e.site_var + "\n";
    }
    out += "  summary:";
    for (auto& cls : {"no-escape", "capsule", "caller-escape",
                      "global-escape", "thread-escape", "ffi-escape"})
        if (counts[cls])
            out += " " + std::string(cls) + "=" +
                   std::to_string(counts[cls]);
    out += "\n";
    return out;
}

// ── Lysogen Phase 6: Echo + FFI safety ───────────────────────
// Research basis (cited in the Lysogen design doc, section 23):
// structured concurrency (Smith 2018; OpenJDK JEP 505/525),
// Send/Sync data-race freedom (Rust Reference), reference
// capabilities (Pony: only iso/val/tag cross an actor boundary),
// message passing (Hoare CSP), FFI contracts (Rustonomicon;
// design-by-contract). Ideas reimplemented in XPhage's own
// style: snapshot capture is the Send path, immutable globals
// the Sync path, and the compiler — not annotations — decides.
//
// XP3015: a task/Echo child touches a mutable global or flux.
//   The parent may write it concurrently: that is exactly a
//   data race (concurrent access, one write, no ordering).
// XP3016: a task/Echo child captures a ref/mut_ref alias or a
//   raw pointer from the parent. A snapshot copy would be safe;
//   an alias into parent storage is mutable sharing.
// XP3017: an FFI contract is malformed, or a call site provably
//   violates it (literal null into nonnull, negative length).
// XP3018: warning — a pointer/callback extern with no contract.
// Honest limits: a closure forwarded through a parameter, a
// method call's body, and foreign code behind a contract are
// trusted boundaries; stdlib modules are the trusted
// implementation layer (their shared state is synchronized by
// design), exactly as in the Phase 4 trust zones.
void SemanticAnalyzer::check_echo_ffi_safety(const Program& prog) {
    auto is_stdlib_file = [](const std::string& p) {
        std::string s = p;
        for (auto& c : s) if (c == '\\') c = '/';
        auto pos = s.rfind("/library/");
        if (pos == std::string::npos) return false;
        std::string rest = s.substr(pos + 9);
        auto slash = rest.find('/');
        if (slash == std::string::npos) return false;
        return rest == rest.substr(0, slash) + "/" +
                           rest.substr(0, slash) + ".xh";
    };
    auto is_raw_ptr = [](const std::string& t) {
        return t.find("*mut") != std::string::npos ||
               t.find("*const") != std::string::npos;
    };

    // Collect pulse bodies and extern declarations (bare names;
    // realm members also register under their bare name, the
    // same approximation pass 1 uses). Methods also register
    // under `Type::name` with their receiver type, so a child
    // task calling `w.go()` can be followed into the method body
    // (a flux touch or thread(main) FFI call hidden in a method
    // is the same race as one written inline).
    struct PulseInfo {
        ASTNodePtr node;
        std::string self_type;
        std::vector<std::pair<std::string, std::string>> params;
        std::vector<std::string> tparams;
        std::string ret;
    };
    std::unordered_map<std::string, PulseInfo> pulses;
    std::unordered_map<std::string, PulseInfo> methods;
    std::unordered_map<std::string, std::vector<PulseInfo>> methods_by_name;
    std::unordered_map<std::string, ASTNodePtr> externs;
    std::function<void(const ASTNodePtr&, const std::string&)> collect =
        [&](const ASTNodePtr& n, const std::string& self_type) {
            if (!n) return;
            if ((n->kind == NodeKind::PulseDecl ||
                 n->kind == NodeKind::AsyncPulseDecl ||
                 n->kind == NodeKind::MethodDecl) && !n->value.empty()) {
                PulseInfo info;
                info.node = n;
                info.self_type = self_type;
                info.ret = n->extra2;
                for (auto& c : n->children) {
                    if (!c) continue;
                    if (c->kind == NodeKind::FieldDecl && !c->value.empty())
                        info.params.push_back({c->value, c->extra});
                    if (c->kind == NodeKind::TypeParamDecl && !c->value.empty())
                        info.tparams.push_back(c->value);
                }
                if (!self_type.empty()) {
                    std::string key = self_type + "::" + n->value;
                    if (!methods.count(key)) {
                        methods[key] = info;
                        methods_by_name[n->value].push_back(info);
                    }
                }
                if (!pulses.count(n->value)) pulses[n->value] = info;
            }
            if (n->kind == NodeKind::ExternDecl && !n->value.empty())
                if (!externs.count(n->value)) externs[n->value] = n;
            if (n->kind == NodeKind::ImplDecl) {
                std::string recv = n->extra.substr(0, n->extra.find('<'));
                size_t cc = recv.rfind("::");
                if (cc != std::string::npos) recv = recv.substr(cc + 2);
                for (auto& c : n->children) collect(c, recv);
                return;
            }
            if (n->kind == NodeKind::RealmDecl ||
                n->kind == NodeKind::Block)
                for (auto& c : n->children) collect(c, self_type);
        };
    for (auto& n : prog) collect(n, "");

    // ── FFI contract validation (XP3017 / XP3018) ──
    struct Clause { std::string name; std::vector<std::string> args; };
    auto parse_contract = [](const std::string& s) {
        std::vector<Clause> out;
        size_t i = 0;
        while (i < s.size()) {
            size_t semi = s.find(';', i);
            std::string part = s.substr(
                i, semi == std::string::npos ? std::string::npos : semi - i);
            i = semi == std::string::npos ? s.size() : semi + 1;
            if (part.empty()) continue;
            Clause cl;
            size_t lp = part.find('(');
            cl.name = part.substr(0, lp);
            if (lp != std::string::npos && part.back() == ')') {
                std::string inside = part.substr(lp + 1, part.size() - lp - 2);
                size_t j = 0;
                while (j < inside.size()) {
                    size_t comma = inside.find(',', j);
                    std::string a = inside.substr(
                        j, comma == std::string::npos ? std::string::npos
                                                      : comma - j);
                    if (!a.empty()) cl.args.push_back(a);
                    j = comma == std::string::npos ? inside.size() : comma + 1;
                }
            }
            out.push_back(cl);
        }
        return out;
    };
    std::unordered_map<std::string, std::vector<Clause>> contracts;
    std::unordered_map<std::string, std::vector<std::string>> extern_params;
    for (auto& [name, decl] : externs) {
        std::vector<std::pair<std::string, std::string>> params;
        for (auto& c : decl->children)
            if (c && c->kind == NodeKind::FieldDecl)
                params.push_back({c->value, c->extra});
        for (auto& p : params) extern_params[name].push_back(p.first);
        auto param_type = [&](const std::string& pn) -> std::string {
            for (auto& p : params) if (p.first == pn) return p.second;
            return "";
        };
        auto cit = decl->attrs.find("ffi_contract");
        if (cit == decl->attrs.end()) {
            bool risky = is_raw_ptr(decl->extra2);
            for (auto& p : params)
                // A callback of the wrong shape is already XP2076;
                // do not mask it with a contract warning.
                if (is_raw_ptr(p.second) ||
                    fntype::is_c_callback_type(
                        fntype::strip_qualifiers(p.second)))
                    risky = true;
            if (risky && !is_stdlib_file(decl->span.file))
                warning("XP3018", decl->span,
                        "extern pulse `" + name +
                            "` crosses a pointer or callback with no "
                            "FFI contract",
                        (uint32_t)name.size(),
                        "declare the boundary, e.g. `contract { "
                        "nonnull(p) length(p, n) owner(caller) "
                        "free(none) thread(safe) callback(scoped) }` "
                        "after the signature");
            continue;
        }
        auto clauses = parse_contract(cit->second);
        contracts[name] = clauses;
        auto bad = [&](const std::string& what) {
            error("XP3017", decl->span,
                  "FFI contract of extern pulse `" + name + "`: " + what,
                  (uint32_t)name.size(),
                  "clauses are nonnull(p), nullable(p), length(p, n), "
                  "owner(caller|callee|shared), free(caller|callee|"
                  "none), thread(safe|unsafe|main), callback(scoped|"
                  "stored|none), encoding(utf8|bytes|ascii)");
        };
        for (auto& cl : clauses) {
            if (cl.name == "nonnull" || cl.name == "nullable") {
                if (cl.args.size() != 1 || param_type(cl.args[0]).empty())
                    bad("`" + cl.name + "` must name one parameter");
                else if (!is_raw_ptr(param_type(cl.args[0])) &&
                         fntype::strip_qualifiers(param_type(cl.args[0])) != "str")
                    bad("`" + cl.name + "(" + cl.args[0] +
                        ")` names a parameter that is not a pointer or str");
            } else if (cl.name == "length") {
                if (cl.args.size() != 2)
                    bad("`length` takes (buffer, length) parameters");
                else {
                    std::string bt = param_type(cl.args[0]);
                    std::string lt = fntype::strip_qualifiers(
                        param_type(cl.args[1]));
                    if (bt.empty() || lt.empty())
                        bad("`length` names an unknown parameter");
                    else if (!is_raw_ptr(bt) &&
                             fntype::strip_qualifiers(bt) != "str")
                        bad("`length` buffer `" + cl.args[0] +
                            "` is not a pointer or str parameter");
                    else if (lt != "int" && lt != "usize" && lt != "isize" &&
                             lt != "u64" && lt != "i64" && lt != "u32" &&
                             lt != "i32")
                        bad("`length` count `" + cl.args[1] +
                            "` is not an integer parameter");
                }
            } else if (cl.name == "owner") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "caller" && cl.args[0] != "callee" &&
                     cl.args[0] != "shared"))
                    bad("`owner` must be caller, callee or shared");
            } else if (cl.name == "free") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "caller" && cl.args[0] != "callee" &&
                     cl.args[0] != "none"))
                    bad("`free` must be caller, callee or none");
            } else if (cl.name == "thread") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "safe" && cl.args[0] != "unsafe" &&
                     cl.args[0] != "main"))
                    bad("`thread` must be safe, unsafe or main");
            } else if (cl.name == "callback") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "scoped" && cl.args[0] != "stored" &&
                     cl.args[0] != "none"))
                    bad("`callback` must be scoped, stored or none");
                else if (cl.args[0] != "none") {
                    bool has_cb = false;
                    for (auto& p : params)
                        if (fntype::contains_fn_type(p.second)) has_cb = true;
                    if (!has_cb)
                        bad("`callback(" + cl.args[0] +
                            ")` but no parameter is a callback");
                }
            } else if (cl.name == "encoding") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "utf8" && cl.args[0] != "bytes" &&
                     cl.args[0] != "ascii"))
                    bad("`encoding` must be utf8, bytes or ascii");
            } else {
                bad("unknown clause `" + cl.name + "`");
            }
        }
    }

    // ── Echo / task Send+Sync proof (XP3015/16/19, XP3017) ──
    // Two-bit structural summary per type, inferred, never
    // annotated (Rust Reference auto-trait shape): Send = a
    // snapshot may cross into a child task; Sync = sharing is
    // safe (a closure environment shared between tasks, a work
    // closure invoked concurrently, an immutable global).
    // Scalars/str are both; a raw pointer is neither; `ref T`
    // is Send/Sync iff T is Sync; `mut_ref T` is Send iff T is,
    // never Sync; collections/tuples/forge/enum iff every part
    // is, with generic arguments substituted into fields; a
    // closure type is Send but not Sync (its environment box is
    // shared by snapshot copies and may mutate captures — a
    // literal closure is judged by its actual captures below).
    // A top-level ref/mut_ref capture is XP3016 regardless of
    // Sync: a detached child may outlive the borrowed frame.
    struct Binding {
        std::string type;
        ASTNodePtr lambda; // set when bound directly to a closure literal
        std::shared_ptr<std::unordered_map<std::string, Binding>> lambda_scope;
        bool is_param = false;
    };
    using Scope = std::unordered_map<std::string, Binding>;
    // Spawn callees, work-closure argument index, and whether
    // the work closure is invoked concurrently from several
    // tasks (then its captures must be Sync, not merely Send).
    struct SpawnSite { size_t arg; bool shared; };
    static const std::unordered_map<std::string, SpawnSite> kSpawn = {
        {"task_spawn", {0, false}}, {"echo_spawn", {0, false}},
        {"echo_spawn_cancellable", {0, false}},
        {"echo_str_spawn", {0, false}},
        {"echo_str_spawn_cancellable", {0, false}},
        {"echo_float_spawn", {0, false}},
        {"echo_float_spawn_cancellable", {0, false}},
        {"echo_bool_spawn", {0, false}},
        {"echo_bool_spawn_cancellable", {0, false}},
        {"echo_agg_spawn", {0, false}},
        {"echo_agg_spawn_cancellable", {0, false}},
        {"task_map_int", {1, true}},
        {"echo_scope_spawn", {1, false}},
        {"http_server_serve_concurrent", {1, true}},
    };

    struct TypeDecl {
        std::vector<std::string> tparams;
        std::vector<std::pair<std::string, std::string>> fields; // name, type
    };
    std::unordered_map<std::string, TypeDecl> type_decls;
    {
        std::function<void(const ASTNodePtr&)> collect_types =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                if ((n->kind == NodeKind::ForgeDecl ||
                     n->kind == NodeKind::EnumDecl) && !n->value.empty() &&
                    !type_decls.count(n->value)) {
                    TypeDecl td;
                    for (auto& c : n->children) {
                        if (!c) continue;
                        if (c->kind == NodeKind::TypeParamDecl)
                            td.tparams.push_back(c->value);
                        else if (n->kind == NodeKind::ForgeDecl &&
                                 c->kind == NodeKind::FieldDecl &&
                                 !c->extra.empty())
                            td.fields.push_back({c->value, c->extra});
                        else if (n->kind == NodeKind::EnumDecl &&
                                 c->kind == NodeKind::EnumVariant)
                            for (size_t i = 0; i < c->children.size(); i++)
                                if (c->children[i] &&
                                    !c->children[i]->extra.empty())
                                    td.fields.push_back(
                                        {c->value + "[" + std::to_string(i) + "]",
                                         c->children[i]->extra});
                    }
                    type_decls[n->value] = td;
                }
                for (auto& c : n->children) collect_types(c);
            };
        for (auto& n : prog) collect_types(n);
    }
    // Global/const/flux declared types, for immutable-global
    // Sync judgement and type inference.
    std::unordered_map<std::string, std::string> global_types;
    {
        std::function<void(const ASTNodePtr&)> collect_globals =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                if ((n->kind == NodeKind::ConstDecl ||
                     n->kind == NodeKind::FluxDecl ||
                     n->kind == NodeKind::GlobalDecl ||
                     n->kind == NodeKind::AtomDecl ||
                     n->kind == NodeKind::ShadowDecl) &&
                    !n->value.empty() && !n->extra.empty() &&
                    !global_types.count(n->value))
                    global_types[n->value] = n->extra;
                if (n->kind == NodeKind::RealmDecl ||
                    n->kind == NodeKind::Block)
                    for (auto& c : n->children) collect_globals(c);
            };
        for (auto& n : prog) collect_globals(n);
    }

    struct Summary {
        bool send = true, sync = true;
        std::string send_why, sync_why;
    };
    std::unordered_map<std::string, Summary> summary_memo;
    std::function<Summary(const std::string&, std::set<std::string>&, bool&)>
        summarize = [&](const std::string& raw, std::set<std::string>& visiting,
                        bool& cycle_hit) -> Summary {
        std::string t = fntype::trim(raw);
        Summary s;
        if (t.empty() || t == "auto") return s; // unknown: trusted leaf
        auto memo = summary_memo.find(t);
        if (memo != summary_memo.end()) return memo->second;
        std::string q = qualifier_of(t);
        if (q == "ref" || q == "mut_ref" || q == "own") {
            Summary inner = summarize(fntype::strip_qualifiers(t), visiting,
                                      cycle_hit);
            if (q == "own") return inner;
            if (q == "ref") {
                s.send = s.sync = inner.sync;
                if (!inner.sync) {
                    s.send_why = "`ref` is Send only if its referent is Sync: " +
                                 inner.sync_why;
                    s.sync_why = inner.sync_why;
                }
            } else {
                s.send = inner.send;
                s.send_why = inner.send_why;
                s.sync = false;
                s.sync_why = "`mut_ref` is exclusive access and is never Sync";
            }
            return s;
        }
        if (fntype::is_fn_type(t)) {
            s.sync = false;
            s.sync_why = "a closure environment is shared by snapshot "
                         "copies and may mutate its captures";
            return s;
        }
        if (is_raw_ptr(t)) {
            s.send = s.sync = false;
            s.send_why = s.sync_why =
                "a raw pointer has no ownership or synchronization";
            return s;
        }
        if (t == "flux" || t.compare(0, 5, "flux ") == 0 ||
            t.compare(0, 5, "flux<") == 0) {
            s.send = s.sync = false;
            s.send_why = s.sync_why =
                "`flux` is unsynchronized shared mutable state";
            return s;
        }
        auto combine = [&](const std::vector<std::pair<std::string, std::string>>& parts,
                           const std::string& head) {
            for (auto& [label, pt] : parts) {
                Summary p = summarize(pt, visiting, cycle_hit);
                if (!p.send && s.send) {
                    s.send = false;
                    s.send_why = label + " of `" + head + "` is not Send: " +
                                 p.send_why;
                }
                if (!p.sync && s.sync) {
                    s.sync = false;
                    s.sync_why = label + " of `" + head + "` is not Sync: " +
                                 p.sync_why;
                }
            }
        };
        bool memoize = true;
        if (t.size() >= 2 && t.front() == '(' && t.back() == ')') {
            std::vector<std::pair<std::string, std::string>> parts;
            auto elems = fntype::split_top_level(t.substr(1, t.size() - 2));
            for (size_t i = 0; i < elems.size(); i++)
                parts.push_back({"element " + std::to_string(i), elems[i]});
            combine(parts, t);
        } else if (t.size() >= 2 && t.front() == '[' && t.back() == ']') {
            std::string inner = t.substr(1, t.size() - 2);
            size_t semi = inner.rfind(';');
            if (semi != std::string::npos) inner = inner.substr(0, semi);
            combine({{"element", inner}}, t);
        } else {
            std::string head;
            auto targs = split_type_args(t, head);
            std::string bare = bare_type_name(head);
            auto dit = type_decls.find(head);
            if (dit == type_decls.end()) dit = type_decls.find(bare);
            if (dit != type_decls.end()) {
                if (!visiting.insert(t).second) {
                    cycle_hit = true; // coinductive: recursive type
                    return s;
                }
                std::vector<std::pair<std::string, std::string>> parts;
                for (auto& [fname, ftype] : dit->second.fields)
                    parts.push_back(
                        {"field `" + fname + "`",
                         substitute_type_words(ftype, dit->second.tparams, targs)});
                bool before = cycle_hit;
                combine(parts, bare);
                visiting.erase(t);
                memoize = (cycle_hit == before);
            } else if (!targs.empty()) {
                // Vec/Map/Set/Option/Result and unknown generics:
                // the summary is the conjunction of the arguments.
                std::vector<std::pair<std::string, std::string>> parts;
                for (size_t i = 0; i < targs.size(); i++)
                    parts.push_back({"type argument " + std::to_string(i),
                                     targs[i]});
                combine(parts, bare);
            }
            // else: scalar/str/unknown opaque or generic parameter:
            // a trusted leaf (generic instantiation is checked at
            // spawn-capturing call sites below).
        }
        if (memoize && !cycle_hit) summary_memo[t] = s;
        return s;
    };
    auto summary_of = [&](const std::string& t) {
        std::set<std::string> visiting;
        bool cycle = false;
        return summarize(t, visiting, cycle);
    };
    auto mutable_global = [&](const std::string& name) {
        auto* sym = symtab_.lookup(name);
        return sym && sym->kind == SymbolKind::Variable &&
               sym->is_global_storage && sym->is_mutable;
    };
    // Best-effort type of an expression in a scope, for binding
    // inference: `shadow p = &x`, `shadow h = make()`,
    // `shadow q = job.work`, `shadow e = xs[0]` must carry a
    // type the summary can judge, not fall back to trusted.
    std::function<std::string(const ASTNodePtr&, const Scope&)> infer_type =
        [&](const ASTNodePtr& e, const Scope& scope) -> std::string {
        if (!e) return "";
        switch (e->kind) {
            case NodeKind::IntLit: return "int";
            case NodeKind::FloatLit: return "float";
            case NodeKind::BoolLit: return "bool";
            case NodeKind::StringLit:
            case NodeKind::FStringLit: return "str";
            case NodeKind::CharLit: return "char";
            case NodeKind::Identifier: {
                auto it = scope.find(e->value);
                if (it != scope.end() && !it->second.type.empty())
                    return it->second.type;
                auto g = global_types.find(e->value);
                return g == global_types.end() ? "" : g->second;
            }
            case NodeKind::SpawnExpr: return e->value;
            case NodeKind::LambdaExpr:
                return "pulse() -> " +
                       (e->extra2.empty() ? std::string("int") : e->extra2);
            case NodeKind::UnaryOp: {
                if (e->children.empty()) return "";
                std::string inner = infer_type(e->children[0], scope);
                if (e->value == "&")
                    return "*mut " + (inner.empty() ? std::string("int") : inner);
                if (e->value == "*") {
                    size_t p = inner.find("mut ");
                    if (p != std::string::npos) return inner.substr(p + 4);
                    p = inner.find("const ");
                    if (p != std::string::npos) return inner.substr(p + 6);
                    return inner;
                }
                return inner;
            }
            case NodeKind::MemberExpr: {
                if (e->children.empty()) return "";
                std::string obj = infer_type(e->children[0], scope);
                std::string head;
                auto targs = split_type_args(fntype::strip_qualifiers(obj), head);
                std::string bare = bare_type_name(head);
                auto dit = type_decls.find(bare);
                if (dit != type_decls.end())
                    for (auto& [fname, ftype] : dit->second.fields)
                        if (fname == e->value)
                            return substitute_type_words(ftype, dit->second.tparams,
                                                         targs);
                auto fit = forge_fields_.find(bare);
                if (fit != forge_fields_.end()) {
                    auto f = fit->second.find(e->value);
                    if (f != fit->second.end()) {
                        auto tp = forge_tparams_.find(bare);
                        return substitute_type_words(
                            f->second,
                            tp == forge_tparams_.end()
                                ? std::vector<std::string>{}
                                : tp->second,
                            targs);
                    }
                }
                return "";
            }
            case NodeKind::IndexExpr: {
                if (e->children.empty()) return "";
                std::string obj = infer_type(e->children[0], scope);
                std::string head;
                auto targs = split_type_args(fntype::strip_qualifiers(obj), head);
                std::string bare = bare_type_name(head);
                if (bare == "Vec" || bare == "Set")
                    return targs.empty() ? "" : targs[0];
                if (bare == "Map") return targs.size() > 1 ? targs[1] : "";
                if (bare == "str") return "char";
                return "";
            }
            case NodeKind::CallExpr: {
                if (e->children.empty() || !e->children[0]) return "";
                auto& callee = e->children[0];
                if (callee->kind == NodeKind::Identifier) {
                    auto pit = pulses.find(callee->value);
                    if (pit != pulses.end()) return pit->second.ret;
                    auto xit = externs.find(callee->value);
                    if (xit != externs.end()) return xit->second->extra2;
                    return "";
                }
                if (callee->kind == NodeKind::MemberExpr &&
                    !callee->children.empty()) {
                    // Enum construction: Option.Some(x) -> Option<...>
                    auto& obj = callee->children[0];
                    if (obj->kind == NodeKind::Identifier &&
                        type_decls.count(obj->value) &&
                        !scope.count(obj->value))
                        return obj->value;
                    std::string recv = infer_type(obj, scope);
                    std::string bare = bare_type_name(recv);
                    auto mit = methods.find(bare + "::" + callee->value);
                    if (mit != methods.end()) return mit->second.ret;
                    if (callee->value == "len" || callee->value == "size")
                        return "int";
                    if (callee->value == "get" || callee->value == "at" ||
                        callee->value == "first" || callee->value == "last" ||
                        callee->value == "pop") {
                        std::string head;
                        auto targs = split_type_args(
                            fntype::strip_qualifiers(recv), head);
                        return targs.empty() ? "" : targs[0];
                    }
                    return "";
                }
                return "";
            }
            case NodeKind::BinaryOp: {
                if (e->value == "==" || e->value == "!=" || e->value == "<" ||
                    e->value == ">" || e->value == "<=" || e->value == ">=" ||
                    e->value == "&&" || e->value == "||")
                    return "bool";
                return e->children.empty() ? ""
                                           : infer_type(e->children[0], scope);
            }
            default: return "";
        }
    };
    auto binding_of = [&](const ASTNodePtr& decl, const Scope& scope) {
        Binding b;
        b.type = decl->extra;
        ASTNodePtr init = decl->children.empty() ? nullptr : decl->children[0];
        if (b.type.empty() && init) b.type = infer_type(init, scope);
        if (init && init->kind == NodeKind::LambdaExpr) {
            b.lambda = init;
            b.lambda_scope = std::make_shared<Scope>(scope);
        } else if (init && init->kind == NodeKind::Identifier) {
            auto src = scope.find(init->value);
            if (src != scope.end()) {
                b.lambda = src->second.lambda;
                b.lambda_scope = src->second.lambda_scope;
            }
        }
        return b;
    };
    // Root identifier of a place expression (a.b[0] -> a).
    std::function<std::string(const ASTNodePtr&)> place_root =
        [&](const ASTNodePtr& e) -> std::string {
        if (!e) return "";
        if (e->kind == NodeKind::Identifier) return e->value;
        if ((e->kind == NodeKind::MemberExpr ||
             e->kind == NodeKind::IndexExpr) && !e->children.empty())
            return place_root(e->children[0]);
        return "";
    };
    // Does this body mutate the named capture (assign to it or a
    // place under it, call a mutating method on it, or pass it to
    // a mut_ref parameter)? Names declared inside shadow it.
    std::function<bool(const ASTNodePtr&, const std::string&)> mutates_name =
        [&](const ASTNodePtr& root, const std::string& name) {
        std::set<std::string> declared;
        bool found = false;
        std::function<void(const ASTNodePtr&)> rec =
            [&](const ASTNodePtr& n) {
                if (!n || found) return;
                if (n->kind == NodeKind::FieldDecl && n->value == name)
                    declared.insert(name);
                if ((n->kind == NodeKind::AtomDecl ||
                     n->kind == NodeKind::ShadowDecl) && n->value == name) {
                    for (auto& c : n->children) rec(c);
                    declared.insert(name);
                    return;
                }
                if (!declared.count(name)) {
                    if (n->kind == NodeKind::AssignExpr &&
                        n->children.size() >= 2 &&
                        place_root(n->children[0]) == name) {
                        found = true;
                        return;
                    }
                    if (n->kind == NodeKind::CallExpr &&
                        n->children.size() >= 1 && n->children[0] &&
                        n->children[0]->kind == NodeKind::MemberExpr &&
                        lys_mutating_methods().count(n->children[0]->value) &&
                        !n->children[0]->children.empty() &&
                        place_root(n->children[0]->children[0]) == name) {
                        found = true;
                        return;
                    }
                    if (n->kind == NodeKind::CallExpr &&
                        n->children.size() >= 1 && n->children[0] &&
                        n->children[0]->kind == NodeKind::Identifier) {
                        auto pit = pulses.find(n->children[0]->value);
                        if (pit != pulses.end())
                            for (size_t i = 1; i < n->children.size(); i++) {
                                size_t pi = i - 1;
                                if (pi < pit->second.params.size() &&
                                    qualifier_of(pit->second.params[pi].second) ==
                                        "mut_ref" &&
                                    place_root(n->children[i]) == name) {
                                    found = true;
                                    return;
                                }
                            }
                    }
                }
                for (auto& c : n->children) rec(c);
            };
        rec(root);
        return found;
    };

    // Judge one captured binding crossing into a child. `shared`
    // means the capturing closure itself is shared/concurrent,
    // so a mutated aggregate capture is a Sync failure (XP3019)
    // even though a snapshot into one child would be Send.
    std::function<void(const ASTNodePtr&, const Binding&, bool,
                       const ASTNodePtr&)> judge_capture;
    std::function<void(const ASTNodePtr&, const Scope&, const Span&,
                       const std::string&)> judge_closure_shared;
    judge_capture = [&](const ASTNodePtr& use, const Binding& b, bool shared,
                        const ASTNodePtr& work_root) {
        const std::string& name = use->value;
        if (b.lambda) {
            // A literal closure captured into a child shares its
            // environment with the parent: judge its captures.
            judge_closure_shared(b.lambda,
                                 b.lambda_scope ? *b.lambda_scope : Scope{},
                                 use->span, name);
            return;
        }
        std::string q = qualifier_of(b.type);
        Summary s = summary_of(b.type);
        if (q == "ref" || q == "mut_ref" || is_raw_ptr(b.type) || !s.send) {
            error("XP3016", use->span,
                  "task/Echo child captures `" + name + "` of type `" +
                      (b.type.empty() ? std::string("auto") : b.type) +
                      "`: " +
                      ((q == "ref" || q == "mut_ref")
                           ? "a `" + q +
                                 "` alias into parent storage cannot cross "
                                 "into a child task (the child may outlive "
                                 "the borrowed frame)"
                           : "it is not Send (" + s.send_why + ")"),
                  (uint32_t)name.size(),
                  "capture a snapshot copy instead (bind the value with "
                  "`atom` first), share immutable data, or communicate "
                  "through a channel, atomic, mutex or generational handle");
            return;
        }
        if (!s.sync) {
            error("XP3019", use->span,
                  "task/Echo child captures `" + name + "` of type `" +
                      b.type + "`: it is Send but not Sync (" + s.sync_why +
                      "), so sharing it with a child races with the parent",
                  (uint32_t)name.size(),
                  "spawn the closure directly so its captures are judged "
                  "as Send, capture scalars or immutable data, or share "
                  "through a channel, atomic or mutex");
            return;
        }
        if (shared && work_root &&
            mutates_name(work_root, name)) {
            error("XP3019", use->span,
                  "concurrently invoked work closure mutates captured `" +
                      name + "` of type `" + b.type +
                      "`: its environment is shared between tasks and is "
                      "not Sync",
                  (uint32_t)name.size(),
                  "capture scalars or immutable data, give each task its "
                  "own snapshot, or guard the state with a mutex/atomic");
        }
    };
    // A closure value shared between tasks: its environment may
    // be mutated by concurrent calls, so every capture must be
    // Sync and unmutated (scalar/str/read-only aggregate pass).
    judge_closure_shared = [&](const ASTNodePtr& lambda, const Scope& cap_scope,
                               const Span& span, const std::string& name) {
        std::set<std::string> declared;
        std::set<std::string> judged;
        std::function<void(const ASTNodePtr&)> rec =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                switch (n->kind) {
                    case NodeKind::FieldDecl:
                        if (!n->value.empty()) declared.insert(n->value);
                        break;
                    case NodeKind::AtomDecl:
                    case NodeKind::ShadowDecl:
                        for (auto& c : n->children) rec(c);
                        if (!n->value.empty()) declared.insert(n->value);
                        return;
                    case NodeKind::ForStmt:
                        if (!n->value.empty()) declared.insert(n->value);
                        break;
                    case NodeKind::Identifier: {
                        if (declared.count(n->value) ||
                            judged.count(n->value))
                            return;
                        judged.insert(n->value);
                        auto it = cap_scope.find(n->value);
                        if (it != cap_scope.end()) {
                            // Reuse capture judgement in shared mode:
                            // the lambda body is the work root.
                            ASTNodePtr use = n;
                            judge_capture(use, it->second, true, lambda);
                            return;
                        }
                        if (mutable_global(n->value))
                            error("XP3015", n->span,
                                  "shared closure `" + name +
                                      "` touches mutable global `" + n->value +
                                      "`: concurrent calls race on it (data "
                                      "race)",
                                  (uint32_t)n->value.size(),
                                  "share through a channel, atomic or mutex; "
                                  "immutable globals and consts may be read "
                                  "freely");
                        return;
                    }
                    default: break;
                }
                for (auto& c : n->children) rec(c);
            };
        rec(lambda);
        (void)span;
    };

    std::function<void(const ASTNodePtr&, const Scope&,
                       std::set<std::string>&, bool, const std::string&)>
        walk_task;
    std::function<void(const PulseInfo&, std::set<std::string>&)> follow_pulse =
        [&](const PulseInfo& info, std::set<std::string>& visited) {
            if (is_stdlib_file(info.node->span.file)) return;
            std::string key = info.self_type + "::" + info.node->value;
            if (!visited.insert(key).second) return;
            walk_task(info.node, Scope{}, visited, false, info.self_type);
        };
    // Generic pulse whose spawn closure captures a parameter of
    // type-parameter type: the parameter is trusted inside the
    // generic body, so judge the concrete argument at call sites.
    std::unordered_map<std::string,
                       std::vector<std::pair<size_t, std::string>>>
        generic_spawn_params;
    for (auto& [pname, info] : pulses) {
        if (info.tparams.empty()) continue;
        std::set<std::string> tps(info.tparams.begin(), info.tparams.end());
        std::function<void(const ASTNodePtr&)> scan =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                if (n->kind == NodeKind::CallExpr && !n->children.empty() &&
                    n->children[0] &&
                    n->children[0]->kind == NodeKind::Identifier) {
                    auto sp = kSpawn.find(n->children[0]->value);
                    size_t ai = sp == kSpawn.end() ? 0 : 1 + sp->second.arg;
                    if (sp != kSpawn.end() && ai < n->children.size() &&
                        n->children[ai] &&
                        n->children[ai]->kind == NodeKind::LambdaExpr) {
                        std::set<std::string> used;
                        std::function<void(const ASTNodePtr&)> ids =
                            [&](const ASTNodePtr& m) {
                                if (!m) return;
                                if (m->kind == NodeKind::Identifier)
                                    used.insert(m->value);
                                for (auto& c : m->children) ids(c);
                            };
                        ids(n->children[ai]);
                        for (size_t i = 0; i < info.params.size(); i++) {
                            if (!used.count(info.params[i].first)) continue;
                            for (auto& tp : tps)
                                if (info.params[i].second == tp ||
                                    info.params[i].second.find("<" + tp + ">") !=
                                        std::string::npos ||
                                    info.params[i].second.find("<" + tp + ",") !=
                                        std::string::npos ||
                                    info.params[i].second.find(", " + tp + ">") !=
                                        std::string::npos)
                                    generic_spawn_params[pname].push_back({i, tp});
                        }
                    }
                }
                for (auto& c : n->children) scan(c);
            };
        scan(info.node);
    }
    std::function<void(const ASTNodePtr&, const Scope&)> check_generic_call =
        [&](const ASTNodePtr& call, const Scope& scope) {
            if (!call || call->children.empty() || !call->children[0] ||
                call->children[0]->kind != NodeKind::Identifier)
                return;
            auto git = generic_spawn_params.find(call->children[0]->value);
            if (git == generic_spawn_params.end()) return;
            auto pit = pulses.find(call->children[0]->value);
            if (pit == pulses.end()) return;
            for (auto& [pi, tp] : git->second) {
                if (1 + pi >= call->children.size()) continue;
                auto& arg = call->children[1 + pi];
                std::string arg_type = infer_type(arg, scope);
                std::string bound = arg_type;
                std::string ptype = pit->second.params[pi].second;
                if (ptype != tp) {
                    // Vec<T> / Wrap<T>: bind T from the argument's
                    // matching type argument position.
                    std::string ph, ah;
                    auto pargs = split_type_args(ptype, ph);
                    auto aargs = split_type_args(arg_type, ah);
                    bound = "";
                    for (size_t i = 0; i < pargs.size() && i < aargs.size(); i++)
                        if (fntype::trim(pargs[i]) == tp) bound = aargs[i];
                }
                if (bound.empty()) continue;
                Binding b;
                b.type = bound;
                ASTNodePtr use = arg->kind == NodeKind::Identifier
                                     ? arg
                                     : call->children[0];
                // Judge with the argument's span/name shape.
                if (arg->kind == NodeKind::Identifier)
                    judge_capture(arg, b, false, nullptr);
                else {
                    Summary s = summary_of(bound);
                    if (!s.send)
                        error("XP3016", arg->span,
                              "argument of type `" + bound + "` to `" +
                                  call->children[0]->value +
                                  "` is captured by a child task inside it "
                                  "and is not Send (" +
                                  s.send_why + ")",
                              1,
                              "pass a Send value, or restructure so the "
                              "child captures a snapshot of safe data");
                    else if (!s.sync)
                        error("XP3019", arg->span,
                              "argument of type `" + bound + "` to `" +
                                  call->children[0]->value +
                                  "` is captured by a child task inside it "
                                  "and is not Sync (" +
                                  s.sync_why + ")",
                              1,
                              "pass scalars or immutable data, or share "
                              "through a channel, atomic or mutex");
                }
                (void)use;
            }
        };

    // Walk a task body: `enclosing` is the parent scope whose
    // bindings a closure literal captures (empty for a named
    // pulse, whose parameters are its own). Locals declared in
    // the body are tracked with inferred types so a nested
    // spawn is judged against real types, not `auto`.
    walk_task = [&](const ASTNodePtr& root, const Scope& enclosing,
                    std::set<std::string>& visited, bool shared,
                    const std::string& self_type) {
        Scope locals;
        if (root && (root->kind == NodeKind::PulseDecl ||
                     root->kind == NodeKind::AsyncPulseDecl ||
                     root->kind == NodeKind::MethodDecl ||
                     root->kind == NodeKind::LambdaExpr))
            for (auto& c : root->children)
                if (c && c->kind == NodeKind::FieldDecl && !c->value.empty()) {
                    Binding b;
                    b.type = c->value == "self" ? self_type : c->extra;
                    b.is_param = true;
                    locals[c->value] = b;
                }
        // `self` is a local of a named method body, but a
        // capture when the task body is a closure literal.
        if (!self_type.empty() && !locals.count("self") && root &&
            root->kind != NodeKind::LambdaExpr) {
            Binding b;
            b.type = self_type;
            b.is_param = true;
            locals["self"] = b;
        }
        std::function<void(const ASTNodePtr&)> rec =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                switch (n->kind) {
                    case NodeKind::FieldDecl:
                        return;
                    case NodeKind::AtomDecl:
                    case NodeKind::ShadowDecl: {
                        for (auto& c : n->children) rec(c);
                        if (!n->value.empty()) {
                            Scope merged = enclosing;
                            for (auto& [k, v] : locals) merged[k] = v;
                            locals[n->value] = binding_of(n, merged);
                        }
                        return;
                    }
                    case NodeKind::AssignExpr: {
                        for (auto& c : n->children) rec(c);
                        if (n->children.size() >= 2 && n->children[0] &&
                            n->children[0]->kind == NodeKind::Identifier &&
                            (n->value == "=" || n->value.empty())) {
                            Scope merged = enclosing;
                            for (auto& [k, v] : locals) merged[k] = v;
                            Binding b;
                            b.type = infer_type(n->children[1], merged);
                            if (n->children[1]->kind == NodeKind::LambdaExpr) {
                                b.lambda = n->children[1];
                                b.lambda_scope =
                                    std::make_shared<Scope>(merged);
                            }
                            auto old = locals.find(n->children[0]->value);
                            if (b.type.empty() && old != locals.end())
                                b.type = old->second.type;
                            locals[n->children[0]->value] = b;
                        }
                        return;
                    }
                    case NodeKind::ForStmt: {
                        for (auto& c : n->children) rec(c);
                        if (!n->value.empty() && !locals.count(n->value)) {
                            Binding b;
                            b.type = "auto";
                            locals[n->value] = b;
                        }
                        return;
                    }
                    case NodeKind::TupleDestructure: {
                        if (!n->children.empty()) rec(n->children.back());
                        for (size_t i = 0; i + 1 < n->children.size(); i++)
                            if (n->children[i] &&
                                !n->children[i]->value.empty())
                                locals[n->children[i]->value] = Binding{"auto"};
                        return;
                    }
                    case NodeKind::ProbeArm: {
                        auto it = n->attrs.find("bindings");
                        if (it != n->attrs.end()) {
                            std::string s = it->second;
                            size_t j = 0;
                            while (j < s.size()) {
                                size_t comma = s.find(',', j);
                                std::string b = s.substr(
                                    j, comma == std::string::npos
                                           ? std::string::npos
                                           : comma - j);
                                size_t colon = b.find(':');
                                std::string btype = colon == std::string::npos
                                                        ? "auto"
                                                        : b.substr(colon + 1);
                                if (colon != std::string::npos)
                                    b = b.substr(0, colon);
                                if (!b.empty())
                                    locals[b] = Binding{btype};
                                j = comma == std::string::npos
                                        ? s.size() : comma + 1;
                            }
                        }
                        break;
                    }
                    case NodeKind::Identifier: {
                        if (locals.count(n->value)) return;
                        auto enc = enclosing.find(n->value);
                        if (enc != enclosing.end()) {
                            judge_capture(n, enc->second, shared, root);
                            return;
                        }
                        if (mutable_global(n->value)) {
                            error("XP3015", n->span,
                                  "task/Echo child touches mutable global `" +
                                      n->value +
                                      "`: the parent may write it "
                                      "concurrently (data race)",
                                  (uint32_t)n->value.size(),
                                  "pass a snapshot copy into the child, or "
                                  "share through a channel, atomic or mutex; "
                                  "immutable globals and consts may be read "
                                  "freely");
                            return;
                        }
                        auto g = global_types.find(n->value);
                        if (g != global_types.end()) {
                            Summary s = summary_of(g->second);
                            if (!s.sync)
                                error("XP3019", n->span,
                                      "task/Echo child reads global `" +
                                          n->value + "` of type `" + g->second +
                                          "`, which is not Sync (" +
                                          s.sync_why + ")",
                                      (uint32_t)n->value.size(),
                                      "make the global immutable scalar/str "
                                      "data, or share through a channel, "
                                      "atomic or mutex");
                        }
                        return;
                    }
                    case NodeKind::CallExpr: {
                        if (n->children.empty() || !n->children[0]) break;
                        auto& callee = n->children[0];
                        Scope merged = enclosing;
                        for (auto& [k, v] : locals) merged[k] = v;
                        if (callee->kind == NodeKind::Identifier) {
                            const std::string& cname = callee->value;
                            auto sp = kSpawn.find(cname);
                            if (sp != kSpawn.end()) {
                                size_t ai = 1 + sp->second.arg;
                                for (size_t i = 1; i < n->children.size(); i++) {
                                    auto& arg = n->children[i];
                                    if (i != ai || !arg) {
                                        rec(arg);
                                        continue;
                                    }
                                    if (arg->kind == NodeKind::LambdaExpr) {
                                        std::set<std::string> vis = visited;
                                        walk_task(arg, merged, vis,
                                                  sp->second.shared, self_type);
                                    } else if (arg->kind ==
                                               NodeKind::Identifier) {
                                        auto bit = merged.find(arg->value);
                                        if (bit != merged.end() &&
                                            bit->second.lambda) {
                                            std::set<std::string> vis = visited;
                                            walk_task(
                                                bit->second.lambda,
                                                bit->second.lambda_scope
                                                    ? *bit->second.lambda_scope
                                                    : merged,
                                                vis, sp->second.shared,
                                                self_type);
                                        } else {
                                            auto pit = pulses.find(arg->value);
                                            if (pit != pulses.end())
                                                follow_pulse(pit->second,
                                                             visited);
                                            // Forwarded through a parameter:
                                            // trusted boundary (honest limit).
                                        }
                                    } else {
                                        rec(arg);
                                    }
                                }
                                return;
                            }
                            check_generic_call(n, merged);
                            // FFI thread clause enforcement in a child.
                            auto xit = externs.find(cname);
                            if (xit != externs.end() &&
                                !is_stdlib_file(xit->second->span.file)) {
                                auto cit = contracts.find(cname);
                                if (cit != contracts.end()) {
                                    for (auto& cl : cit->second)
                                        if (cl.name == "thread" &&
                                            cl.args.size() == 1 &&
                                            (cl.args[0] == "main" ||
                                             cl.args[0] == "unsafe"))
                                            error(
                                                "XP3017", callee->span,
                                                "extern pulse `" + cname +
                                                    "` declares thread(" +
                                                    cl.args[0] +
                                                    ") in its FFI contract but "
                                                    "is called from a child "
                                                    "task",
                                                (uint32_t)cname.size(),
                                                "call it on the main task, or "
                                                "declare thread(safe) only if "
                                                "the foreign code really is "
                                                "thread-safe");
                                } else {
                                    bool risky = is_raw_ptr(xit->second->extra2);
                                    for (auto& c : xit->second->children)
                                        if (c && c->kind == NodeKind::FieldDecl &&
                                            (is_raw_ptr(c->extra) ||
                                             fntype::is_c_callback_type(
                                                 fntype::strip_qualifiers(
                                                     c->extra))))
                                            risky = true;
                                    if (risky)
                                        warning(
                                            "XP3018", callee->span,
                                            "extern pulse `" + cname +
                                                "` crosses a pointer or "
                                                "callback with no FFI "
                                                "contract and is called from "
                                                "a child task, so its "
                                                "thread-safety is undeclared",
                                            (uint32_t)cname.size(),
                                            "declare `contract { ... "
                                            "thread(safe) }` if the foreign "
                                            "code is thread-safe");
                                }
                            }
                            auto pit = pulses.find(cname);
                            if (pit != pulses.end() &&
                                pit->second.self_type.empty())
                                follow_pulse(pit->second, visited);
                        } else if (callee->kind == NodeKind::MemberExpr &&
                                   !callee->children.empty()) {
                            // Method call: follow the impl body so a
                            // flux touch / thread(main) FFI call in a
                            // method is judged like inline code.
                            std::string recv_type =
                                infer_type(callee->children[0], merged);
                            std::string bare = bare_type_name(recv_type);
                            auto mit = methods.find(bare + "::" + callee->value);
                            if (mit != methods.end()) {
                                follow_pulse(mit->second, visited);
                            } else {
                                auto bit = methods_by_name.find(callee->value);
                                if (bit != methods_by_name.end() &&
                                    bit->second.size() == 1)
                                    follow_pulse(bit->second[0], visited);
                            }
                        }
                        break;
                    }
                    default:
                        break;
                }
                for (auto& c : n->children) rec(c);
            };
        rec(root);
    };

    // General walk with sequential scope threading: find spawn
    // sites, FFI contract call sites and generic instantiations.
    std::function<void(const ASTNodePtr&, Scope&, const std::string&)>
        thread_locals = [&](const ASTNodePtr& n, Scope& scope,
                            const std::string& self_type) {
        if (!n) return;
        if (n->kind == NodeKind::ImplDecl) {
            std::string recv = n->extra.substr(0, n->extra.find('<'));
            size_t cc = recv.rfind("::");
            if (cc != std::string::npos) recv = recv.substr(cc + 2);
            for (auto& c : n->children) thread_locals(c, scope, recv);
            return;
        }
        if (n->kind == NodeKind::PulseDecl ||
            n->kind == NodeKind::AsyncPulseDecl ||
            n->kind == NodeKind::MethodDecl) {
            Scope inner;
            for (auto& c : n->children) {
                if (!c) continue;
                if (c->kind == NodeKind::FieldDecl && !c->value.empty()) {
                    Binding b;
                    b.type = c->value == "self" ? self_type : c->extra;
                    b.is_param = true;
                    inner[c->value] = b;
                } else {
                    thread_locals(c, inner, self_type);
                }
            }
            return;
        }
        if (n->kind == NodeKind::Block) {
            Scope inner = scope;
            for (auto& c : n->children) thread_locals(c, inner, self_type);
            return;
        }
        if ((n->kind == NodeKind::AtomDecl ||
             n->kind == NodeKind::ShadowDecl ||
             n->kind == NodeKind::ConstDecl ||
             n->kind == NodeKind::FluxDecl) && !n->value.empty()) {
            for (auto& c : n->children) thread_locals(c, scope, self_type);
            scope[n->value] = binding_of(n, scope);
            return;
        }
        if (n->kind == NodeKind::AssignExpr && n->children.size() >= 2) {
            thread_locals(n->children[1], scope, self_type);
            if (n->children[0] &&
                n->children[0]->kind == NodeKind::Identifier &&
                (n->value == "=" || n->value.empty())) {
                Binding b;
                b.type = infer_type(n->children[1], scope);
                if (n->children[1]->kind == NodeKind::LambdaExpr) {
                    b.lambda = n->children[1];
                    b.lambda_scope = std::make_shared<Scope>(scope);
                } else if (n->children[1]->kind == NodeKind::Identifier) {
                    auto src = scope.find(n->children[1]->value);
                    if (src != scope.end()) {
                        b.lambda = src->second.lambda;
                        b.lambda_scope = src->second.lambda_scope;
                    }
                }
                auto old = scope.find(n->children[0]->value);
                if (b.type.empty() && old != scope.end())
                    b.type = old->second.type;
                scope[n->children[0]->value] = b;
            }
            return;
        }
        if (n->kind == NodeKind::LambdaExpr) {
            Scope inner = scope;
            for (auto& c : n->children) {
                if (!c) continue;
                if (c->kind == NodeKind::FieldDecl && !c->value.empty()) {
                    Binding b;
                    b.type = c->extra;
                    b.is_param = true;
                    inner[c->value] = b;
                } else {
                    thread_locals(c, inner, self_type);
                }
            }
            return;
        }
        if (n->kind == NodeKind::CallExpr && !n->children.empty() &&
            n->children[0] &&
            n->children[0]->kind == NodeKind::Identifier) {
            const std::string& callee = n->children[0]->value;
            auto sp = kSpawn.find(callee);
            if (sp != kSpawn.end() && is_stdlib_file(n->span.file)) {
                // Stdlib internals are the trusted implementation
                // layer: task_map_int/echo_* forward the caller's
                // work closure into task_spawn, and that closure
                // is judged Sync/Send at the user's call site.
                for (auto& c : n->children) thread_locals(c, scope, self_type);
                return;
            }
            if (sp != kSpawn.end()) {
                size_t ai = 1 + sp->second.arg;
                for (size_t i = 1; i < n->children.size(); i++) {
                    auto& arg = n->children[i];
                    if (i != ai || !arg) {
                        thread_locals(arg, scope, self_type);
                        continue;
                    }
                    // EchoAgg result crosses back to the parent:
                    // its type must be Send/Sync too.
                    if ((callee == "echo_agg_spawn" ||
                         callee == "echo_agg_spawn_cancellable") &&
                        arg->kind == NodeKind::LambdaExpr &&
                        !arg->extra2.empty()) {
                        Summary s = summary_of(arg->extra2);
                        if (!s.send)
                            error("XP3016", arg->span,
                                  "Echo result type `" + arg->extra2 +
                                      "` crosses back from the child task "
                                      "and is not Send (" +
                                      s.send_why + ")",
                                  1,
                                  "return Send data (scalars, str, "
                                  "aggregates of Send fields) from the "
                                  "child");
                        else if (!s.sync)
                            error("XP3019", arg->span,
                                  "Echo result type `" + arg->extra2 +
                                      "` crosses back from the child task "
                                      "and is not Sync (" +
                                      s.sync_why + ")",
                                  1,
                                  "return scalars, str, or aggregates "
                                  "without closure/raw-pointer fields");
                    }
                    if (arg->kind == NodeKind::LambdaExpr) {
                        std::set<std::string> vis;
                        walk_task(arg, scope, vis, sp->second.shared,
                                  self_type);
                    } else if (arg->kind == NodeKind::Identifier) {
                        auto bit = scope.find(arg->value);
                        if (bit != scope.end() && bit->second.lambda) {
                            std::set<std::string> vis;
                            walk_task(bit->second.lambda,
                                      bit->second.lambda_scope
                                          ? *bit->second.lambda_scope
                                          : scope,
                                      vis, sp->second.shared, self_type);
                        } else {
                            auto pit = pulses.find(arg->value);
                            if (pit != pulses.end()) {
                                std::set<std::string> vis;
                                follow_pulse(pit->second, vis);
                            }
                            // A closure forwarded through a parameter
                            // is a trusted boundary (honest limit).
                        }
                    } else {
                        thread_locals(arg, scope, self_type);
                    }
                }
                return;
            }
            check_generic_call(n, scope);
            // FFI contract call-site proof (XP3017).
            auto cit = contracts.find(callee);
            if (cit != contracts.end()) {
                auto& pnames = extern_params[callee];
                auto arg_of = [&](const std::string& pn) -> ASTNodePtr {
                    for (size_t i = 0; i < pnames.size(); i++)
                        if (pnames[i] == pn && 1 + i < n->children.size())
                            return n->children[1 + i];
                    return nullptr;
                };
                for (auto& cl : cit->second) {
                    if (cl.name == "nonnull" && cl.args.size() == 1) {
                        auto arg = arg_of(cl.args[0]);
                        if (arg && (arg->kind == NodeKind::NullLit ||
                                    (arg->kind == NodeKind::IntLit &&
                                     arg->value == "0")))
                            error("XP3017", arg->span,
                                  "call to extern `" + callee +
                                      "` passes null for `" + cl.args[0] +
                                      "`, which its FFI contract "
                                      "declares nonnull",
                                  1,
                                  "pass a live buffer, or change the "
                                  "contract to nullable(" + cl.args[0] +
                                      ") if the C side accepts null");
                    }
                    if (cl.name == "length" && cl.args.size() == 2) {
                        auto arg = arg_of(cl.args[1]);
                        if (arg && arg->kind == NodeKind::UnaryOp &&
                            arg->value == "-" && !arg->children.empty() &&
                            arg->children[0] &&
                            arg->children[0]->kind == NodeKind::IntLit &&
                            arg->children[0]->value != "0")
                            error("XP3017", arg->span,
                                  "call to extern `" + callee +
                                      "` passes a negative length for `" +
                                      cl.args[1] +
                                      "`, violating its FFI contract "
                                      "length(" + cl.args[0] + ", " +
                                      cl.args[1] + ")",
                                  1,
                                  "lengths crossing FFI must be >= 0 "
                                  "and within the buffer");
                    }
                }
            }
        }
        for (auto& c : n->children) thread_locals(c, scope, self_type);
    };
    Scope top;
    for (auto& n : prog) thread_locals(n, top, "");
}

} // namespace xphage::sema
