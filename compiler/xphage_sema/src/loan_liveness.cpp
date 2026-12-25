// xphage_sema — loan liveness (split from semantic_analyzer.cpp, structural refactor 2026-12-22)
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


// ── Polonius-style loan solver (XP3020) ──────────────────────
// Research basis: Polonius loan analysis (official book,
// rust-lang.github.io/polonius/rules/loans.html and
// relations.html), Matsakis, "Polonius revisited, part 1"
// (2023), and Rust RFC 2229 (closure captures are precise
// places, judged at the capture point). An origin is the set
// of loans a reference may have
// come from; subset relations between origins are closed
// transitively (Polonius rules R1–R3 in our AST-point form),
// loans flow along program points while their origin is
// live, stop where killed, and a live loan invalidated by a
// conflicting access is an error. XPhage specialises that to
// its snapshot-binding semantics: each local ref/mut_ref
// binding is a loan with its own origin id; a reborrow or a
// conditional origin through calls adds a subset edge from
// the source origin into the loan's origin instead of copying
// place strings, and the solver closes the subset graph by
// fixpoint to get each loan's origin place set. Names are
// resolved to binding identities in a forward scope walk, so
// a shadowed loan in an inner scope is a distinct loan from
// the outer one it shadows (and a shadowed origin place does
// not alias the outer place). Liveness is backward and
// location-sensitive: branches join by union, loops by
// fixpoint, reassignment kills. Mutating the origin while
// the loan is live afterwards, or mutating through a local
// mut_ref loan (a snapshot copy — the write would be
// silently lost), is XP3020. Placeholder origins stand for
// the unknown loans behind ref/mut_ref parameters, self and
// a borrow return: a local loan flowing into a placeholder
// (returned, assigned/stored into a parameter place, or
// handed to a callee summary that stores/escapes that
// parameter) is an illegal subset, XP3021 — the Polonius
// placeholder rule — suppressed where XP3005 already
// reports the same return. A lambda body is its own
// liveness region: captures snapshot by value, so a
// mutation point inside the body invalidates only loans
// declared inside that body (an outer loan's origin is not
// touched by mutating the captured snapshot), and a nested
// lambda capture counts as a use at the capture point.
// Per-point subset step: a straight-line reassignment of a
// mut_ref loan issues a fresh loan identity at that point,
// with subset edges from the new right-hand side only, so
// mutating the old origin afterwards is not judged against
// the new loan (and mutating the new origin is). A
// reassignment inside a branch or loop does not split;
// instead the new right-hand side's origins flow into the
// loan's origin as subset edges, so at the join the loan's
// origin is the union of the origins it may borrow on any
// path (Polonius: an origin is a set of loans, subset
// edges close transitively and propagate to join points
// where the origin is live — rust-lang.github.io/polonius
// loan rules R1-R3, in this AST-point form). Mutating any
// origin in the union while the loan is live afterwards
// is XP3020. When every branch of an if/else reassigns
// the loan (a must-analysis over statement-level plain
// reassignments, nested if/else by intersection), the
// pre-branch origin is killed at the join: a fresh loan
// identity is issued there whose origin is the union of
// the branches' final right-hand sides only, so mutating
// the old origin after the join is legal while mutating
// any branch's new origin stays XP3020 (Polonius loan
// kill at a join where every incoming edge reassigns).
// Inside a branch the union still judges conservatively,
// and a loan reassigned on only some paths keeps the
// full union. The same kill applies at a loop join when
// the loop is guaranteed to run at least once — a `for`
// over a provably non-empty range (literal bounds, or
// bounds naming `const` int declarations whose values
// constant-propagate, Wegman & Zadeck, TOPLAS 1991, in
// this AST-point form; a mutable `shadow`/`flux` bound
// proves nothing), `while true`, or a const-bound
// `while` whose condition constant-propagates true on
// entry (`while N > 0`; a counter declared with a
// const initializer immediately before the loop keeps
// its value at the first check, `shadow i = 0` +
// `while i < N` — a mutation in between proves
// nothing). A const-known `if` condition is the same
// kill at a branch join: the taken side alone reaches
// the join, so `if N < M { r = b }` needs no else arm
// — the
// body definitely reassigns the loan on every path, and
// no break/continue can leave the loop before the
// reassignment (a break after the reassignment is fine:
// that path has overwritten the loan too): every path
// reaching the join has overwritten the loan, so the
// pre-loop origin is dead there. A loop that may run zero
// times keeps the full union.
// Honest bound: subset edges are otherwise body-wide (not
// per-point as in MIR Polonius) and points are AST
// statements, not a CFG; anything unprovable (unknown
// callee) keeps the loan live to the end of its scope.
void SemanticAnalyzer::check_loan_liveness(const Program& prog) {
    struct Origin {
        int id = -1;
        int binding = 0;      // binding identity of the root
        std::string suffix;   // ".field", "[0]", "[]" …
        std::string display;  // place as written, for messages
        bool local = false;   // root is a local binding
        bool placeholder = false;
        bool borrowed = false; // reached through a loan/call
        std::string label;    // placeholder name, for messages
    };
    struct Loan {
        std::string name;
        int origin = -1;      // this loan's origin id
        bool mut = false;
        Span span;
        int lambda_depth = 0;
        std::set<int> places; // origin ids, after subset closure
    };
    struct Binding {
        int id = 0;
        int loan = -1;
        bool is_param = false;
        int placeholder = -1; // placeholder origin id, if any
    };
    struct ResolvedPlace {
        bool ok = false;
        int binding = 0;
        int root_loan = -1;
        bool root_is_param = false;
        bool root_is_local = false;
        int root_placeholder = -1;
        std::string suffix;
        std::string display;
        std::string root;
    };
    // Place path of an expression, "" when not a place. A
    // dynamic index becomes "[]" so it overlaps any element.
    std::function<std::string(const ASTNodePtr&)> place_of =
        [&](const ASTNodePtr& n) -> std::string {
        if (!n) return "";
        if (n->kind == NodeKind::Identifier) return n->value;
        if (n->kind == NodeKind::MemberExpr && !n->children.empty()) {
            std::string base = place_of(n->children[0]);
            return base.empty() ? "" : base + "." + n->value;
        }
        if (n->kind == NodeKind::IndexExpr && n->children.size() >= 2) {
            std::string base = place_of(n->children[0]);
            if (base.empty()) return "";
            auto& idx = n->children[1];
            if (idx && idx->kind == NodeKind::IntLit)
                return base + "[" + idx->value + "]";
            return base + "[]";
        }
        return "";
    };
    auto suffixes_overlap = [](const std::string& a,
                               const std::string& b) {
        // Same binding: paths overlap when one prefixes the
        // other at a path boundary, dynamic index wildcards.
        auto norm = [](std::string p) {
            size_t i = 0;
            while ((i = p.find('[', i)) != std::string::npos) {
                size_t j = p.find(']', i);
                if (j == std::string::npos) break;
                p.replace(i, j - i + 1, "[]");
                i += 2;
            }
            return p;
        };
        return lys_paths_alias("x" + norm(a), "x" + norm(b));
    };

    // Const-bound range guarantee: a `for` over
    // `lo..hi` runs at least once when both bounds are
    // compile-time int constants with lo < hi. Bounds
    // may be literals, `const` declarations (top-level
    // or local, shadowing respected) and +,-,* over
    // those — constant propagation over a flat
    // constant/unknown lattice (Wegman & Zadeck,
    // "Constant Propagation with Conditional Branches",
    // TOPLAS 1991), reduced to lexical scope here: a
    // mutable binding, parameter, loop variable or
    // unprovable initializer is unknown (bottom), never
    // guessed. Recorded per ForStmt node before the
    // loan walk, because the must-analysis asks about a
    // loop inside a branch before the walk enters it.
    using ConstEnv =
        std::map<std::string, std::optional<long long>>;
    std::function<bool(const ASTNodePtr&, const ConstEnv&,
                       long long&)>
        eval_const_int =
            [&](const ASTNodePtr& e, const ConstEnv& env,
                long long& out) -> bool {
        if (!e) return false;
        if (e->kind == NodeKind::IntLit) {
            try {
                size_t used = 0;
                out = std::stoll(e->value, &used);
                return used == e->value.size();
            } catch (...) {
                return false;
            }
        }
        if (e->kind == NodeKind::Identifier) {
            auto it = env.find(e->value);
            if (it == env.end() || !it->second)
                return false;
            out = *it->second;
            return true;
        }
        if (e->kind == NodeKind::UnaryOp &&
            (e->value == "-" || e->value == "+") &&
            e->children.size() == 1) {
            long long v = 0;
            if (!eval_const_int(e->children[0], env, v))
                return false;
            if (e->value == "-") {
                if (v == LLONG_MIN) return false;
                v = -v;
            }
            out = v;
            return true;
        }
        if (e->kind == NodeKind::BinaryOp &&
            (e->value == "+" || e->value == "-" ||
             e->value == "*") &&
            e->children.size() == 2) {
            long long a = 0, b = 0;
            if (!eval_const_int(e->children[0], env, a) ||
                !eval_const_int(e->children[1], env, b))
                return false;
            __int128 r = e->value == "+"
                             ? (__int128)a + b
                             : e->value == "-"
                                   ? (__int128)a - b
                                   : (__int128)a * b;
            if (r < LLONG_MIN || r > LLONG_MAX)
                return false;
            out = (long long)r;
            return true;
        }
        return false;
    };
    // Const-bool condition: a comparison over const
    // ints, a bool literal, or !/&&/|| of those. This
    // is the same flat-lattice constant propagation
    // applied to a branch/loop condition: `while N > 0`
    // and `if N < M` are decided at compile time, so
    // the body/then-branch definitely runs.
    std::function<bool(const ASTNodePtr&, const ConstEnv&,
                       bool&)>
        eval_const_bool =
            [&](const ASTNodePtr& e, const ConstEnv& env,
                bool& out) -> bool {
        if (!e) return false;
        if (e->kind == NodeKind::BoolLit) {
            out = e->value == "true";
            return e->value == "true" ||
                   e->value == "false";
        }
        if (e->kind == NodeKind::UnaryOp &&
            e->value == "!" && e->children.size() == 1) {
            bool v = false;
            if (!eval_const_bool(e->children[0], env, v))
                return false;
            out = !v;
            return true;
        }
        if (e->kind == NodeKind::BinaryOp &&
            e->children.size() == 2) {
            if (e->value == "&&" || e->value == "||") {
                bool a = false, b = false;
                if (!eval_const_bool(e->children[0], env,
                                     a) ||
                    !eval_const_bool(e->children[1], env,
                                     b))
                    return false;
                out = e->value == "&&" ? (a && b)
                                       : (a || b);
                return true;
            }
            if (e->value == "<" || e->value == "<=" ||
                e->value == ">" || e->value == ">=" ||
                e->value == "==" || e->value == "!=") {
                long long a = 0, b = 0;
                if (!eval_const_int(e->children[0], env,
                                    a) ||
                    !eval_const_int(e->children[1], env,
                                    b))
                    return false;
                out = e->value == "<"    ? a < b
                      : e->value == "<=" ? a <= b
                      : e->value == ">"  ? a > b
                      : e->value == ">=" ? a >= b
                      : e->value == "==" ? a == b
                                         : a != b;
                return true;
            }
        }
        return false;
    };
    // Top-level consts, order-independent by fixpoint;
    // a name declared with disagreeing values is
    // poisoned to unknown rather than guessed.
    ConstEnv global_consts;
    {
        std::set<std::string> poisoned;
        for (bool changed = true; changed;) {
            changed = false;
            for (auto& n : prog) {
                if (!n ||
                    n->kind != NodeKind::ConstDecl ||
                    n->value.empty() ||
                    poisoned.count(n->value) ||
                    n->children.empty())
                    continue;
                long long v = 0;
                if (!eval_const_int(n->children[0],
                                    global_consts, v))
                    continue;
                auto it = global_consts.find(n->value);
                if (it == global_consts.end()) {
                    global_consts[n->value] = v;
                    changed = true;
                } else if (!it->second ||
                           *it->second != v) {
                    global_consts[n->value] = std::nullopt;
                    poisoned.insert(n->value);
                    changed = true;
                }
            }
        }
    }
    std::map<const ASTNode*, bool> range_nonempty;
    // `while` whose condition constant-propagates true
    // on entry (const-bound condition, or a counter
    // declared with a const initializer immediately
    // before the loop, so nothing can mutate it before
    // the first condition check): the body runs at
    // least once exactly like `while true`.
    std::map<const ASTNode*, bool> while_guaranteed;
    // `if`/`elif` whose condition constant-propagates:
    // the taken side is known, so the branch join is
    // that side's definite reassignments alone (a
    // derived-bound condition like `if N < M` needs no
    // else arm to kill the pre-branch origin).
    std::map<const ASTNode*, std::optional<bool>>
        if_const;
    std::function<void(const ASTNodePtr&, ConstEnv&)>
        const_scan = [&](const ASTNodePtr& m,
                         ConstEnv& env) {
        if (!m) return;
        if (m->kind == NodeKind::Block) {
            ConstEnv inner = env;
            // Counter-init adjacency: a mutable int
            // binding declared with a const initializer
            // immediately before a `while`/`if` still
            // holds that value at the condition check —
            // no statement in between can mutate it — so
            // `shadow i = 0` + `while i < N` is a
            // const-bound first iteration. Any other
            // statement in between clears the fact.
            std::optional<std::pair<std::string,
                                    long long>>
                prev_init;
            for (auto& c : m->children) {
                if (c && (c->kind ==
                              NodeKind::WhileStmt ||
                          c->kind == NodeKind::IfStmt ||
                          c->kind == NodeKind::ElifStmt) &&
                    prev_init && !c->children.empty()) {
                    ConstEnv cond_env = inner;
                    cond_env[prev_init->first] =
                        prev_init->second;
                    bool v = false;
                    if (eval_const_bool(c->children[0],
                                        cond_env, v)) {
                        if (c->kind ==
                            NodeKind::WhileStmt)
                            while_guaranteed[c.get()] = v;
                        else
                            if_const[c.get()] = v;
                    }
                }
                const_scan(c, inner);
                prev_init.reset();
                if (c &&
                    (c->kind == NodeKind::ShadowDecl ||
                     c->kind == NodeKind::AtomDecl) &&
                    !c->value.empty() &&
                    !c->children.empty()) {
                    long long v = 0;
                    // The initializer was scanned (and
                    // the name poisoned as mutable) by
                    // const_scan above; evaluate it in
                    // the env without this binding by
                    // re-deriving from a copy with the
                    // name removed when it shadowed a
                    // const of the same name is not
                    // attempted — a self-named init is
                    // simply not a counter fact.
                    ConstEnv init_env = inner;
                    init_env.erase(c->value);
                    if (eval_const_int(c->children[0],
                                       init_env, v))
                        prev_init =
                            std::make_pair(c->value, v);
                }
            }
            return;
        }
        if (m->kind == NodeKind::WhileStmt) {
            bool v = false;
            if (!m->children.empty() &&
                eval_const_bool(m->children[0], env, v) &&
                !while_guaranteed.count(m.get()))
                while_guaranteed[m.get()] = v;
            for (auto& c : m->children) {
                ConstEnv inner = env;
                const_scan(c, inner);
            }
            return;
        }
        if (m->kind == NodeKind::IfStmt ||
            m->kind == NodeKind::ElifStmt) {
            bool v = false;
            if (!m->children.empty() &&
                eval_const_bool(m->children[0], env, v) &&
                !if_const.count(m.get()))
                if_const[m.get()] = v;
            for (auto& c : m->children) {
                ConstEnv inner = env;
                const_scan(c, inner);
            }
            return;
        }
        if (m->kind == NodeKind::PulseDecl ||
            m->kind == NodeKind::AsyncPulseDecl ||
            m->kind == NodeKind::MethodDecl) {
            ConstEnv inner = global_consts;
            for (auto& c : m->children) {
                if (c && c->kind == NodeKind::FieldDecl &&
                    !c->value.empty())
                    inner[c->value] = std::nullopt;
            }
            for (auto& c : m->children)
                const_scan(c, inner);
            return;
        }
        if (m->kind == NodeKind::LambdaExpr) {
            ConstEnv inner = env;
            for (auto& c : m->children) {
                if (c && c->kind == NodeKind::FieldDecl &&
                    !c->value.empty())
                    inner[c->value] = std::nullopt;
            }
            for (auto& c : m->children)
                const_scan(c, inner);
            return;
        }
        if (m->kind == NodeKind::ForStmt) {
            bool nonempty = false;
            if (!m->children.empty() && m->children[0] &&
                m->children[0]->kind ==
                    NodeKind::RangeExpr &&
                m->children[0]->children.size() >= 2) {
                long long lo = 0, hi = 0;
                nonempty =
                    eval_const_int(
                        m->children[0]->children[0], env,
                        lo) &&
                    eval_const_int(
                        m->children[0]->children[1], env,
                        hi) &&
                    lo < hi;
            }
            range_nonempty[m.get()] = nonempty;
            ConstEnv inner = env;
            if (!m->value.empty())
                inner[m->value] = std::nullopt;
            for (size_t i = 1; i < m->children.size();
                 i++)
                const_scan(m->children[i], inner);
            return;
        }
        if (m->kind == NodeKind::ProbeArm) {
            ConstEnv inner = env;
            auto bit = m->attrs.find("bindings");
            if (bit != m->attrs.end()) {
                std::string cur;
                for (char ch : bit->second + ",") {
                    if (ch == ',') {
                        if (!cur.empty())
                            inner[cur] = std::nullopt;
                        cur.clear();
                    } else cur += ch;
                }
            }
            for (auto& c : m->children)
                const_scan(c, inner);
            return;
        }
        if ((m->kind == NodeKind::AtomDecl ||
             m->kind == NodeKind::ShadowDecl ||
             m->kind == NodeKind::ConstDecl ||
             m->kind == NodeKind::FluxDecl ||
             m->kind == NodeKind::GlobalDecl) &&
            !m->value.empty()) {
            for (auto& c : m->children)
                const_scan(c, env);
            long long v = 0;
            if (m->kind == NodeKind::ConstDecl &&
                !m->children.empty() &&
                eval_const_int(m->children[0], env, v))
                env[m->value] = v;
            else
                env[m->value] = std::nullopt;
            return;
        }
        for (auto& c : m->children) {
            ConstEnv inner = env;
            const_scan(c, inner);
        }
    };

    std::function<void(const ASTNodePtr&)> visit_decl =
        [&](const ASTNodePtr& n) {
        if (!n) return;
        if ((n->kind == NodeKind::PulseDecl ||
             n->kind == NodeKind::AsyncPulseDecl ||
             n->kind == NodeKind::MethodDecl) && !n->value.empty()) {
            {
                ConstEnv env = global_consts;
                const_scan(n, env);
            }
            std::vector<Origin> origins;
            std::map<std::tuple<int, std::string, bool>, int>
                place_origin;
            std::vector<std::pair<int, int>> subset; // from -> into
            std::vector<Loan> loans;
            std::map<const ASTNode*, ResolvedPlace> resolved;
            std::map<const ASTNode*, int> use_loan;   // identifier
            std::map<const ASTNode*, int> decl_loan;  // decl node
            std::map<const ASTNode*, int> assign_loan; // reassign
            // Loans issued at a join where every incoming
            // path reassigns — all-branch if/else, or a
            // guaranteed-to-run loop whose body definitely
            // reassigns (old origin killed there).
            std::map<const ASTNode*, std::vector<int>>
                join_loans;
            std::map<const ASTNode*, int> lambda_depth_of;
            struct FlowSite {
                int from_origin;   // fresh origin for the value
                int placeholder;   // placeholder it flows into
                Span span;
                std::string what;  // "return", "assignment", …
            };
            std::vector<FlowSite> flow_sites;
            int return_placeholder = -1;
            int next_binding = 1;
            std::map<std::string, int> global_binding;
            auto new_origin = [&]() {
                Origin o;
                o.id = (int)origins.size();
                origins.push_back(o);
                return o.id;
            };
            auto origin_for_place =
                [&](const ResolvedPlace& rp, bool borrowed) {
                auto key = std::make_tuple(rp.binding, rp.suffix,
                                           borrowed);
                auto it = place_origin.find(key);
                if (it != place_origin.end()) return it->second;
                int id = new_origin();
                origins[id].binding = rp.binding;
                origins[id].suffix = rp.suffix;
                origins[id].display = rp.display;
                origins[id].local = rp.root_is_local;
                origins[id].borrowed = borrowed;
                place_origin[key] = id;
                return id;
            };
            // Origin ids an expression's borrow may come from:
            // a place (through a loan: the loan origin's places
            // with the sub-place appended), or a call whose
            // summary return sources name argument expressions
            // (recursively, so conditional origins compose
            // through two calls).
            std::function<void(const ASTNodePtr&, int, bool)>
                expr_flows_into =
                [&](const ASTNodePtr& e, int into, bool borrowed) {
                if (!e) return;
                auto rit = resolved.find(e.get());
                if (rit != resolved.end() && rit->second.ok) {
                    const ResolvedPlace& rp = rit->second;
                    if (rp.root_loan >= 0) {
                        // Reborrow: subset edge from each place
                        // origin of the source loan (suffix
                        // appended) into this origin. The source
                        // loan's places are its subset closure so
                        // far; loans are created in program order
                        // and a reborrow only names earlier loans.
                        int src = loans[rp.root_loan].origin;
                        std::set<int> src_places;
                        // closure of src over current edges
                        std::set<int> seen{src};
                        std::vector<int> work{src};
                        while (!work.empty()) {
                            int cur = work.back(); work.pop_back();
                            if (!origins[cur].display.empty())
                                src_places.insert(cur);
                            for (auto& ed : subset)
                                if (ed.second == cur &&
                                    seen.insert(ed.first).second)
                                    work.push_back(ed.first);
                        }
                        for (int pid : src_places) {
                            ResolvedPlace sub;
                            sub.ok = true;
                            sub.binding = origins[pid].binding;
                            sub.suffix = origins[pid].suffix + rp.suffix;
                            sub.display = origins[pid].display + rp.suffix;
                            sub.root_is_local = origins[pid].local;
                            subset.push_back(
                                {origin_for_place(sub, true), into});
                        }
                    } else {
                        subset.push_back(
                            {origin_for_place(rp, borrowed), into});
                        if (rp.root_placeholder >= 0)
                            subset.push_back(
                                {rp.root_placeholder, into});
                    }
                    return;
                }
                if (e->kind == NodeKind::CallExpr &&
                    !e->children.empty()) {
                    CallInfo info = call_info_of(e);
                    if (info.summary && info.summary->known) {
                        for (int idx :
                             info.summary->return_param_sources)
                            if (idx >= 0 &&
                                (size_t)idx + 1 < e->children.size())
                                expr_flows_into(e->children[idx + 1],
                                                into, true);
                        if (info.summary->return_self &&
                            e->children[0]->kind ==
                                NodeKind::MemberExpr &&
                            !e->children[0]->children.empty())
                            expr_flows_into(
                                e->children[0]->children[0], into,
                                true);
                    }
                }
            };

            // Forward scope walk: resolve names to binding
            // identities, create loans and subset edges.
            std::map<std::string, std::vector<Binding>> scope;
            auto lookup = [&](const std::string& name)
                -> const Binding* {
                auto it = scope.find(name);
                if (it == scope.end() || it->second.empty())
                    return nullptr;
                return &it->second.back();
            };
            // Whole-scope snapshot: a branch may also change
            // a binding's loan identity (reassignment split),
            // and the join must see the pre-branch identity.
            auto snapshot = [&]() { return scope; };
            auto restore =
                [&](const std::map<std::string,
                                   std::vector<Binding>>& snap) {
                    scope = snap;
                };
            int lambda_depth = 0;
            int control_depth = 0;
            // Record a value flowing into a placeholder origin
            // (illegal-subset check after subset closure).
            auto record_flow = [&](const ASTNodePtr& expr,
                                   int placeholder, const Span& span,
                                   const std::string& what) {
                if (!expr || placeholder < 0) return;
                int fresh = new_origin();
                size_t before = subset.size();
                expr_flows_into(expr, fresh, false);
                if (subset.size() == before) return;
                subset.push_back({fresh, placeholder});
                flow_sites.push_back({fresh, placeholder, span, what});
            };
            // Must-analysis: loans definitely reassigned on
            // every path through a block (statement-level
            // plain reassignments; a nested if/else or an
            // exhaustive probe contributes the
            // intersection of its branches/arms; a
            // guaranteed-to-run loop contributes its
            // body's definite reassignments, other loops
            // and a non-exhaustive probe contribute
            // nothing, they may not run). Shared by the
            // all-branch join kill and the guaranteed-loop
            // join kill.
            // A branch/arm that definitely returns never
            // reaches the join, so it is excluded from the
            // join intersection: every path that does reach
            // the join is a remaining branch (Polonius join
            // liveness is over reaching paths only). A
            // break/continue/yield before the return could
            // reach a loop join with the old origin, so any
            // such exit makes the shape conservative.
            // A probe guarantees some arm runs when it is
            // exhaustive: a wildcard arm, both bool arms,
            // or every variant of one enum named (the
            // constructor-coverage case of Maranget's
            // pattern-match exhaustiveness, JFP 2007; no
            // guards exist to make an arm fail, and a
            // missing variant keeps the join union).
            auto probe_exhaustive =
                [&](const ASTNodePtr& m) -> bool {
                if (!m || m->children.size() < 2)
                    return false;
                bool wild = false, bt = false, bf = false;
                bool all_bool = true, all_enum = true;
                std::string enum_name;
                std::set<std::string> covered;
                for (size_t i = 1;
                     i < m->children.size(); i++) {
                    auto& arm = m->children[i];
                    if (!arm) continue;
                    const std::string& v = arm->value;
                    if (v == "_") wild = true;
                    if (v == "true") bt = true;
                    else if (v == "false") bf = true;
                    else all_bool = false;
                    size_t dot = v.rfind('.');
                    if (dot == std::string::npos) {
                        all_enum = false;
                    } else {
                        std::string en =
                            v.substr(0, dot);
                        if (enum_name.empty())
                            enum_name = en;
                        else if (en != enum_name)
                            all_enum = false;
                        covered.insert(
                            v.substr(dot + 1));
                    }
                }
                if (wild) return true;
                if (all_bool && bt && bf) return true;
                if (all_enum && !enum_name.empty()) {
                    auto it =
                        enum_decl_nodes_.find(enum_name);
                    if (it == enum_decl_nodes_.end())
                        it = enum_decl_nodes_.find(
                            bare_type_name(enum_name));
                    if (it != enum_decl_nodes_.end()) {
                        int variants = 0;
                        for (auto& c :
                             it->second->children) {
                            if (!c || c->kind !=
                                          NodeKind::
                                              EnumVariant)
                                continue;
                            variants++;
                            if (!covered.count(c->value))
                                return false;
                        }
                        return variants > 0;
                    }
                }
                return false;
            };
            std::function<bool(const ASTNodePtr&)>
                contains_exit =
                [&](const ASTNodePtr& m) -> bool {
                if (!m) return false;
                if (m->kind == NodeKind::BreakStmt ||
                    m->kind == NodeKind::ContinueStmt ||
                    m->kind == NodeKind::YieldStmt)
                    return true;
                if (m->kind == NodeKind::WhileStmt ||
                    m->kind == NodeKind::ForStmt ||
                    m->kind == NodeKind::LambdaExpr ||
                    m->kind == NodeKind::PulseDecl ||
                    m->kind == NodeKind::AsyncPulseDecl ||
                    m->kind == NodeKind::MethodDecl)
                    return false;
                for (auto& c : m->children)
                    if (contains_exit(c)) return true;
                return false;
            };
            std::function<bool(const ASTNodePtr&)>
                definitely_returns =
                [&](const ASTNodePtr& m) -> bool {
                if (!m) return false;
                if (m->kind == NodeKind::ReturnStmt)
                    return true;
                if (m->kind == NodeKind::Block ||
                    m->kind == NodeKind::ElseStmt ||
                    m->kind == NodeKind::CapsuleBlock ||
                    m->kind == NodeKind::UnsafeBlock) {
                    for (auto& stmt : m->children) {
                        if (contains_exit(stmt))
                            return false;
                        if (definitely_returns(stmt))
                            return true;
                    }
                    return false;
                }
                if (m->kind == NodeKind::IfStmt ||
                    m->kind == NodeKind::ElifStmt) {
                    bool has_else = false;
                    bool any = false;
                    for (size_t i = 1;
                         i < m->children.size(); i++) {
                        auto& br = m->children[i];
                        if (!br) continue;
                        if (br->kind ==
                            NodeKind::ElseStmt)
                            has_else = true;
                        any = true;
                        bool br_returns =
                            (br->kind ==
                                 NodeKind::ElifStmt &&
                             br->children.size() >= 2)
                                ? definitely_returns(
                                      br->children[1])
                                : definitely_returns(br);
                        if (!br_returns) return false;
                    }
                    return has_else && any;
                }
                if (m->kind == NodeKind::ProbeStmt) {
                    bool any = false;
                    for (size_t i = 1;
                         i < m->children.size(); i++) {
                        auto& arm = m->children[i];
                        if (!arm) continue;
                        any = true;
                        bool arm_returns = false;
                        for (auto& c : arm->children) {
                            if (!c || c->kind !=
                                          NodeKind::Block)
                                continue;
                            if (contains_exit(c)) {
                                arm_returns = false;
                                break;
                            }
                            if (definitely_returns(c)) {
                                arm_returns = true;
                                break;
                            }
                        }
                        if (!arm_returns) return false;
                    }
                    return probe_exhaustive(m) && any;
                }
                return false;
            };
            // Does this if-branch (then-block, elif
            // then-block, or else) definitely return?
            auto branch_returns =
                [&](const ASTNodePtr& br) -> bool {
                if (!br) return false;
                if (br->kind == NodeKind::ElifStmt &&
                    br->children.size() >= 2)
                    return definitely_returns(
                        br->children[1]);
                return definitely_returns(br);
            };
            struct DefReassign {
                std::string name;
                int loan = -1;
                int binding = 0;
                std::vector<ASTNodePtr> rhss;
            };
            // Exit-order analysis (defined below, after
            // `definite`): can a break/continue targeting
            // a loop execute before a loan is reassigned.
            struct ExitOrder {
                bool exit_before = false;
                bool def = false;
            };
            std::function<ExitOrder(const ASTNodePtr&,
                                    const std::string&)>
                exit_order;
            // A loop guaranteed to run at least once:
            // `while true`, a const-bound `while` whose
            // condition constant-propagates true on
            // entry (counter-init adjacency included),
            // or `for` over a provably non-empty range
            // (literal or const-bound, recorded by
            // const_scan above).
            auto loop_guaranteed =
                [&](const ASTNodePtr& m) -> bool {
                if (!m || m->children.size() < 2)
                    return false;
                if (m->kind == NodeKind::WhileStmt) {
                    if (m->children[0] &&
                        m->children[0]->kind ==
                            NodeKind::BoolLit &&
                        m->children[0]->value == "true")
                        return true;
                    auto wit =
                        while_guaranteed.find(m.get());
                    return wit != while_guaranteed.end() &&
                           wit->second;
                }
                if (m->kind != NodeKind::ForStmt)
                    return false;
                auto it = range_nonempty.find(m.get());
                return it != range_nonempty.end() &&
                       it->second;
            };
            // Definite reassignments a guaranteed loop
            // contributes to its enclosing branch/block:
            // the body definitely reassigns the loan and
            // no break/continue targeting the loop can
            // leave it first, so every path past the loop
            // has overwritten the loan (the loop-join
            // kill, as a branch contribution). A loop
            // that may run zero times contributes nothing.
            std::function<std::map<std::string,
                                   DefReassign>(
                const ASTNodePtr&)>
                guaranteed_loop_defs;
            std::function<std::map<std::string,
                                   DefReassign>(
                const ASTNodePtr&)>
                definite =
                [&](const ASTNodePtr& blk)
                -> std::map<std::string,
                            DefReassign> {
                std::map<std::string, DefReassign>
                    out;
                if (!blk) return out;
                if (blk->kind == NodeKind::ElseStmt) {
                    for (auto& c : blk->children) {
                        auto sub = definite(c);
                        for (auto& kv : sub)
                            out[kv.first] = kv.second;
                    }
                    return out;
                }
                if (blk->kind == NodeKind::IfStmt ||
                    blk->kind == NodeKind::ElifStmt) {
                    // Const-known condition: only the
                    // taken side reaches the join, so
                    // its definite reassignments are the
                    // join's (no else arm needed when
                    // the condition is provably true; a
                    // provably false condition with a
                    // plain else arm is the else side).
                    {
                        auto cit =
                            if_const.find(blk.get());
                        if (cit != if_const.end() &&
                            cit->second &&
                            blk->children.size() >= 2) {
                            if (*cit->second)
                                return definite(
                                    blk->children[1]);
                            if (blk->kind ==
                                    NodeKind::IfStmt &&
                                blk->children.size() ==
                                    3 &&
                                blk->children[2] &&
                                blk->children[2]->kind ==
                                    NodeKind::ElseStmt)
                                return definite(
                                    blk->children[2]);
                        }
                    }
                    bool has_else = false;
                    std::map<std::string, DefReassign>
                        inter;
                    bool first = true;
                    for (size_t i = 1;
                         i < blk->children.size();
                         i++) {
                        auto& br = blk->children[i];
                        if (br && br->kind ==
                                      NodeKind::ElseStmt)
                            has_else = true;
                        // Elif is a flattened
                        // branch: its then-block is
                        // one path, the following
                        // elif/else children are
                        // the others.
                        // A returning branch never
                        // reaches the join: excluded.
                        if (branch_returns(br))
                            continue;
                        auto sub =
                            (br && br->kind ==
                                       NodeKind::ElifStmt &&
                             br->children.size() >= 2)
                                ? definite(
                                      br->children[1])
                                : definite(br);
                        if (first) {
                            inter = sub;
                            first = false;
                        } else {
                            std::map<std::string,
                                     DefReassign>
                                keep;
                            for (auto& kv : inter)
                                if (sub.count(kv.first)) {
                                    keep[kv.first] =
                                        kv.second;
                                    auto& extra =
                                        sub.at(kv.first)
                                            .rhss;
                                    keep[kv.first]
                                        .rhss.insert(
                                            keep[kv.first]
                                                .rhss.end(),
                                            extra.begin(),
                                            extra.end());
                                }
                            inter = keep;
                        }
                    }
                    return has_else && !first ? inter
                                    : std::map<
                                          std::string,
                                          DefReassign>{};
                }
                if (blk->kind == NodeKind::ProbeStmt) {
                    // Probe-arm join: only an exhaustive
                    // probe (wildcard, both bool arms, or
                    // every enum variant) guarantees some
                    // arm runs, so only then does the
                    // intersection of the
                    // arms' definite reassignments hold at
                    // the join (the same must-analysis as
                    // if/else; Polonius loan liveness at a
                    // join is the union of the paths, and a
                    // loan overwritten on every path is
                    // dead there). A pattern binding shadows
                    // the outer loan of the same name in
                    // its arm, so that arm contributes
                    // nothing for the name.
                    bool has_wildcard =
                        probe_exhaustive(blk);
                    std::map<std::string, DefReassign>
                        inter;
                    bool first = true;
                    for (size_t i = 1;
                         i < blk->children.size(); i++) {
                        auto& arm = blk->children[i];
                        if (!arm) continue;
                        std::map<std::string, DefReassign>
                            sub;
                        for (auto& c : arm->children) {
                            if (!c ||
                                c->kind != NodeKind::Block)
                                continue;
                            auto part = definite(c);
                            for (auto& kv : part)
                                sub[kv.first] = kv.second;
                        }
                        // A returning arm never reaches
                        // the join: excluded.
                        {
                            bool arm_returns = false;
                            for (auto& c : arm->children) {
                                if (!c || c->kind !=
                                              NodeKind::Block)
                                    continue;
                                if (contains_exit(c)) {
                                    arm_returns = false;
                                    break;
                                }
                                if (definitely_returns(c)) {
                                    arm_returns = true;
                                    break;
                                }
                            }
                            if (arm_returns) continue;
                        }
                        auto bit =
                            arm->attrs.find("bindings");
                        if (bit != arm->attrs.end() &&
                            !bit->second.empty()) {
                            size_t start = 0;
                            const std::string& joined =
                                bit->second;
                            while (start <= joined.size()) {
                                size_t comma = joined.find(
                                    ',', start);
                                std::string name =
                                    joined.substr(
                                        start,
                                        comma ==
                                                std::string::
                                                    npos
                                            ? std::string::npos
                                            : comma - start);
                                if (!name.empty())
                                    sub.erase(name);
                                if (comma ==
                                    std::string::npos)
                                    break;
                                start = comma + 1;
                            }
                        }
                        if (first) {
                            inter = sub;
                            first = false;
                        } else {
                            std::map<std::string,
                                     DefReassign>
                                keep;
                            for (auto& kv : inter)
                                if (sub.count(kv.first) &&
                                    sub.at(kv.first).loan ==
                                        kv.second.loan &&
                                    sub.at(kv.first)
                                            .binding ==
                                        kv.second.binding) {
                                    keep[kv.first] =
                                        kv.second;
                                    auto& extra =
                                        sub.at(kv.first)
                                            .rhss;
                                    keep[kv.first]
                                        .rhss.insert(
                                            keep[kv.first]
                                                .rhss.end(),
                                            extra.begin(),
                                            extra.end());
                                }
                            inter = keep;
                        }
                    }
                    return has_wildcard && !first
                               ? inter
                               : std::map<std::string,
                                          DefReassign>{};
                }
                if (blk->kind == NodeKind::UnsafeBlock ||
                    blk->kind == NodeKind::CapsuleBlock)
                    return blk->children.empty()
                               ? out
                               : definite(blk->children[0]);
                if (blk->kind != NodeKind::Block)
                    return out;
                std::set<std::string> declared;
                for (auto& stmt : blk->children) {
                    if (!stmt) continue;
                    if ((stmt->kind ==
                             NodeKind::AtomDecl ||
                         stmt->kind ==
                             NodeKind::ShadowDecl ||
                         stmt->kind ==
                             NodeKind::ConstDecl ||
                         stmt->kind ==
                             NodeKind::FluxDecl) &&
                        !stmt->value.empty()) {
                        declared.insert(stmt->value);
                        out.erase(stmt->value);
                        continue;
                    }
                    if (stmt->kind ==
                            NodeKind::ExprStmt &&
                        !stmt->children.empty() &&
                        stmt->children[0]->kind ==
                            NodeKind::AssignExpr &&
                        stmt->children[0]
                                ->children.size() >= 2) {
                        auto& asg = stmt->children[0];
                        auto& t = asg->children[0];
                        if (t->kind ==
                                NodeKind::Identifier &&
                            !declared.count(t->value) &&
                            (asg->value == "=" ||
                             asg->value.empty())) {
                            if (const Binding* b =
                                    lookup(t->value))
                                if (b->loan >= 0 &&
                                    loans[b->loan].mut)
                                    out[t->value] =
                                        DefReassign{
                                            t->value,
                                            b->loan,
                                            b->id,
                                            {asg->children[1]}};
                        }
                        continue;
                    }
                    if (stmt->kind ==
                            NodeKind::IfStmt ||
                        stmt->kind ==
                            NodeKind::ElifStmt ||
                        stmt->kind ==
                            NodeKind::ProbeStmt) {
                        auto sub = definite(stmt);
                        for (auto& kv : sub)
                            if (!declared.count(kv.first))
                                out[kv.first] = kv.second;
                    }
                    if (stmt->kind ==
                            NodeKind::UnsafeBlock ||
                        stmt->kind ==
                            NodeKind::CapsuleBlock) {
                        auto sub = definite(stmt);
                        for (auto& kv : sub)
                            if (!declared.count(kv.first))
                                out[kv.first] = kv.second;
                    }
                    if (stmt->kind ==
                            NodeKind::WhileStmt ||
                        stmt->kind ==
                            NodeKind::ForStmt) {
                        auto sub =
                            guaranteed_loop_defs(stmt);
                        for (auto& kv : sub)
                            if (!declared.count(kv.first))
                                out[kv.first] = kv.second;
                    }
                }
                return out;
            };
            // Order analysis for the loop-join kill: can a
            // break/continue targeting this loop execute
            // before `name` is plainly reassigned, and does
            // every non-exiting path through the node
            // reassign it? A break after the reassignment
            // still reaches the join with the loan
            // overwritten, so only exits before it block
            // the kill. Nested loops' exits target them,
            // not this loop; a return never reaches the
            // join. Anything unprovable (probe arms,
            // shadowing declarations) stays conservative.
            exit_order =
                [&](const ASTNodePtr& m,
                    const std::string& name) -> ExitOrder {
                if (!m) return {};
                if (m->kind == NodeKind::BreakStmt ||
                    m->kind == NodeKind::ContinueStmt ||
                    m->kind == NodeKind::YieldStmt)
                    return {true, false};
                if (m->kind == NodeKind::WhileStmt ||
                    m->kind == NodeKind::ForStmt) {
                    // Nested guaranteed loop: its exits
                    // target it, not the enclosing loop,
                    // and it definitely reassigns the loan
                    // before any of them exactly when the
                    // loop-join kill applies to it — so
                    // the enclosing loop sees a definite
                    // reassignment with no exit before it.
                    // A loop that may run zero times, or
                    // break before reassigning, contributes
                    // nothing.
                    if (guaranteed_loop_defs(m).count(name))
                        return {false, true};
                    return {};
                }
                if (m->kind == NodeKind::LambdaExpr ||
                    m->kind == NodeKind::PulseDecl ||
                    m->kind == NodeKind::AsyncPulseDecl ||
                    m->kind == NodeKind::ReturnStmt)
                    return {};
                if (m->kind == NodeKind::UnsafeBlock ||
                    m->kind == NodeKind::CapsuleBlock)
                    return m->children.empty()
                               ? ExitOrder{}
                               : exit_order(m->children[0],
                                            name);
                if (m->kind == NodeKind::Block ||
                    m->kind == NodeKind::ElseStmt) {
                    ExitOrder out;
                    for (auto& stmt : m->children) {
                        if (out.def) break;
                        if (stmt &&
                            (stmt->kind ==
                                 NodeKind::AtomDecl ||
                             stmt->kind ==
                                 NodeKind::ShadowDecl ||
                             stmt->kind ==
                                 NodeKind::ConstDecl ||
                             stmt->kind ==
                                 NodeKind::FluxDecl) &&
                            stmt->value == name)
                            break; // shadowed: outer loan
                                   // never reassigned here
                        ExitOrder sub =
                            exit_order(stmt, name);
                        out.exit_before =
                            out.exit_before ||
                            sub.exit_before;
                        out.def = out.def || sub.def;
                    }
                    return out;
                }
                if (m->kind == NodeKind::IfStmt ||
                    m->kind == NodeKind::ElifStmt) {
                    bool has_else = false;
                    bool all_def = m->children.size() >= 2;
                    ExitOrder out;
                    for (size_t i = 1;
                         i < m->children.size(); i++) {
                        auto& br = m->children[i];
                        if (br && br->kind ==
                                      NodeKind::ElseStmt)
                            has_else = true;
                        ExitOrder sub =
                            (br && br->kind ==
                                       NodeKind::ElifStmt &&
                             br->children.size() >= 2)
                                ? exit_order(
                                      br->children[1], name)
                                : exit_order(br, name);
                        // A returning branch never
                        // reaches the loop join either.
                        if (branch_returns(br))
                            sub = {false, true};
                        out.exit_before =
                            out.exit_before ||
                            sub.exit_before;
                        all_def = all_def && sub.def;
                    }
                    out.def = has_else && all_def;
                    return out;
                }
                if (m->kind == NodeKind::ProbeStmt) {
                    // Nested probe join inside a guaranteed
                    // loop: an exhaustive probe always runs
                    // some arm, so the loan is definite
                    // when every arm reassigns it before
                    // any break/continue targeting the
                    // loop; a returning arm never reaches
                    // the join, a pattern binding shadowing
                    // the loan contributes nothing, and a
                    // non-exhaustive probe may run no arm.
                    bool has_wildcard =
                        probe_exhaustive(m);
                    bool all_def = m->children.size() >= 2;
                    ExitOrder out;
                    for (size_t i = 1;
                         i < m->children.size(); i++) {
                        auto& arm = m->children[i];
                        if (!arm) continue;
                        bool shadowed = false;
                        auto bit =
                            arm->attrs.find("bindings");
                        if (bit != arm->attrs.end()) {
                            size_t start = 0;
                            const std::string& joined =
                                bit->second;
                            while (start <= joined.size()) {
                                size_t comma = joined.find(
                                    ',', start);
                                std::string nm =
                                    joined.substr(
                                        start,
                                        comma ==
                                                std::string::
                                                    npos
                                            ? std::string::npos
                                            : comma - start);
                                if (nm == name)
                                    shadowed = true;
                                if (comma ==
                                    std::string::npos)
                                    break;
                                start = comma + 1;
                            }
                        }
                        ExitOrder sub;
                        bool arm_returns = false;
                        for (auto& c : arm->children) {
                            if (!c || c->kind !=
                                          NodeKind::Block)
                                continue;
                            if (contains_exit(c)) {
                                arm_returns = false;
                                break;
                            }
                            if (definitely_returns(c)) {
                                arm_returns = true;
                                break;
                            }
                        }
                        if (arm_returns)
                            sub = {false, true};
                        else if (!shadowed)
                            for (auto& c : arm->children) {
                                if (!c || c->kind !=
                                              NodeKind::Block)
                                    continue;
                                ExitOrder part =
                                    exit_order(c, name);
                                sub.exit_before =
                                    sub.exit_before ||
                                    part.exit_before;
                                sub.def =
                                    sub.def || part.def;
                            }
                        out.exit_before =
                            out.exit_before ||
                            sub.exit_before;
                        all_def = all_def && sub.def;
                    }
                    out.def = has_wildcard && all_def;
                    return out;
                }
                if (m->kind == NodeKind::ExprStmt &&
                    !m->children.empty() &&
                    m->children[0]->kind ==
                        NodeKind::AssignExpr &&
                    m->children[0]->children.size() >= 2) {
                    auto& asg = m->children[0];
                    auto& t = asg->children[0];
                    if (t->kind == NodeKind::Identifier &&
                        t->value == name &&
                        (asg->value == "=" ||
                         asg->value.empty()))
                        return {false, true};
                    return {};
                }
                // Any other statement: an exit nested in it
                // may run before any reassignment it
                // contains.
                ExitOrder out;
                for (auto& c : m->children) {
                    ExitOrder sub = exit_order(c, name);
                    out.exit_before =
                        out.exit_before || sub.exit_before;
                }
                return out;
            };
            guaranteed_loop_defs =
                [&](const ASTNodePtr& m)
                -> std::map<std::string, DefReassign> {
                std::map<std::string, DefReassign> out;
                if (!loop_guaranteed(m)) return out;
                for (auto& kv : definite(m->children[1])) {
                    ExitOrder eo =
                        exit_order(m->children[1], kv.first);
                    if (eo.def && !eo.exit_before)
                        out[kv.first] = kv.second;
                }
                return out;
            };
            // Issue fresh join loans for a guaranteed loop
            // whose body definitely reassigns each loan
            // before any exit targeting the loop.
            auto issue_loop_join =
                [&](const ASTNodePtr& m,
                    const std::map<std::string, DefReassign>&
                        loop_defs) {
                if (m->children.size() < 2) return;
                for (auto& kv : loop_defs) {
                    ExitOrder eo =
                        exit_order(m->children[1], kv.first);
                    if (!eo.def || eo.exit_before) continue;
                    Loan loan;
                    loan.name = kv.first;
                    loan.mut = true;
                    loan.span = span_with_extent(m);
                    loan.lambda_depth = lambda_depth;
                    loan.origin = new_origin();
                    size_t edges_before = subset.size();
                    for (auto& rhs : kv.second.rhss)
                        expr_flows_into(rhs, loan.origin,
                                        false);
                    if (subset.size() == edges_before)
                        continue;
                    int id = (int)loans.size();
                    loans.push_back(std::move(loan));
                    join_loans[m.get()].push_back(id);
                    auto sit = scope.find(kv.first);
                    if (sit != scope.end() &&
                        !sit->second.empty() &&
                        sit->second.back().id ==
                            kv.second.binding)
                        sit->second.back().loan = id;
                }
            };
            // Block-join kill: a capsule/unsafe block is
            // straight-line, so a loan definitely
            // reassigned on every path through it (plain
            // reassignment, nested branch/probe join,
            // guaranteed loop) is killed at the block
            // exit and the fresh loan's origin is the
            // union of the final right-hand sides. The
            // walk snapshot/restore around the block
            // would otherwise resurrect the pre-block
            // origin. Only at control depth 0; inside a
            // branch/loop the enclosing join's
            // definite() already accounts for the block.
            auto issue_block_join =
                [&](const ASTNodePtr& m) {
                if (m->children.empty()) return;
                for (auto& kv : definite(m)) {
                    ExitOrder eo =
                        exit_order(m->children[0],
                                   kv.first);
                    if (!eo.def || eo.exit_before) continue;
                    Loan loan;
                    loan.name = kv.first;
                    loan.mut = true;
                    loan.span = span_with_extent(m);
                    loan.lambda_depth = lambda_depth;
                    loan.origin = new_origin();
                    size_t edges_before = subset.size();
                    for (auto& rhs : kv.second.rhss)
                        expr_flows_into(rhs, loan.origin,
                                        false);
                    if (subset.size() == edges_before)
                        continue;
                    int id = (int)loans.size();
                    loans.push_back(std::move(loan));
                    join_loans[m.get()].push_back(id);
                    auto sit = scope.find(kv.first);
                    if (sit != scope.end() &&
                        !sit->second.empty() &&
                        sit->second.back().id ==
                            kv.second.binding)
                        sit->second.back().loan = id;
                }
            };
            std::function<void(const ASTNodePtr&)> walk =
                [&](const ASTNodePtr& m) {
                if (!m) return;
                if (m != n && (m->kind == NodeKind::PulseDecl ||
                               m->kind == NodeKind::AsyncPulseDecl ||
                               m->kind == NodeKind::MethodDecl))
                    return;
                // Record the resolved place of this node under
                // the scope in force here.
                {
                    std::string place = place_of(m);
                    if (!place.empty()) {
                        ResolvedPlace rp;
                        rp.ok = true;
                        rp.display = place;
                        rp.root = lys_place_root(place);
                        rp.suffix = place.substr(rp.root.size());
                        if (const Binding* b = lookup(rp.root)) {
                            rp.binding = b->id;
                            rp.root_loan = b->loan;
                            rp.root_is_param = b->is_param;
                            rp.root_is_local = !b->is_param;
                            rp.root_placeholder = b->placeholder;
                        } else {
                            auto git = global_binding.find(rp.root);
                            if (git == global_binding.end())
                                git = global_binding.emplace(
                                    rp.root, -(int)global_binding.size() - 1).first;
                            rp.binding = git->second;
                        }
                        resolved[m.get()] = rp;
                        if (m->kind == NodeKind::Identifier &&
                            rp.root_loan >= 0)
                            use_loan[m.get()] = rp.root_loan;
                    }
                }
                switch (m->kind) {
                    case NodeKind::Block:
                    case NodeKind::ElseStmt:
                    case NodeKind::QuantumStmt:
                    case NodeKind::VortexStmt: {
                        auto snap = snapshot();
                        for (auto& c : m->children) walk(c);
                        restore(snap);
                        return;
                    }
                    case NodeKind::CapsuleBlock:
                    case NodeKind::UnsafeBlock: {
                        auto snap = snapshot();
                        for (auto& c : m->children) walk(c);
                        restore(snap);
                        if (control_depth == 0)
                            issue_block_join(m);
                        return;
                    }
                    case NodeKind::IfStmt:
                    case NodeKind::ElifStmt:
                    case NodeKind::ProbeStmt: {
                        if (!m->children.empty()) walk(m->children[0]);
                        // All-branch reassign kill: collect,
                        // per branch, the loans definitely
                        // reassigned on every path through
                        // that branch (statement-level plain
                        // reassignments; a nested if/else
                        // contributes the intersection of its
                        // branches; loops contribute
                        // nothing, they may not run). An
                        // exhaustive probe (wildcard, both
                        // bool arms, every enum variant) is
                        // the same join over its arms: some
                        // arm always runs, so a loan
                        // reassigned in every arm is killed
                        // at the join and the fresh loan's
                        // origin is the union of the arms'
                        // right-hand sides (`definite`
                        // already intersected the arms,
                        // pattern shadowing included); a
                        // non-exhaustive probe may run no
                        // arm and the union stays. Only at
                        // control depth 0 — a nested branch
                        // join still unions conservatively.
                        bool all_branch =
                            control_depth == 0 &&
                            ((m->kind == NodeKind::IfStmt &&
                              m->children.size() >= 2) ||
                             (m->kind ==
                                  NodeKind::ProbeStmt &&
                              m->children.size() >= 2));
                        std::vector<std::map<std::string,
                                             DefReassign>>
                            branch_defs;
                        if (all_branch &&
                            m->kind == NodeKind::IfStmt) {
                            // Const-known condition: the
                            // join loan comes from the
                            // taken side alone.
                            auto cit =
                                if_const.find(m.get());
                            if (cit != if_const.end() &&
                                cit->second &&
                                *cit->second) {
                                if (!branch_returns(
                                        m->children[1]))
                                    branch_defs.push_back(
                                        definite(
                                            m->children[1]));
                                all_branch =
                                    !branch_defs.empty();
                            } else if (
                                cit != if_const.end() &&
                                cit->second &&
                                !*cit->second &&
                                m->children.size() == 3 &&
                                m->children[2] &&
                                m->children[2]->kind ==
                                    NodeKind::ElseStmt) {
                                if (!branch_returns(
                                        m->children[2]))
                                    branch_defs.push_back(
                                        definite(
                                            m->children[2]));
                                all_branch =
                                    !branch_defs.empty();
                            } else if (
                                m->children.size() < 3) {
                                all_branch = false;
                            } else {
                            bool has_else = false;
                            for (size_t i = 1;
                                 i < m->children.size(); i++) {
                                auto& br = m->children[i];
                                if (br && br->kind ==
                                              NodeKind::ElseStmt)
                                    has_else = true;
                                // Returning branches never
                                // reach the join.
                                if (branch_returns(br))
                                    continue;
                                branch_defs.push_back(
                                    (br && br->kind ==
                                               NodeKind::ElifStmt &&
                                     br->children.size() >= 2)
                                        ? definite(br->children[1])
                                        : definite(br));
                            }
                            all_branch = has_else;
                            }
                        } else if (all_branch) {
                            all_branch =
                                probe_exhaustive(m);
                            if (all_branch)
                                branch_defs.push_back(
                                    definite(m));
                        }
                        control_depth++;
                        for (size_t i = 1; i < m->children.size(); i++) {
                            auto snap = snapshot();
                            walk(m->children[i]);
                            restore(snap);
                        }
                        control_depth--;
                        if (all_branch && !branch_defs.empty()) {
                            // Loans reassigned on every branch:
                            // issue a fresh loan at the join
                            // whose origin is the union of the
                            // branches' final right-hand sides;
                            // the pre-branch origin is killed.
                            for (auto& kv : branch_defs[0]) {
                                bool every = true;
                                for (size_t i = 1;
                                     i < branch_defs.size(); i++)
                                    if (!branch_defs[i].count(
                                            kv.first) ||
                                        branch_defs[i]
                                                .at(kv.first)
                                                .loan != kv.second.loan)
                                        every = false;
                                if (!every) continue;
                                Loan loan;
                                loan.name = kv.first;
                                loan.mut = true;
                                loan.span = span_with_extent(m);
                                loan.lambda_depth = lambda_depth;
                                loan.origin = new_origin();
                                size_t edges_before = subset.size();
                                for (auto& bd : branch_defs)
                                    for (auto& rhs :
                                         bd.at(kv.first).rhss)
                                        expr_flows_into(
                                            rhs, loan.origin,
                                            false);
                                if (subset.size() == edges_before)
                                    continue;
                                int id = (int)loans.size();
                                loans.push_back(std::move(loan));
                                join_loans[m.get()].push_back(id);
                                auto sit = scope.find(kv.first);
                                if (sit != scope.end() &&
                                    !sit->second.empty() &&
                                    sit->second.back().id ==
                                        kv.second.binding)
                                    sit->second.back().loan = id;
                            }
                        }
                        return;
                    }
                    case NodeKind::WhileStmt: {
                        if (!m->children.empty()) walk(m->children[0]);
                        // Loop-join kill, `while true` form:
                        // the body runs at least once, so
                        // when it definitely reassigns a
                        // loan before any break/continue
                        // targeting the loop, every path
                        // reaching the join has overwritten
                        // it and the pre-loop origin is dead
                        // there. Any other condition may run
                        // zero times and keeps the union.
                        // Only at control depth 0.
                        std::map<std::string, DefReassign>
                            loop_defs;
                        bool guaranteed =
                            control_depth == 0 &&
                            loop_guaranteed(m);
                        if (guaranteed)
                            loop_defs =
                                definite(m->children[1]);
                        control_depth++;
                        auto snap = snapshot();
                        for (size_t i = 1;
                             i < m->children.size(); i++)
                            walk(m->children[i]);
                        restore(snap);
                        control_depth--;
                        if (guaranteed)
                            issue_loop_join(m, loop_defs);
                        return;
                    }
                    case NodeKind::ForStmt: {
                        if (!m->children.empty()) walk(m->children[0]);
                        // Loop-join kill: a `for` over a
                        // provably non-empty range runs its
                        // body at least once. When the body
                        // definitely reassigns a loan on
                        // every path and no break/continue
                        // targeting this loop can leave it
                        // first, every path reaching the join
                        // has overwritten the loan, so the
                        // pre-loop origin is killed there
                        // (fresh loan, body RHS origins
                        // only). Only at control depth 0; a
                        // loop that may run zero times keeps
                        // the branch-join union.
                        std::map<std::string, DefReassign>
                            loop_defs;
                        bool guaranteed =
                            control_depth == 0 &&
                            loop_guaranteed(m);
                        if (guaranteed)
                            loop_defs = definite(
                                m->children[1]);
                        control_depth++;
                        auto snap = snapshot();
                        if (!m->value.empty())
                            scope[m->value].push_back(
                                Binding{next_binding++, -1, false});
                        for (size_t i = 1; i < m->children.size(); i++)
                            walk(m->children[i]);
                        restore(snap);
                        control_depth--;
                        if (guaranteed)
                            issue_loop_join(m, loop_defs);
                        return;
                    }
                    case NodeKind::ProbeArm: {
                        auto snap = snapshot();
                        auto bit = m->attrs.find("bindings");
                        if (bit != m->attrs.end()) {
                            std::string cur;
                            for (char ch : bit->second + ",") {
                                if (ch == ',') {
                                    if (!cur.empty())
                                        scope[cur].push_back(Binding{
                                            next_binding++, -1, false});
                                    cur.clear();
                                } else cur += ch;
                            }
                        }
                        for (auto& c : m->children) walk(c);
                        restore(snap);
                        return;
                    }
                    case NodeKind::LambdaExpr: {
                        auto snap = snapshot();
                        int saved_control = control_depth;
                        control_depth = 0;
                        lambda_depth++;
                        lambda_depth_of[m.get()] = lambda_depth;
                        for (auto& c : m->children) {
                            if (c && c->kind == NodeKind::FieldDecl &&
                                !c->value.empty())
                                scope[c->value].push_back(Binding{
                                    next_binding++, -1, true});
                            else
                                walk(c);
                        }
                        lambda_depth--;
                        control_depth = saved_control;
                        restore(snap);
                        return;
                    }
                    case NodeKind::AtomDecl:
                    case NodeKind::ShadowDecl:
                    case NodeKind::ConstDecl:
                    case NodeKind::FluxDecl: {
                        if (!m->children.empty()) walk(m->children[0]);
                        Binding b{next_binding++, -1, false};
                        std::string q = qualifier_of(m->extra);
                        if ((q == "ref" || q == "mut_ref") &&
                            !m->value.empty() && !m->children.empty()) {
                            Loan loan;
                            loan.name = m->value;
                            loan.mut = q == "mut_ref";
                            loan.span = span_with_extent(m);
                            loan.lambda_depth = lambda_depth;
                            loan.origin = new_origin();
                            size_t edges_before = subset.size();
                            expr_flows_into(m->children[0],
                                            loan.origin, false);
                            if (subset.size() > edges_before) {
                                b.loan = (int)loans.size();
                                decl_loan[m.get()] = b.loan;
                                loans.push_back(std::move(loan));
                            }
                        }
                        if (!m->value.empty())
                            scope[m->value].push_back(b);
                        return;
                    }
                    case NodeKind::ReturnStmt:
                    case NodeKind::YieldStmt: {
                        for (auto& c : m->children) walk(c);
                        if (return_placeholder >= 0 &&
                            !m->children.empty())
                            record_flow(m->children[0],
                                        return_placeholder, m->span,
                                        "return");
                        return;
                    }
                    case NodeKind::AssignExpr: {
                        for (auto& c : m->children) walk(c);
                        if (m->children.size() >= 2) {
                            auto rit = resolved.find(
                                m->children[0].get());
                            if (rit != resolved.end() &&
                                rit->second.root_placeholder >= 0)
                                record_flow(m->children[1],
                                            rit->second.root_placeholder,
                                            m->span, "assignment");
                            // Per-point subset step: a
                            // straight-line reassignment of a
                            // mut_ref loan issues a fresh loan
                            // at this point, subset edges from
                            // the new right-hand side only.
                            // Later uses resolve to the new
                            // loan; the old loan is killed
                            // here by liveness. Inside a
                            // branch/loop there is no split:
                            // the new origins flow into the
                            // existing loan's origin, so the
                            // join sees the union of origins
                            // the loan may borrow.
                            auto& target = m->children[0];
                            bool plain =
                                target->kind ==
                                    NodeKind::Identifier &&
                                (m->value == "=" ||
                                 m->value.empty());
                            if (plain && control_depth == 0 &&
                                rit != resolved.end() &&
                                rit->second.root_loan >= 0 &&
                                loans[rit->second.root_loan].mut) {
                                Loan loan;
                                loan.name = target->value;
                                loan.mut = true;
                                loan.span = span_with_extent(m);
                                loan.lambda_depth = lambda_depth;
                                loan.origin = new_origin();
                                size_t edges_before = subset.size();
                                expr_flows_into(m->children[1],
                                                loan.origin, false);
                                if (subset.size() > edges_before) {
                                    int id = (int)loans.size();
                                    loans.push_back(std::move(loan));
                                    assign_loan[m.get()] = id;
                                    auto sit = scope.find(
                                        target->value);
                                    if (sit != scope.end() &&
                                        !sit->second.empty() &&
                                        sit->second.back().id ==
                                            rit->second.binding)
                                        sit->second.back().loan = id;
                                }
                            } else if (plain && control_depth > 0 &&
                                       rit != resolved.end() &&
                                       rit->second.root_loan >= 0) {
                                // Branch/loop join union: the
                                // loan may still borrow its old
                                // origin (branch not taken) or
                                // the new one (taken), so both
                                // flow into its origin.
                                expr_flows_into(
                                    m->children[1],
                                    loans[rit->second.root_loan]
                                        .origin,
                                    false);
                            }
                        }
                        return;
                    }
                    case NodeKind::CallExpr: {
                        for (auto& c : m->children) walk(c);
                        if (!m->children.empty() && m->children[0]) {
                            auto& callee = m->children[0];
                            // Storing builtin/method on a
                            // placeholder receiver: x.push(r).
                            if (callee->kind == NodeKind::MemberExpr &&
                                callee->children.size() >= 1 &&
                                lys_mutating_methods().count(
                                    callee->value)) {
                                auto rit = resolved.find(
                                    callee->children[0].get());
                                if (rit != resolved.end() &&
                                    rit->second.root_placeholder >= 0)
                                    for (size_t i = 1;
                                         i < m->children.size(); i++)
                                        record_flow(
                                            m->children[i],
                                            rit->second.root_placeholder,
                                            m->span, "store");
                            }
                            // Callee summary stores/escapes the
                            // parameter: the argument flows into
                            // the callee's placeholder.
                            CallInfo info = call_info_of(m);
                            if (info.summary && info.summary->known) {
                                for (size_t i = 1;
                                     i < m->children.size(); i++) {
                                    int pi = (int)i - 1;
                                    const auto& sum = *info.summary;
                                    if (sum.escapes_params.count(pi) ||
                                        sum.stores_params.count(pi) ||
                                        sum.stores_params_into.count(pi)) {
                                        int ph = new_origin();
                                        origins[ph].placeholder = true;
                                        origins[ph].label =
                                            "stored parameter of `" +
                                            (callee->kind ==
                                                 NodeKind::Identifier
                                                 ? callee->value
                                                 : callee->value) +
                                            "`";
                                        record_flow(m->children[i], ph,
                                                    m->span, "call");
                                    }
                                }
                            }
                        }
                        return;
                    }
                    default:
                        for (auto& c : m->children) walk(c);
                        return;
                }
            };
            // Parameters (and self) are bindings in force for
            // the whole body. A ref/mut_ref parameter (and
            // self) gets a placeholder origin: the unknown
            // loans behind it. A borrow return gets one too.
            for (auto& c : n->children) {
                if (!c || c->kind != NodeKind::FieldDecl ||
                    c->value.empty())
                    continue;
                Binding b{next_binding++, -1, true, -1};
                std::string q = qualifier_of(c->extra);
                if (q == "ref" || q == "mut_ref" ||
                    c->value == "self") {
                    b.placeholder = new_origin();
                    origins[b.placeholder].placeholder = true;
                    origins[b.placeholder].label =
                        c->value == "self"
                            ? std::string("self")
                            : "parameter `" + c->value + "`";
                }
                scope[c->value].push_back(b);
            }
            {
                std::string rq = qualifier_of(n->extra2);
                if (rq == "ref" || rq == "mut_ref") {
                    return_placeholder = new_origin();
                    origins[return_placeholder].placeholder = true;
                    origins[return_placeholder].label = "return";
                }
            }
            for (auto& c : n->children)
                if (c && c->kind == NodeKind::Block) walk(c);
            if (loans.empty() && flow_sites.empty()) return;

            // Subset closure (R1–R3 fixpoint): each loan's
            // origin place set is every place origin that flows
            // into its origin, transitively.
            for (auto& loan : loans) {
                std::set<int> seen{loan.origin};
                std::vector<int> work{loan.origin};
                while (!work.empty()) {
                    int cur = work.back(); work.pop_back();
                    if (!origins[cur].display.empty())
                        loan.places.insert(cur);
                    for (auto& ed : subset)
                        if (ed.second == cur &&
                            seen.insert(ed.first).second)
                            work.push_back(ed.first);
                }
            }

            // Illegal subset (XP3021): a local place origin in
            // the subset closure of a value flowing into a
            // placeholder means a local loan would outlive its
            // origin. XP3005 already reporting the same line
            // (return of a local borrow) suppresses the
            // duplicate.
            {
                std::set<std::pair<uint32_t, int>> reported_flow;
                for (auto& site : flow_sites) {
                    std::set<int> seen{site.from_origin};
                    std::vector<int> work{site.from_origin};
                    const Origin* local_place = nullptr;
                    while (!work.empty() && !local_place) {
                        int cur = work.back(); work.pop_back();
                        if (origins[cur].local &&
                            origins[cur].borrowed &&
                            !origins[cur].display.empty()) {
                            local_place = &origins[cur];
                            break;
                        }
                        for (auto& ed : subset)
                            if (ed.second == cur &&
                                seen.insert(ed.first).second)
                                work.push_back(ed.first);
                    }
                    if (!local_place) continue;
                    bool xp3005_same_line = false;
                    for (auto& d : diags_)
                        if (d.code == "XP3005" &&
                            d.span.file == site.span.file &&
                            d.span.line == site.span.line)
                            xp3005_same_line = true;
                    if (xp3005_same_line) continue;
                    if (!reported_flow.insert(
                            {site.span.line, site.placeholder}).second)
                        continue;
                    error("XP3021", site.span,
                          "local loan of `" + local_place->display +
                          "` flows into placeholder origin `" +
                          origins[site.placeholder].label +
                          "` (" + site.what + "): the borrow would "
                          "outlive `" + local_place->display +
                          "`, which is destroyed when this pulse "
                          "returns",
                          7,
                          "return or store a borrow of a "
                          "parameter, self or a global instead, or "
                          "bind a plain copy of `" +
                          local_place->display +
                          "` when the value itself is what should "
                          "escape");
                }
            }

            std::set<std::pair<int, uint32_t>> reported;
            auto report = [&](int li, const Span& span,
                              const std::string& what,
                              const std::string& help) {
                const Loan& loan = loans[li];
                if (!reported.insert({li, span.line}).second) return;
                error("XP3020", span, what,
                      (uint32_t)loan.name.size(), help,
                      loan.span,
                      "loan `" + loan.name + "` issued here");
            };
            // Loans used in a subtree, by resolved identity,
            // restricted to loans declared at `only_depth`. A
            // lambda capture of such a loan counts as a use at
            // the capture point; a loan declared inside a
            // nested lambda does not.
            std::function<void(const ASTNodePtr&, std::set<int>&,
                               int, int)>
                uses_of = [&](const ASTNodePtr& m, std::set<int>& out,
                              int depth, int only_depth) {
                if (!m) return;
                if (m->kind == NodeKind::PulseDecl ||
                    m->kind == NodeKind::AsyncPulseDecl ||
                    m->kind == NodeKind::MethodDecl)
                    return;
                if (m->kind == NodeKind::LambdaExpr) {
                    for (auto& c : m->children)
                        if (!c || c->kind != NodeKind::FieldDecl)
                            uses_of(c, out, depth + 1, only_depth);
                    return;
                }
                if (m->kind == NodeKind::Identifier) {
                    auto it = use_loan.find(m.get());
                    if (it != use_loan.end() &&
                        loans[it->second].lambda_depth == only_depth)
                        out.insert(it->second);
                    return;
                }
                if (m->kind == NodeKind::AssignExpr &&
                    m->children.size() >= 2) {
                    auto& t = m->children[0];
                    bool plain = t->kind == NodeKind::Identifier &&
                                 (m->value == "=" || m->value.empty());
                    if (!plain) uses_of(t, out, depth, only_depth);
                    uses_of(m->children[1], out, depth, only_depth);
                    return;
                }
                for (auto& c : m->children) uses_of(c, out, depth, only_depth);
            };
            // Check mutations in one expression/statement
            // against the loans live after it. `depth` is the
            // lambda nesting of the body being checked: only
            // loans declared at that depth are judged here.
            // A lambda body is its own loan-liveness region —
            // captures snapshot by value, so mutating a
            // captured origin inside the body touches the
            // snapshot, not an outer loan's origin, while a
            // loan declared inside the body can be invalidated
            // by a mutation point inside the same body.
            std::function<void(const ASTNodePtr&,
                               const std::set<int>&, int)>
                check_mutations =
                [&](const ASTNodePtr& m,
                    const std::set<int>& live_after, int depth) {
                if (!m) return;
                if (m->kind == NodeKind::PulseDecl ||
                    m->kind == NodeKind::AsyncPulseDecl ||
                    m->kind == NodeKind::MethodDecl)
                    return;
                if (m->kind == NodeKind::LambdaExpr) {
                    auto dit = lambda_depth_of.find(m.get());
                    int body_depth = dit == lambda_depth_of.end()
                                         ? depth + 1 : dit->second;
                    if (!m->children.empty()) {
                        auto& body = m->children.back();
                        if (body &&
                            body->kind == NodeKind::Block) {
                            std::set<int> live;
                            for (auto it = body->children.rbegin();
                                 it != body->children.rend();
                                 ++it) {
                                check_mutations(*it, live,
                                                body_depth);
                                // Declaration issues the loan;
                                // plain reassignment kills it.
                                auto dl = decl_loan.find(it->get());
                                if (dl != decl_loan.end())
                                    live.erase(dl->second);
                                if ((*it)->kind ==
                                        NodeKind::ExprStmt &&
                                    !(*it)->children.empty() &&
                                    (*it)->children[0]->kind ==
                                        NodeKind::AssignExpr &&
                                    (*it)->children[0]
                                            ->children.size() >= 2) {
                                    auto& t = (*it)->children[0]
                                                  ->children[0];
                                    if (t->kind ==
                                            NodeKind::Identifier &&
                                        ((*it)->children[0]->value ==
                                             "=" ||
                                         (*it)->children[0]->value
                                             .empty())) {
                                        auto rit =
                                            resolved.find(t.get());
                                        if (rit != resolved.end() &&
                                            rit->second.root_loan >= 0)
                                            live.erase(
                                                rit->second.root_loan);
                                    }
                                }
                                uses_of(*it, live, body_depth,
                                        body_depth);
                                if ((*it)->kind ==
                                        NodeKind::ExprStmt &&
                                    !(*it)->children.empty()) {
                                    auto al = assign_loan.find(
                                        (*it)->children[0].get());
                                    if (al != assign_loan.end())
                                        live.erase(al->second);
                                }
                            }
                        } else if (body) {
                            check_mutations(body, {}, body_depth);
                        }
                    }
                    return;
                }
                auto check_place = [&](const ASTNodePtr& node,
                                       const Span& span,
                                       const char* how) {
                    auto rit = resolved.find(node.get());
                    if (rit == resolved.end() || !rit->second.ok)
                        return;
                    const ResolvedPlace& rp = rit->second;
                    for (size_t li = 0; li < loans.size(); li++) {
                        const Loan& loan = loans[li];
                        if (loan.lambda_depth != depth) continue;
                        if (rp.root_loan == (int)li) {
                            if (loan.mut && !loan.places.empty()) {
                                const std::string& origin =
                                    origins[*loan.places.begin()].display;
                                report((int)li, span,
                                    "mutating through local `mut_ref` "
                                    "loan `" + loan.name +
                                    "` would be a lost write: a local "
                                    "borrow binding is a snapshot, "
                                    "not an alias of `" + origin + "`",
                                    "mutate `" + origin +
                                    "` directly, pass it as "
                                    "`mut_ref` to a pulse, or bind a "
                                    "plain copy (`shadow copy = " +
                                    origin + "`) when a local copy is "
                                    "what you want");
                            }
                            continue;
                        }
                        if (!live_after.count((int)li)) continue;
                        for (int pid : loan.places) {
                            const Origin& o = origins[pid];
                            if (o.binding == rp.binding &&
                                suffixes_overlap(o.suffix, rp.suffix))
                                report((int)li, span,
                                    std::string(how) + " `" +
                                    rp.display + "` while loan `" +
                                    loan.name + "` of `" + o.display +
                                    "` is still live: the loan "
                                    "would observe stale storage",
                                    "use `" + loan.name +
                                    "` before this mutation, "
                                    "re-borrow after it, or bind a "
                                    "plain copy before mutating");
                        }
                    }
                };
                if (m->kind == NodeKind::AssignExpr &&
                    m->children.size() >= 2) {
                    auto& t = m->children[0];
                    bool plain_ident =
                        t->kind == NodeKind::Identifier &&
                        (m->value == "=" || m->value.empty());
                    if (!plain_ident)
                        check_place(t, t->span, "mutating");
                    else {
                        auto rit = resolved.find(t.get());
                        if (rit == resolved.end() ||
                            rit->second.root_loan < 0)
                            check_place(t, t->span, "assigning");
                    }
                    // The fresh loan a reassignment issues
                    // is not live during its own right-hand
                    // side.
                    auto live_rhs = live_after;
                    auto al = assign_loan.find(m.get());
                    if (al != assign_loan.end())
                        live_rhs.erase(al->second);
                    check_mutations(m->children[1], live_rhs, depth);
                    return;
                }
                if (m->kind == NodeKind::CallExpr &&
                    !m->children.empty() && m->children[0]) {
                    auto& callee = m->children[0];
                    CallInfo info = call_info_of(m);
                    if (callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty()) {
                        bool mutating =
                            lys_mutating_methods().count(
                                callee->value) > 0;
                        if (!mutating) {
                            const PulseSummary* found = nullptr;
                            bool ambiguous = false;
                            for (auto& kv : method_sigs_) {
                                size_t cc = kv.first.rfind("::");
                                if (cc != std::string::npos &&
                                    kv.first.substr(cc + 2) ==
                                        callee->value) {
                                    if (found) ambiguous = true;
                                    found = &kv.second.summary;
                                }
                            }
                            if (found && !ambiguous && found->known &&
                                found->mutates_self)
                                mutating = true;
                            if (info.summary && info.summary->known &&
                                info.summary->mutates_self)
                                mutating = true;
                        }
                        if (mutating)
                            check_place(callee->children[0],
                                        callee->span, "mutating");
                    }
                    for (size_t i = 1; i < m->children.size(); i++) {
                        size_t pi = i - 1;
                        if (pi >= info.param_types.size()) continue;
                        std::string q =
                            qualifier_of(info.param_types[pi]);
                        if (q == "mut_ref")
                            check_place(m->children[i],
                                        m->children[i]->span,
                                        "mutating through a call");
                    }
                }
                // Per-point ordering inside one statement:
                // children evaluate left to right, so a
                // mutation is checked against the loans used
                // after its own program point — uses in later
                // siblings plus live_after — not merely the
                // loans live after the whole statement. A use
                // before the mutation in the same statement
                // does not make the loan live at the mutation.
                // Branch nodes are the exception: arms do not
                // evaluate in sequence, so an arm's mutation
                // is checked against live_after only, and the
                // condition against every arm's uses.
                if (m->kind == NodeKind::IfStmt ||
                    m->kind == NodeKind::ElifStmt ||
                    m->kind == NodeKind::ProbeStmt) {
                    std::set<int> live = live_after;
                    for (size_t i = 1; i < m->children.size();
                         i++) {
                        check_mutations(m->children[i],
                                        live_after, depth);
                        uses_of(m->children[i], live, depth, depth);
                    }
                    // A join loan is issued at the join, after
                    // the condition: not live in it.
                    auto jl = join_loans.find(m.get());
                    if (jl != join_loans.end())
                        for (int id : jl->second) live.erase(id);
                    if (!m->children.empty())
                        check_mutations(m->children[0], live, depth);
                    return;
                }
                if (m->kind == NodeKind::WhileStmt ||
                    m->kind == NodeKind::ForStmt) {
                    std::set<int> live = live_after;
                    // A loop-join loan is issued at the
                    // join, after the loop: not live in
                    // the iterable or the body (the body
                    // is judged against the pre-loop loan's
                    // union of origins).
                    auto jl = join_loans.find(m.get());
                    if (jl != join_loans.end())
                        for (int id : jl->second)
                            live.erase(id);
                    for (auto& c : m->children)
                        uses_of(c, live, depth, depth);
                    for (auto& c : m->children)
                        check_mutations(c, live, depth);
                    return;
                }
                auto live = live_after;
                // A block-join loan is issued at the
                // capsule/unsafe block exit: not live
                // inside the block (its body is judged
                // against the pre-block loan).
                if (m->kind == NodeKind::CapsuleBlock ||
                    m->kind == NodeKind::UnsafeBlock) {
                    auto jl = join_loans.find(m.get());
                    if (jl != join_loans.end())
                        for (int id : jl->second)
                            live.erase(id);
                }
                for (auto it = m->children.rbegin();
                     it != m->children.rend(); ++it) {
                    check_mutations(*it, live, depth);
                    uses_of(*it, live, depth, depth);
                }
            };
            // Backward liveness over the statement tree, by
            // loan identity.
            std::function<std::set<int>(const ASTNodePtr&,
                                        std::set<int>)>
                process = [&](const ASTNodePtr& m,
                              std::set<int> live_after)
                -> std::set<int> {
                if (!m) return live_after;
                switch (m->kind) {
                    case NodeKind::Block: {
                        auto live = live_after;
                        for (auto it = m->children.rbegin();
                             it != m->children.rend(); ++it)
                            live = process(*it, live);
                        return live;
                    }
                    case NodeKind::IfStmt:
                    case NodeKind::ElifStmt: {
                        std::set<int> live = live_after;
                        for (size_t i = 1; i < m->children.size(); i++) {
                            auto branch = process(m->children[i],
                                                  live_after);
                            live.insert(branch.begin(), branch.end());
                        }
                        // A join loan (every branch reassigns)
                        // is issued at the join: not live
                        // before the if or in its condition.
                        // The old loan stays live before the
                        // if exactly when a branch uses it
                        // before reassigning.
                        auto jl = join_loans.find(m.get());
                        if (jl != join_loans.end())
                            for (int id : jl->second)
                                live.erase(id);
                        if (!m->children.empty()) {
                            check_mutations(m->children[0], live, 0);
                            uses_of(m->children[0], live, 0, 0);
                        }
                        return live;
                    }
                    case NodeKind::ElseStmt:
                    case NodeKind::QuantumStmt:
                    case NodeKind::VortexStmt: {
                        auto live = live_after;
                        for (auto it = m->children.rbegin();
                             it != m->children.rend(); ++it)
                            live = process(*it, live);
                        return live;
                    }
                    case NodeKind::CapsuleBlock:
                    case NodeKind::UnsafeBlock: {
                        // A block-join loan is issued at
                        // the block exit: not live before
                        // or inside the block. The old
                        // loan stays live before the block
                        // exactly when the body uses it
                        // before reassigning.
                        auto live = live_after;
                        auto jl = join_loans.find(m.get());
                        if (jl != join_loans.end())
                            for (int id : jl->second)
                                live.erase(id);
                        for (auto it = m->children.rbegin();
                             it != m->children.rend(); ++it)
                            live = process(*it, live);
                        return live;
                    }
                    case NodeKind::WhileStmt:
                    case NodeKind::ForStmt: {
                        std::set<int> live = live_after;
                        // A loop-join loan (guaranteed loop,
                        // definite reassign) is issued at
                        // the join: not live before the loop
                        // or inside it. The pre-loop loan
                        // stays live exactly when the body
                        // uses it.
                        auto jl = join_loans.find(m.get());
                        if (jl != join_loans.end())
                            for (int id : jl->second)
                                live.erase(id);
                        if (!m->children.empty())
                            uses_of(m->children[0], live, 0, 0);
                        for (int iter = 0; iter < 8; iter++) {
                            std::set<int> body_live = live;
                            for (size_t i = m->children.size();
                                 i-- > 1;)
                                body_live = process(m->children[i],
                                                    body_live);
                            std::set<int> next = live;
                            next.insert(body_live.begin(),
                                        body_live.end());
                            if (next == live) break;
                            live = next;
                        }
                        if (!m->children.empty())
                            check_mutations(m->children[0], live, 0);
                        return live;
                    }
                    case NodeKind::ProbeStmt: {
                        std::set<int> live = live_after;
                        for (size_t i = 1; i < m->children.size(); i++) {
                            auto arm = process(m->children[i],
                                               live_after);
                            live.insert(arm.begin(), arm.end());
                        }
                        // A probe join loan (every arm
                        // reassigns, wildcard present) is
                        // issued at the join: not live
                        // before the probe or in its
                        // subject. The old loan stays live
                        // before the probe exactly when an
                        // arm uses it before reassigning.
                        auto jl = join_loans.find(m.get());
                        if (jl != join_loans.end())
                            for (int id : jl->second)
                                live.erase(id);
                        if (!m->children.empty()) {
                            check_mutations(m->children[0], live, 0);
                            uses_of(m->children[0], live, 0, 0);
                        }
                        return live;
                    }
                    case NodeKind::ProbeArm: {
                        auto live = live_after;
                        for (auto it = m->children.rbegin();
                             it != m->children.rend(); ++it)
                            live = process(*it, live);
                        return live;
                    }
                    case NodeKind::AtomDecl:
                    case NodeKind::ShadowDecl:
                    case NodeKind::ConstDecl:
                    case NodeKind::FluxDecl: {
                        auto live = live_after;
                        // The loan is issued here: uses before
                        // the declaration cannot refer to it,
                        // and its origin read is not a use of
                        // itself (a reborrow source is a use).
                        auto dit = decl_loan.find(m.get());
                        if (dit != decl_loan.end())
                            live.erase(dit->second);
                        if (!m->children.empty()) {
                            check_mutations(m->children[0], live, 0);
                            uses_of(m->children[0], live, 0, 0);
                        }
                        return live;
                    }
                    case NodeKind::ReturnStmt:
                    case NodeKind::YieldStmt: {
                        std::set<int> live;
                        check_mutations(m, live, 0);
                        uses_of(m, live, 0, 0);
                        return live;
                    }
                    case NodeKind::PulseDecl:
                    case NodeKind::AsyncPulseDecl:
                    case NodeKind::MethodDecl:
                        return live_after;
                    default: {
                        check_mutations(m, live_after, 0);
                        auto live = live_after;
                        // Plain reassignment kills the loan.
                        if (m->kind == NodeKind::ExprStmt &&
                            !m->children.empty() &&
                            m->children[0]->kind ==
                                NodeKind::AssignExpr &&
                            m->children[0]->children.size() >= 2) {
                            auto& t = m->children[0]->children[0];
                            if (t->kind == NodeKind::Identifier &&
                                (m->children[0]->value == "=" ||
                                 m->children[0]->value.empty())) {
                                auto rit = resolved.find(t.get());
                                if (rit != resolved.end() &&
                                    rit->second.root_loan >= 0)
                                    live.erase(rit->second.root_loan);
                            }
                        }
                        uses_of(m, live, 0, 0);
                        // The fresh loan issued by a
                        // straight-line reassignment is not
                        // live before that point.
                        if (m->kind == NodeKind::ExprStmt &&
                            !m->children.empty()) {
                            auto al = assign_loan.find(
                                m->children[0].get());
                            if (al != assign_loan.end())
                                live.erase(al->second);
                        }
                        return live;
                    }
                }
            };
            for (auto& c : n->children)
                if (c && c->kind == NodeKind::Block)
                    process(c, {});
            return; // nested pulses visited via outer walk below
        }
        for (auto& c : n->children) visit_decl(c);
    };
    for (auto& n : prog) visit_decl(n);
}

} // namespace xphage::sema
