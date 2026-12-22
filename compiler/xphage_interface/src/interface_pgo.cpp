// xphage_interface — PGO + automatic capsule placement + layout report (split from interface.cpp, structural refactor 2026-12-22)
#include "interface_detail.hpp"

namespace xphage::interface {
namespace detail {

struct PgoProfile {
    std::map<std::string, long long> hits;   // site key -> count
    std::map<std::string, long long> alloc;  // counter -> value
};

std::string pgo_sanitize(const std::string& s) {
    std::string out = s;
    for (auto& c : out)
        if (c == '|' || c == ' ' || c == '\t' || c == '\n') c = '_';
    return out.empty() ? std::string("-") : out;
}
std::vector<std::string> pgo_split_key(const std::string& k) {
    std::vector<std::string> parts;
    size_t pos = 0;
    while (true) {
        size_t bar = k.find('|', pos);
        if (bar == std::string::npos) { parts.push_back(k.substr(pos)); break; }
        parts.push_back(k.substr(pos, bar - pos));
        pos = bar + 1;
    }
    return parts;
}
bool pgo_load_profile(const std::string& path, PgoProfile& prof,
                             std::string& err) {
    std::ifstream f(path);
    if (!f.is_open()) {
        err = "--pgo-use: cannot open profile '" + path +
              "' (build a training binary with --pgo-generate=" +
              path + " and run it first)";
        return false;
    }
    std::string line;
    while (std::getline(f, line)) {
        if (line.empty() || line[0] == '#') continue;
        size_t sp = line.rfind(' ');
        if (sp == std::string::npos) continue;
        long long count = 0;
        try { count = std::stoll(line.substr(sp + 1)); }
        catch (...) { continue; }
        std::string head = line.substr(0, sp);
        if (head.rfind("hit ", 0) == 0)
            prof.hits[head.substr(4)] += count;
        else if (head.rfind("alloc|", 0) == 0)
            prof.alloc[head.substr(6)] = count;
    }
    if (prof.hits.empty()) {
        err = "--pgo-use: profile '" + path +
              "' has no site counts (was the training binary run "
              "to completion?)";
        return false;
    }
    return true;
}

struct PgoCtx {
    bool generate = false;
    const PgoProfile* prof = nullptr;
    std::string summary;
    long long matched_sites = 0;
    // (pulse|var) -> number of Vec spawn decls in the program;
    // presizing needs exactly one, else push attribution to a
    // spawn site would be a guess.
    std::map<std::string, int> spawn_decls;
    std::map<std::string, long long> pulse_hits;  // by name
    // Cheap counters: each instrumented site gets a small
    // integer id at compile time; the training binary registers
    // id -> key once from main and each hit is one atomic
    // increment of a counter slot (xprt_pgo_hit_id), never a
    // mutex + strcmp on the site string. The profile file keeps
    // the same "hit <key> <count>" lines (format v2 header).
    std::map<std::string, int> site_ids;
    std::vector<std::string> site_keys;  // id -> key
};

ASTNodePtr pgo_make_call(
        const std::string& name,
        std::vector<ASTNodePtr> args) {
    auto call = std::make_shared<ASTNode>(NodeKind::CallExpr);
    call->children.push_back(
        std::make_shared<ASTNode>(NodeKind::Identifier, name));
    for (auto& a : args) call->children.push_back(a);
    auto stmt = std::make_shared<ASTNode>(NodeKind::ExprStmt);
    stmt->children.push_back(call);
    return stmt;
}
ASTNodePtr pgo_make_hit(PgoCtx& ctx, const std::string& key) {
    auto it = ctx.site_ids.find(key);
    int id;
    if (it == ctx.site_ids.end()) {
        id = (int)ctx.site_keys.size();
        ctx.site_ids[key] = id;
        ctx.site_keys.push_back(key);
    } else id = it->second;
    return pgo_make_call("xprt_pgo_hit_id",
        {std::make_shared<ASTNode>(NodeKind::IntLit,
                                  std::to_string(id))});
}
ASTNodePtr pgo_make_extern(
        const std::string& name,
        std::vector<std::pair<std::string, std::string>> params) {
    auto node = std::make_shared<ASTNode>(NodeKind::ExternDecl, name);
    node->extra = "C";
    node->extra2 = "void";
    for (size_t i = 0; i < params.size(); i++) {
        auto param = std::make_shared<ASTNode>(NodeKind::FieldDecl,
                                               params[i].first);
        param->extra = params[i].second;
        param->attrs["index"] = std::to_string(i);
        node->attrs["param_" + std::to_string(i)] = params[i].first;
        node->attrs["param_type_" + std::to_string(i)] = params[i].second;
        node->children.push_back(param);
    }
    return node;
}
ASTNodePtr pgo_pulse_body(const ASTNodePtr& pulse) {
    for (auto it = pulse->children.rbegin();
         it != pulse->children.rend(); ++it)
        if (*it && (*it)->kind == NodeKind::Block) return *it;
    return nullptr;
}
bool pgo_is_vec_spawn_decl(const ASTNodePtr& n, std::string& var) {
    if (!n || (n->kind != NodeKind::AtomDecl &&
               n->kind != NodeKind::ShadowDecl) || n->value.empty())
        return false;
    for (auto& c : n->children)
        if (c && c->kind == NodeKind::SpawnExpr &&
            c->value.rfind("Vec<", 0) == 0) {
            var = n->value;
            return true;
        }
    return false;
}
bool pgo_is_push_stmt(const ASTNodePtr& n, std::string& var) {
    if (!n || n->kind != NodeKind::ExprStmt || n->children.empty())
        return false;
    auto call = n->children[0];
    if (!call || call->kind != NodeKind::CallExpr ||
        call->children.empty())
        return false;
    auto callee = call->children[0];
    if (!callee || callee->kind != NodeKind::MemberExpr ||
        callee->value != "push" || callee->children.empty() ||
        !callee->children[0] ||
        callee->children[0]->kind != NodeKind::Identifier)
        return false;
    var = callee->children[0]->value;
    return true;
}
bool pgo_is_literal_pattern(const std::string& p) {
    if (p == "_" || p == "true" || p == "false") return true;
    if (p.empty()) return false;
    if (p[0] == '"' || p[0] == '\'') return true;
    size_t i = (p[0] == '-') ? 1 : 0;
    if (i >= p.size()) return false;
    for (; i < p.size(); i++)
        if (!std::isdigit((unsigned char)p[i])) return false;
    return true;
}

std::string pgo_pulse_key(const ASTNodePtr& pulse) {
    return "pulse|" + pgo_sanitize(pulse->value) + "|" +
           pgo_sanitize(pulse->span.file) + "|" +
           std::to_string(pulse->span.line);
}
std::string pgo_arm_key(const ASTNodePtr& arm) {
    return "arm|" + pgo_sanitize(arm->span.file) + "|" +
           std::to_string(arm->span.line) + "|" +
           pgo_sanitize(arm->value);
}

void pgo_walk(ASTNodePtr n, const std::string& pulse,
                     PgoCtx& ctx);

void pgo_walk_block(ASTNodePtr block, const std::string& pulse,
                           PgoCtx& ctx) {
    std::vector<ASTNodePtr> out;
    for (auto& child : block->children) {
        std::string var;
        bool push_stmt = pgo_is_push_stmt(child, var);
        if (ctx.generate && push_stmt && !pulse.empty())
            out.push_back(pgo_make_hit(ctx, "vecpush|" +
                pgo_sanitize(pulse) + "|" + pgo_sanitize(var)));
        pgo_walk(child, pulse, ctx);
        out.push_back(child);
        if (pgo_is_vec_spawn_decl(child, var) && !pulse.empty()) {
            if (ctx.generate) {
                out.push_back(pgo_make_hit(ctx, "vecspawn|" +
                    pgo_sanitize(pulse) + "|" + pgo_sanitize(var) +
                    "|" + pgo_sanitize(child->span.file) + "|" +
                    std::to_string(child->span.line)));
            } else if (ctx.prof) {
                std::string pv = pulse + "|" + var;
                long long spawns = 0, pushes = 0;
                for (auto& kv : ctx.prof->hits) {
                    auto parts = pgo_split_key(kv.first);
                    if (parts.size() >= 3 && parts[0] == "vecspawn" &&
                        parts[1] == pgo_sanitize(pulse) &&
                        parts[2] == pgo_sanitize(var))
                        spawns += kv.second;
                    if (parts.size() == 3 && parts[0] == "vecpush" &&
                        parts[1] == pgo_sanitize(pulse) &&
                        parts[2] == pgo_sanitize(var))
                        pushes += kv.second;
                }
                if (spawns > 0 && ctx.spawn_decls[pv] == 1) {
                    long long avg = pushes / spawns;
                    if (avg > 8) {
                        long long want = avg > (1 << 24) ? (1 << 24) : avg;
                        auto member = std::make_shared<ASTNode>(
                            NodeKind::MemberExpr, "reserve");
                        member->children.push_back(
                            std::make_shared<ASTNode>(
                                NodeKind::Identifier, var));
                        auto call = std::make_shared<ASTNode>(
                            NodeKind::CallExpr);
                        call->children.push_back(member);
                        call->children.push_back(
                            std::make_shared<ASTNode>(
                                NodeKind::IntLit,
                                std::to_string(want)));
                        auto stmt = std::make_shared<ASTNode>(
                            NodeKind::ExprStmt);
                        stmt->children.push_back(call);
                        out.push_back(stmt);
                        ctx.matched_sites++;
                        int growths = 0;
                        for (long long c = 8; c < want; c *= 2)
                            growths++;
                        ctx.summary +=
                            "    vec presize: " + pulse + "." + var +
                            " avg length " + std::to_string(avg) +
                            " over " + std::to_string(spawns) +
                            " spawns -> reserve(" +
                            std::to_string(want) + "), one " +
                            std::to_string(want * 8) +
                            "-byte allocation (" +
                            std::to_string((want * 8 + 63) / 64) +
                            " cache lines) instead of ~" +
                            std::to_string(growths) +
                            " growth reallocations\n";
                    }
                }
            }
        }
    }
    block->children = std::move(out);
}

void pgo_walk(ASTNodePtr n, const std::string& pulse,
                     PgoCtx& ctx) {
    if (!n) return;
    if (n->kind == NodeKind::PulseDecl ||
        n->kind == NodeKind::AsyncPulseDecl) {
        auto body = pgo_pulse_body(n);
        if (body) {
            if (ctx.generate &&
                n->kind == NodeKind::PulseDecl)
                body->children.insert(body->children.begin(),
                                      pgo_make_hit(ctx, pgo_pulse_key(n)));
            pgo_walk_block(body, n->value, ctx);
        }
        return;
    }
    if (n->kind == NodeKind::Block) {
        pgo_walk_block(n, pulse, ctx);
        return;
    }
    if (n->kind == NodeKind::ProbeStmt && n->children.size() > 1) {
        // children[0] is the subject; the rest are arms.
        std::vector<ASTNodePtr> arms(n->children.begin() + 1,
                                     n->children.end());
        bool all_arms = true;
        for (auto& a : arms)
            if (!a || a->kind != NodeKind::ProbeArm) all_arms = false;
        if (all_arms) {
            if (ctx.generate) {
                for (auto& arm : arms) {
                    auto body = pgo_pulse_body(arm);
                    if (body)
                        body->children.insert(
                            body->children.begin(),
                            pgo_make_hit(ctx, pgo_arm_key(arm)));
                }
            } else if (ctx.prof) {
                // First-match semantics: arms after a wildcard
                // are unreachable. They must be dropped BEFORE
                // reordering, never sorted back into reach —
                // moving the wildcard last while keeping them
                // would change what the program computes (found
                // by live-verifying the v0.3.0 release archive:
                // a wildcard-first probe changed result under
                // --pgo-use).
                std::vector<ASTNodePtr> live;
                for (auto& arm : arms) {
                    live.push_back(arm);
                    if (arm->value == "_") break;
                }
                bool literal = true;
                std::unordered_set<std::string> seen;
                for (auto& arm : live) {
                    if (!pgo_is_literal_pattern(arm->value) ||
                        !seen.insert(arm->value).second)
                        literal = false;
                }
                if (literal && live.size() > 1) {
                    auto hits_of = [&](const ASTNodePtr& arm) {
                        auto it = ctx.prof->hits.find(pgo_arm_key(arm));
                        return it == ctx.prof->hits.end()
                                   ? 0 : it->second;
                    };
                    std::vector<ASTNodePtr> sorted = live;
                    std::stable_sort(sorted.begin(), sorted.end(),
                        [&](const ASTNodePtr& a, const ASTNodePtr& b) {
                            if (a->value == "_") return false;
                            if (b->value == "_") return true;
                            return hits_of(a) > hits_of(b);
                        });
                    if (sorted != arms) {
                        ctx.matched_sites++;
                        ctx.summary += "    probe order:";
                        for (auto& arm : sorted)
                            ctx.summary += " " + arm->value + "(" +
                                std::to_string(hits_of(arm)) + ")";
                        ctx.summary +=
                            "  (hot arm first, wildcard last)\n";
                        n->children.resize(1);
                        n->children.insert(n->children.end(),
                                           sorted.begin(),
                                           sorted.end());
                    }
                }
            }
            for (auto& arm : arms) pgo_walk(arm, pulse, ctx);
            pgo_walk(n->children[0], pulse, ctx);
            return;
        }
    }
    for (auto& c : n->children) pgo_walk(c, pulse, ctx);
}

void pgo_count_spawn_decls(ASTNodePtr n,
                                  const std::string& pulse,
                                  PgoCtx& ctx) {
    if (!n) return;
    std::string inner = pulse;
    if (n->kind == NodeKind::PulseDecl ||
        n->kind == NodeKind::AsyncPulseDecl)
        inner = n->value;
    std::string var;
    if (pgo_is_vec_spawn_decl(n, var) && !inner.empty())
        ctx.spawn_decls[inner + "|" + var]++;
    for (auto& c : n->children) pgo_count_spawn_decls(c, inner, ctx);
}

// ── Automatic capsule placement (region polymorphism) ────────
// Region inference in the Tofte–Talpin tradition: a loop body
// whose aggregate bindings are spawned inside the loop and
// never escape it is wrapped in an implicit capsule, so the
// per-iteration allocations bump-allocate and bulk-release
// instead of heap-allocating and freeing deterministically —
// the capsule_loop shape without writing `capsule`. Calls to
// pulses/methods whose inferred region summary is known,
// stores no parameter or self, touches no global storage, and
// crosses no unknown (closure/extern) boundary are
// region-polymorphic: they allocate into the iteration arena
// and cannot let an arena value outlive it, so helper-call
// loops qualify too. Any other shape that could let an arena
// value outlive the iteration — storing into an outside
// container, field or binding, returning it, an unknown or
// storing callee, a closure/task/extern, mutating an outside
// container (its growth would arena-allocate), or
// compound-appending an outside string — disqualifies the loop
// and it keeps today's heap behaviour. No new syntax, no
// lifetime annotations; --no-auto-capsule opts out, and
// --allocation-report lists placements and region signatures.
struct AutoCapsuleCtx {
    bool apply = true;
    std::vector<std::string> placements;
    std::string pulse;
    // Aggregate binding names anywhere in the current pulse
    // (spawn-initialised), so a copy of an outside aggregate
    // into an outside binding is recognised as an escape.
    std::set<std::string> pulse_agg_names;
    // Declared types of pulse parameters, for method lookup.
    std::map<std::string, std::string> pulse_types;
    const RegionSummaries* regions = nullptr;
    // Bare method/pulse name -> summary key, "" when ambiguous.
    std::map<std::string, std::string> unique_by_bare;
};
void ac_init_regions(AutoCapsuleCtx& ctx,
                            const RegionSummaries& regions) {
    ctx.regions = &regions;
    for (auto& kv : regions) {
        size_t cc = kv.first.rfind("::");
        if (cc == std::string::npos) continue;
        std::string bare = kv.first.substr(cc + 2);
        auto it = ctx.unique_by_bare.find(bare);
        if (it == ctx.unique_by_bare.end())
            ctx.unique_by_bare[bare] = kv.first;
        else if (it->second != kv.first)
            it->second = "";
    }
}
bool ac_is_scalar_type(std::string t) {
    for (const char* q : {"ref ", "mut_ref ", "own "})
        if (t.rfind(q, 0) == 0) t = t.substr(std::string(q).size());
    static const std::set<std::string> kScalars = {
        "bool", "char", "void", "int", "float", "i8", "i16", "i32",
        "i64", "u8", "u16", "u32", "u64", "f32", "f64", "byte",
        "double", "usize", "isize"};
    return kScalars.count(t) > 0;
}
bool ac_region_safe(
    const xphage::sema::AnalysisResult::RegionSummary* rs) {
    return rs && rs->known && !rs->calls_unknown &&
           rs->stores_params.empty() &&
           rs->stores_params_via_closure.empty() &&
           !rs->stores_self &&
           rs->thread_share < 2;
}

std::string ac_root_name(const ASTNodePtr& n) {
    if (!n) return "";
    if (n->kind == NodeKind::Identifier) return n->value;
    if ((n->kind == NodeKind::MemberExpr ||
         n->kind == NodeKind::IndexExpr) && !n->children.empty())
        return ac_root_name(n->children[0]);
    return "";
}
bool ac_contains_spawn(const ASTNodePtr& n) {
    if (!n) return false;
    if (n->kind == NodeKind::SpawnExpr) return true;
    for (auto& c : n->children) if (ac_contains_spawn(c)) return true;
    return false;
}
// Region summary for a call's callee, or nullptr when the
// callee is a closure value / unresolved / ambiguous method.
const xphage::sema::AnalysisResult::RegionSummary*
ac_lookup_call(const AutoCapsuleCtx& ctx, const ASTNodePtr& callee,
               const std::map<std::string, std::string>& types) {
    if (!ctx.regions || !callee) return nullptr;
    auto find = [&](const std::string& key)
        -> const xphage::sema::AnalysisResult::RegionSummary* {
        auto it = ctx.regions->find(key);
        return it == ctx.regions->end() ? nullptr : &it->second;
    };
    if (callee->kind == NodeKind::Identifier) return find(callee->value);
    if (callee->kind == NodeKind::PathExpr) {
        if (auto* rs = find(callee->value)) return rs;
        size_t cc = callee->value.rfind("::");
        std::string bare = cc == std::string::npos
            ? callee->value : callee->value.substr(cc + 2);
        auto it = ctx.unique_by_bare.find(bare);
        return it != ctx.unique_by_bare.end() && !it->second.empty()
            ? find(it->second) : nullptr;
    }
    if (callee->kind == NodeKind::MemberExpr && !callee->children.empty()) {
        std::string root = ac_root_name(callee->children[0]);
        auto tit = types.find(root);
        if (tit != types.end()) {
            std::string t = tit->second;
            for (const char* q : {"ref ", "mut_ref ", "own "})
                if (t.rfind(q, 0) == 0) t = t.substr(std::string(q).size());
            size_t lt = t.find('<');
            if (lt != std::string::npos) t = t.substr(0, lt);
            if (auto* rs = find(t + "::" + callee->value)) return rs;
            size_t cc = t.rfind("::");
            if (cc != std::string::npos)
                if (auto* rs = find(t.substr(cc + 2) + "::" +
                                    callee->value))
                    return rs;
        }
        auto it = ctx.unique_by_bare.find(callee->value);
        return it != ctx.unique_by_bare.end() && !it->second.empty()
            ? find(it->second) : nullptr;
    }
    return nullptr;
}
// Does `n` let a loop-local aggregate value flow out? Scalar
// observations through read-only builtin methods (len/size/...)
// do not; a bare element/field read might be an aggregate copy
// allocated in the arena, so it counts.
bool ac_escapes(const ASTNodePtr& n,
                       const std::set<std::string>& agg_inside,
                       const std::set<std::string>& agg_all,
                       const AutoCapsuleCtx& ctx,
                       const std::map<std::string, std::string>& types,
                       bool scalar_ctx = false) {
    if (!n) return false;
    static const std::set<std::string> kScalarMethods = {
        "len", "size", "is_empty", "has", "contains", "contains_key"};
    // In a scalar context (arithmetic/comparison operand) an
    // element read is a scalar observation, not an escape:
    // `total += v.get(j) % 13` cannot store the element.
    if (n->kind == NodeKind::BinaryOp) {
        for (auto& c : n->children)
            if (ac_escapes(c, agg_inside, agg_all, ctx, types, true)) return true;
        return false;
    }
    if (scalar_ctx && n->kind == NodeKind::IndexExpr)
        return n->children.size() >= 2 &&
               ac_escapes(n->children[1], agg_inside, agg_all, ctx, types);
    if (n->kind == NodeKind::CallExpr && !n->children.empty() &&
        n->children[0] && n->children[0]->kind == NodeKind::MemberExpr &&
        (kScalarMethods.count(n->children[0]->value) ||
         (scalar_ctx && (n->children[0]->value == "get" ||
                         n->children[0]->value == "at")))) {
        for (size_t i = 1; i < n->children.size(); i++)
            if (ac_escapes(n->children[i], agg_inside, agg_all, ctx, types))
                return true;
        return false;
    }
    if (n->kind == NodeKind::Identifier)
        return agg_inside.count(n->value) || agg_all.count(n->value);
    if (n->kind == NodeKind::SpawnExpr ||
        n->kind == NodeKind::TupleExpr)
        return true;  // fresh aggregate allocated in the arena
    if (n->kind == NodeKind::IndexExpr ||
        n->kind == NodeKind::MemberExpr) {
        std::string root = ac_root_name(n);
        if (agg_inside.count(root) || agg_all.count(root)) return true;
    }
    if (n->kind == NodeKind::CallExpr) {
        // Region-safe callee with a scalar result: arguments
        // cannot escape through a non-storing summary, and the
        // scalar itself is not an arena value.
        auto* rs = n->children.empty() ? nullptr
            : ac_lookup_call(ctx, n->children[0], types);
        if (ac_region_safe(rs) && ac_is_scalar_type(rs->return_type))
            return false;
        return true;  // aggregate/unknown result may be arena-owned
    }
    for (auto& c : n->children)
        if (ac_escapes(c, agg_inside, agg_all, ctx, types)) return true;
    return false;
}

bool ac_loop_qualifies(const ASTNodePtr& loop,
                              const AutoCapsuleCtx& ctx,
                              std::vector<std::string>& bindings) {
    if (loop->children.size() < 2 || !loop->children[1] ||
        loop->children[1]->kind != NodeKind::Block)
        return false;
    const ASTNodePtr& body = loop->children[1];
    // Already explicitly capsule-wrapped: nothing to add.
    if (body->children.size() == 1 && body->children[0] &&
        body->children[0]->kind == NodeKind::CapsuleBlock)
        return false;
    std::set<std::string> declared, agg_inside;
    std::map<std::string, std::string> types = ctx.pulse_types;
    bool profitable = false;
    if (loop->kind == NodeKind::ForStmt && !loop->value.empty())
        declared.insert(loop->value);
    std::function<void(const ASTNodePtr&, int)> collect =
        [&](const ASTNodePtr& n, int nested_loops) {
            if (!n) return;
            if (n->kind == NodeKind::PulseDecl ||
                n->kind == NodeKind::AsyncPulseDecl ||
                n->kind == NodeKind::LambdaExpr)
                return;
            if ((n->kind == NodeKind::AtomDecl ||
                 n->kind == NodeKind::ShadowDecl) && !n->value.empty()) {
                declared.insert(n->value);
                if (!n->extra.empty()) types[n->value] = n->extra;
                bool spawn = !n->children.empty() &&
                             ac_contains_spawn(n->children[0]);
                if (spawn && types[n->value].empty()) {
                    std::function<void(const ASTNodePtr&)> find_ty =
                        [&](const ASTNodePtr& m) {
                            if (!m || !types[n->value].empty()) return;
                            if (m->kind == NodeKind::SpawnExpr)
                                types[n->value] = m->value;
                            for (auto& c : m->children) find_ty(c);
                        };
                    find_ty(n->children[0]);
                }
                // A binding built by a region-safe allocating
                // pulse (`atom row = build()`) is arena-owned
                // exactly like a spawn inside the loop.
                bool call_agg = false;
                if (!n->children.empty() && n->children[0] &&
                    n->children[0]->kind == NodeKind::CallExpr &&
                    !n->children[0]->children.empty()) {
                    auto* rs = ac_lookup_call(
                        ctx, n->children[0]->children[0], types);
                    if (ac_region_safe(rs) &&
                        !ac_is_scalar_type(rs->return_type)) {
                        call_agg = true;
                        if (types[n->value].empty())
                            types[n->value] = rs->return_type;
                    }
                }
                bool agg_type = n->extra.rfind("Vec<", 0) == 0 ||
                                n->extra.rfind("Map<", 0) == 0 ||
                                n->extra.rfind("Set<", 0) == 0;
                // Any aggregate-typed binding, or one copied
                // from an aggregate, is arena-owned for escape
                // purposes even when it is not itself the
                // profitability evidence.
                bool agg_decl = spawn || agg_type || call_agg ||
                    (!n->extra.empty() &&
                     !ac_is_scalar_type(n->extra)) ||
                    (!n->children.empty() && n->children[0] &&
                     (agg_inside.count(ac_root_name(n->children[0])) ||
                      ctx.pulse_agg_names.count(
                          ac_root_name(n->children[0]))));
                if (agg_decl) agg_inside.insert(n->value);
                if (spawn || agg_type || call_agg) {
                    agg_inside.insert(n->value);
                    bindings.push_back(n->value);
                    // Profitability bound: an arena wins on
                    // allocation churn (many small aggregates /
                    // strings per iteration), not on one large
                    // scalar Vec whose growth reallocations
                    // would copy through the arena (measured:
                    // vec_push 246ms heap vs 336ms auto-capsule;
                    // capsule_loop shape 31ms heap vs 18ms
                    // arena). Require churn evidence: a
                    // str/aggregate-element container, a
                    // Map/Set/forge, several aggregate
                    // bindings, or a spawn inside a nested loop.
                    std::string ty = types[n->value];
                    if (ty.empty() && spawn) {
                        std::function<void(const ASTNodePtr&)> find_ty =
                            [&](const ASTNodePtr& m) {
                                if (!m || !ty.empty()) return;
                                if (m->kind == NodeKind::SpawnExpr)
                                    ty = m->value;
                                for (auto& c : m->children) find_ty(c);
                            };
                        find_ty(n->children[0]);
                    }
                    bool scalar_vec =
                        ty.rfind("Vec<", 0) == 0 &&
                        ty.find("str") == std::string::npos &&
                        ty.find('<', 4) == std::string::npos;
                    if (!scalar_vec || nested_loops > 0)
                        profitable = true;
                }
            }
            if (n->kind == NodeKind::ForStmt && !n->value.empty()) {
                declared.insert(n->value);
                if (!n->children.empty() && n->children[0] &&
                    (agg_inside.count(ac_root_name(n->children[0])) ||
                     ctx.pulse_agg_names.count(
                         ac_root_name(n->children[0]))))
                    agg_inside.insert(n->value);
            }
            if (n->kind == NodeKind::ProbeStmt &&
                !n->children.empty() && n->children[0]) {
                // Payload bindings of a loop-local aggregate
                // subject are arena values: `cur = x` where x
                // came out of a loop-local Option must count
                // as an escape, not slip past by name.
                std::string root = ac_root_name(n->children[0]);
                bool subject_agg = agg_inside.count(root) ||
                    ctx.pulse_agg_names.count(root) ||
                    n->children[0]->kind == NodeKind::CallExpr;
                if (subject_agg)
                    for (size_t i = 1; i < n->children.size(); i++) {
                        auto& arm = n->children[i];
                        if (!arm) continue;
                        auto bit = arm->attrs.find("bindings");
                        if (bit == arm->attrs.end()) continue;
                        size_t start = 0;
                        while (start <= bit->second.size()) {
                            size_t comma = bit->second.find(',', start);
                            std::string name = bit->second.substr(
                                start, comma == std::string::npos
                                           ? std::string::npos
                                           : comma - start);
                            if (!name.empty()) {
                                declared.insert(name);
                                agg_inside.insert(name);
                            }
                            if (comma == std::string::npos) break;
                            start = comma + 1;
                        }
                    }
            }
            int inner = nested_loops +
                ((n->kind == NodeKind::WhileStmt ||
                  n->kind == NodeKind::ForStmt) ? 1 : 0);
            for (auto& c : n->children) collect(c, inner);
        };
    collect(body, 0);
    if (agg_inside.empty()) return false;
    if (!profitable && agg_inside.size() < 2) return false;

    static const std::set<std::string> kBuiltinMethods = {
        "push", "pop", "set", "clear", "remove", "remove_at",
        "reserve", "add", "insert", "sort", "reverse", "len",
        "size", "is_empty", "has", "contains", "contains_key",
        "get", "at", "get_or", "keys", "values", "to_vec",
        "upper", "lower", "trim", "split", "starts_with",
        "ends_with", "replace", "clone", "first", "last"};
    static const std::set<std::string> kReadOnlyMethods = {
        "len", "size", "is_empty", "has", "contains",
        "contains_key", "get", "at", "get_or", "keys", "values",
        "to_vec", "upper", "lower", "trim", "split",
        "starts_with", "ends_with", "replace", "clone",
        "first", "last"};
    bool ok = true;
    std::function<void(const ASTNodePtr&)> scan =
        [&](const ASTNodePtr& n) {
            if (!n || !ok) return;
            switch (n->kind) {
                case NodeKind::CapsuleBlock:
                case NodeKind::LambdaExpr:
                case NodeKind::PulseDecl:
                case NodeKind::AsyncPulseDecl:
                case NodeKind::QuantumStmt:
                case NodeKind::VortexStmt:
                case NodeKind::BypassStmt:
                case NodeKind::ProcExpr:
                case NodeKind::YieldStmt:
                case NodeKind::AwaitExpr:
                case NodeKind::PropagateExpr:
                case NodeKind::UnsafeBlock:
                case NodeKind::EmitStmt:
                case NodeKind::AbsorbStmt:
                    ok = false; return;
                case NodeKind::ReturnStmt:
                    if (!n->children.empty() && n->children[0] &&
                        ac_escapes(n->children[0], agg_inside,
                                   ctx.pulse_agg_names, ctx, types))
                        ok = false;
                    break;
                case NodeKind::AssignExpr: {
                    if (n->children.size() < 2) { ok = false; return; }
                    auto& target = n->children[0];
                    auto& rhs = n->children[1];
                    bool compound = !n->value.empty() && n->value != "=";
                    std::string root = ac_root_name(target);
                    bool target_inside = declared.count(root) > 0;
                    if (target->kind == NodeKind::Identifier) {
                        if (!target_inside &&
                            ac_escapes(rhs, agg_inside,
                                       ctx.pulse_agg_names, ctx, types))
                            ok = false;
                        // Assigning any aggregate value into an
                        // outside aggregate binding stores an
                        // arena copy/buffer beyond the iteration
                        // (the json_at_path shape: `cur = x`
                        // inside the loop, returned after it).
                        if (!target_inside && !compound) {
                            auto tit = types.find(root);
                            if (tit != types.end() &&
                                !tit->second.empty() &&
                                !ac_is_scalar_type(tit->second))
                                ok = false;
                        }
                        // `outside_str += ...` grows an outside
                        // buffer inside the arena.
                        if (!target_inside && compound &&
                            (ac_contains_spawn(rhs) ||
                             rhs->kind == NodeKind::StringLit ||
                             rhs->kind == NodeKind::FStringLit))
                            ok = false;
                    } else {
                        // Store into a field/element: only into a
                        // loop-local container.
                        if (!target_inside) ok = false;
                    }
                    break;
                }
                case NodeKind::CallExpr: {
                    if (n->children.empty() || !n->children[0]) {
                        ok = false; return;
                    }
                    auto& callee = n->children[0];
                    // Builtin collection/str method on a
                    // loop-local (or read-only outside) receiver.
                    if (callee->kind == NodeKind::MemberExpr &&
                        kBuiltinMethods.count(callee->value) &&
                        !ac_lookup_call(ctx, callee, types)) {
                        std::string root = callee->children.empty()
                            ? "" : ac_root_name(callee->children[0]);
                        if (!declared.count(root) &&
                            !kReadOnlyMethods.count(callee->value))
                            ok = false;  // mutating outside container
                        break;
                    }
                    // Region-polymorphic call: a pulse/method
                    // whose inferred summary stores nothing,
                    // touches no globals, and crosses no unknown
                    // boundary allocates into the iteration
                    // arena safely. Mutating an outside
                    // aggregate through it would arena-allocate
                    // that aggregate's growth, so a mutated
                    // mut_ref/own argument (and a mutated
                    // receiver) must be loop-local.
                    auto* rs = ac_lookup_call(ctx, callee, types);
                    if (!ac_region_safe(rs)) { ok = false; return; }
                    if (callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty() && rs->mutates_self) {
                        std::string root =
                            ac_root_name(callee->children[0]);
                        if (!declared.count(root)) ok = false;
                    }
                    // Region-relative stores: the target
                    // container must be loop-local, or an arena
                    // argument would be stored outside.
                    for (auto& kv : rs->stores_params_into)
                        for (int tj : kv.second) {
                            std::string root;
                            if (tj == -1 &&
                                callee->kind == NodeKind::MemberExpr &&
                                !callee->children.empty())
                                root = ac_root_name(callee->children[0]);
                            else if (tj >= 0 &&
                                     (size_t)tj + 1 < n->children.size())
                                root = ac_root_name(n->children[tj + 1]);
                            if (!declared.count(root)) ok = false;
                        }
                    for (size_t i = 1; i < n->children.size(); i++) {
                        size_t pi = i - 1;
                        if (pi >= rs->param_types.size()) continue;
                        const std::string& pt = rs->param_types[pi];
                        bool own = pt.rfind("own ", 0) == 0;
                        bool mut = pt.rfind("mut_ref ", 0) == 0 &&
                                   rs->mutates_params.count((int)pi);
                        if ((own || mut) && !ac_is_scalar_type(pt)) {
                            std::string root =
                                ac_root_name(n->children[i]);
                            if (!declared.count(root)) ok = false;
                        }
                    }
                    break;
                }
                default: break;
            }
            for (auto& c : n->children) scan(c);
        };
    scan(body);
    return ok;
}

void ac_walk(ASTNodePtr n, AutoCapsuleCtx& ctx) {
    if (!n) return;
    if (n->kind == NodeKind::PulseDecl ||
        n->kind == NodeKind::AsyncPulseDecl) {
        AutoCapsuleCtx inner = ctx;
        inner.pulse = n->value;
        inner.placements.clear(); // appended back below, not inherited
        inner.pulse_agg_names.clear();
        inner.pulse_types.clear();
        for (auto& c : n->children)
            if (c && c->kind == NodeKind::FieldDecl &&
                !c->value.empty() && !c->extra.empty())
                inner.pulse_types[c->value] = c->extra;
        std::function<void(const ASTNodePtr&)> collect =
            [&](const ASTNodePtr& m) {
                if (!m) return;
                if ((m->kind == NodeKind::AtomDecl ||
                     m->kind == NodeKind::ShadowDecl) &&
                    !m->value.empty()) {
                    if (!m->extra.empty())
                        inner.pulse_types[m->value] = m->extra;
                    if (!m->children.empty() &&
                        ac_contains_spawn(m->children[0])) {
                        inner.pulse_agg_names.insert(m->value);
                        if (inner.pulse_types[m->value].empty() &&
                            m->children[0]->kind == NodeKind::SpawnExpr)
                            inner.pulse_types[m->value] =
                                m->children[0]->value;
                    }
                    if (!m->extra.empty() &&
                        !ac_is_scalar_type(m->extra))
                        inner.pulse_agg_names.insert(m->value);
                }
                for (auto& c : m->children) collect(c);
            };
        collect(n);
        for (auto& c : n->children) ac_walk(c, inner);
        ctx.placements.insert(ctx.placements.end(),
                              inner.placements.begin(),
                              inner.placements.end());
        return;
    }
    if (n->kind == NodeKind::WhileStmt ||
        n->kind == NodeKind::ForStmt) {
        std::vector<std::string> bindings;
        if (ac_loop_qualifies(n, ctx, bindings)) {
            std::string names;
            for (size_t i = 0; i < bindings.size(); i++)
                names += (i ? ", " : "") + bindings[i];
            ctx.placements.push_back(
                "  auto-capsule: " +
                (ctx.pulse.empty() ? std::string("<top-level>")
                                   : ctx.pulse) +
                " loop at line " + std::to_string(n->span.line) +
                " (" + names + ") -> arena, bulk release per "
                "iteration\n");
            if (ctx.apply) {
                auto inner = std::make_shared<ASTNode>(
                    NodeKind::Block);
                inner->span = n->children[1]->span;
                inner->children = n->children[1]->children;
                auto capsule = std::make_shared<ASTNode>(
                    NodeKind::CapsuleBlock, "auto", n->span.line);
                capsule->span = n->span;
                capsule->children.push_back(inner);
                n->children[1]->children = {capsule};
            }
            return;  // outer wrap covers inner loops
        }
    }
    for (auto& c : n->children) ac_walk(c, ctx);
}

std::string auto_capsule_report(
        Program& prog, const RegionSummaries& regions) {
    AutoCapsuleCtx ctx;
    ac_init_regions(ctx, regions);
    ctx.apply = false;
    for (auto& n : prog) ac_walk(n, ctx);
    if (ctx.placements.empty()) return "";
    std::string out = "  automatic capsule placement "
                      "(region inference):\n";
    for (auto& p : ctx.placements) out += p;
    return out;
}
void apply_auto_capsule(Program& prog,
                               const CompileConfig& cfg,
                               const RegionSummaries& regions) {
    if (!cfg.auto_capsule) return;
    AutoCapsuleCtx ctx;
    ac_init_regions(ctx, regions);
    ctx.apply = true;
    for (auto& n : prog) ac_walk(n, ctx);
    if (cfg.verbose)
        for (auto& p : ctx.placements) std::cout << "[capsule]" << p;
}

// Apply --pgo-generate / --pgo-use to the merged program.
// Returns false (with res.errors filled) on a bad profile or a
// missing entry point; a no-op returning true when neither flag
// is set.
bool apply_pgo(Program& prog, const CompileConfig& cfg,
                      CompileResult& res) {
    g_pgo_summary.clear();
    if (cfg.pgo_generate.empty() && cfg.pgo_use.empty()) return true;
    if (!cfg.pgo_generate.empty() && !cfg.pgo_use.empty()) {
        res.errors.push_back(
            "--pgo-generate and --pgo-use are separate builds: "
            "train first, then rebuild with the profile");
        return false;
    }
    PgoCtx ctx;
    ctx.generate = !cfg.pgo_generate.empty();
    PgoProfile prof;
    if (!ctx.generate) {
        std::string err;
        if (!pgo_load_profile(cfg.pgo_use, prof, err)) {
            res.errors.push_back(err);
            return false;
        }
        ctx.prof = &prof;
        for (auto& kv : prof.hits) {
            auto parts = pgo_split_key(kv.first);
            if (parts.size() >= 2 && parts[0] == "pulse")
                ctx.pulse_hits[parts[1]] += kv.second;
        }
    }
    for (auto& n : prog) pgo_count_spawn_decls(n, "", ctx);
    for (auto& n : prog) pgo_walk(n, "", ctx);

    if (ctx.generate) {
        ASTNodePtr main_body;
        std::set<std::string> have_extern;
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::ExternDecl)
                have_extern.insert(n->value);
            if (n->kind == NodeKind::PulseDecl && n->value == "main")
                main_body = pgo_pulse_body(n);
        }
        if (!main_body) {
            res.errors.push_back(
                "--pgo-generate needs a pulse main() entry point "
                "to arm the profile counters");
            return false;
        }
        // Arm, then register every site id -> key once; hits
        // after that are bare counter increments.
        std::vector<ASTNodePtr> prologue;
        prologue.push_back(pgo_make_call("xprt_pgo_init",
            {std::make_shared<ASTNode>(NodeKind::StringLit,
                                      cfg.pgo_generate)}));
        for (size_t id = 0; id < ctx.site_keys.size(); id++)
            prologue.push_back(pgo_make_call("xprt_pgo_register",
                {std::make_shared<ASTNode>(NodeKind::IntLit,
                                          std::to_string(id)),
                 std::make_shared<ASTNode>(NodeKind::StringLit,
                                          ctx.site_keys[id])}));
        main_body->children.insert(main_body->children.begin(),
                                   prologue.begin(), prologue.end());
        if (!have_extern.count("xprt_pgo_init"))
            prog.insert(prog.begin(), pgo_make_extern(
                "xprt_pgo_init", {{"s", "str"}}));
        if (!have_extern.count("xprt_pgo_register"))
            prog.insert(prog.begin(), pgo_make_extern(
                "xprt_pgo_register", {{"id", "int"}, {"s", "str"}}));
        if (!have_extern.count("xprt_pgo_hit_id"))
            prog.insert(prog.begin(), pgo_make_extern(
                "xprt_pgo_hit_id", {{"id", "int"}}));
        if (cfg.verbose)
            std::cout << "[pgo] training build: profile -> "
                      << cfg.pgo_generate << "\n";
        return true;
    }

    // Hot-pulse layout: order top-level pulses by measured
    // entry count, hot first, in the slots pulses already
    // occupy (globals and other declarations keep their place;
    // main stays where it is). Declaration order carries no
    // semantics in XPhage, so this is pure code layout.
    {
        std::vector<size_t> slots;
        std::vector<ASTNodePtr> pulses;
        for (size_t i = 0; i < prog.size(); i++) {
            auto& n = prog[i];
            if (n && n->kind == NodeKind::PulseDecl &&
                n->value != "main") {
                slots.push_back(i);
                pulses.push_back(n);
            }
        }
        auto hits_of = [&](const ASTNodePtr& p) {
            auto it = ctx.pulse_hits.find(pgo_sanitize(p->value));
            return it == ctx.pulse_hits.end() ? 0 : it->second;
        };
        std::vector<ASTNodePtr> sorted = pulses;
        std::stable_sort(sorted.begin(), sorted.end(),
            [&](const ASTNodePtr& a, const ASTNodePtr& b) {
                return hits_of(a) > hits_of(b);
            });
        if (sorted != pulses) {
            ctx.matched_sites++;
            for (size_t i = 0; i < slots.size(); i++)
                prog[slots[i]] = sorted[i];
        }
        std::vector<std::pair<long long, std::string>> hot;
        for (auto& kv : ctx.pulse_hits) hot.push_back({kv.second, kv.first});
        std::sort(hot.begin(), hot.end(),
                  [](auto& a, auto& b) { return a.first > b.first; });
        std::string head = "  profile-guided layout/allocation "
                           "(Lysogen Phase 7 PGO, profile: " +
                           cfg.pgo_use + ")\n";
        if (!hot.empty()) {
            head += "    hot pulses:";
            for (size_t i = 0; i < hot.size() && i < 8; i++)
                head += " " + hot[i].second + "(" +
                        std::to_string(hot[i].first) + ")";
            head += "\n";
        }
        for (auto& kv : prof.alloc)
            head += "    alloc " + kv.first + " = " +
                    std::to_string(kv.second) + "\n";
        if (prof.alloc.count("capsule_peak_bytes"))
            head += "    capsule peak working set: " +
                std::to_string(
                    (prof.alloc["capsule_peak_bytes"] + 63) / 64) +
                " cache lines\n";
        g_pgo_summary = head + ctx.summary;
        if (ctx.summary.empty())
            g_pgo_summary +=
                "    no presize/arm-order decision met its "
                "threshold in this profile\n";
    }
    if (ctx.matched_sites == 0 && ctx.pulse_hits.empty())
        res.warnings.push_back(
            "--pgo-use: profile matched no site in this program "
            "(stale profile?); building un-guided");
    if (cfg.verbose) std::cout << g_pgo_summary;
    return true;
}

// ── Layout report (Lysogen Phase 5) ───────────────────────────
// Compiler-controlled data layout, made visible: native word
// layout per forge/enum, field-access counts from the program
// (hot/cold evidence), AoS -> SoA candidates where a Vec<Forge>
// is swept, the stable FFI layout contract for forges crossing
// an extern boundary, small string/vector inline storage, SIMD
// alignment of the element stream, and how many bounds checks
// the proof pass eliminated. The compiler never reorders
// fields today: declaration order IS the layout on every
// backend, which is what makes the FFI/serialization contract
// stable; the report shows where a split would pay.
std::string build_layout_report(
        const Program& prog,
        const xphage::ir::IRModule& ir) {
    using namespace xphage::ir;
    // Field-access counts + Vec<Forge> use + extern crossings,
    // from one AST walk.
    std::unordered_map<std::string, int> member_uses;
    std::unordered_set<std::string> vec_elems;
    std::unordered_set<std::string> extern_types;
    std::function<void(const ASTNodePtr&, bool)> walk =
        [&](const ASTNodePtr& n, bool in_extern) {
            if (!n) return;
            bool ext = in_extern || n->kind == NodeKind::ExternDecl;
            if (n->kind == NodeKind::MemberExpr && !n->value.empty())
                member_uses[n->value]++;
            for (const std::string* s : {&n->value, &n->extra, &n->extra2}) {
                size_t pos = 0;
                while ((pos = s->find("Vec<", pos)) != std::string::npos) {
                    size_t end = s->find_first_of(",>", pos + 4);
                    if (end != std::string::npos)
                        vec_elems.insert(s->substr(pos + 4, end - pos - 4));
                    pos += 4;
                }
                if (ext && !s->empty()) extern_types.insert(*s);
            }
            for (auto& c : n->children) walk(c, ext);
        };
    for (auto& n : prog) walk(n, false);

    auto type_name_of = [](const IRParam& p) {
        if (!p.type_name.empty()) return p.type_name;
        switch (p.type) {
            case IRType::I64: return std::string("int");
            case IRType::F64: return std::string("float");
            case IRType::Bool: return std::string("bool");
            case IRType::String: return std::string("str");
            case IRType::Ptr: return std::string("*mut int");
            default: return std::string("auto");
        }
    };
    auto is_scalar = [](const std::string& t) {
        static const std::unordered_set<std::string> kScalars = {
            "int", "float", "bool", "char",
            "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64",
            "isize", "usize", "f32", "f64"};
        return kScalars.count(t) > 0 || t.rfind("*", 0) == 0;
    };
    // C layout size/align for an FFI-representable field type;
    // -1 when the type cannot cross an extern boundary.
    std::function<int(const std::string&, int&)> c_size =
        [&](const std::string& t, int& align) -> int {
            align = 8;
            if (t == "i8" || t == "u8" || t == "bool" || t == "char") {
                align = 1; return 1;
            }
            if (t == "i16" || t == "u16") { align = 2; return 2; }
            if (t == "i32" || t == "u32" || t == "f32") {
                align = 4; return 4;
            }
            if (t == "int" || t == "float" || t == "i64" || t == "u64" ||
                t == "isize" || t == "usize" || t == "f64" ||
                t.rfind("*", 0) == 0)
                return 8;
            for (auto& d : ir.types) {
                if (d.name != t || d.is_abstract) continue;
                int off = 0, max_align = 1;
                for (auto& f : d.fields) {
                    int fa = 8;
                    int fs = c_size(type_name_of(f), fa);
                    if (fs < 0) return -1;
                    off = (off + fa - 1) / fa * fa + fs;
                    if (fa > max_align) max_align = fa;
                }
                align = max_align;
                return (off + max_align - 1) / max_align * max_align;
            }
            return -1;
        };

    std::string out = "XPhage layout report (Lysogen Phase 5)\n";
    out += "  native layout: one 8-byte word per field/payload, "
           "declaration order on every backend (never reordered)\n";
    bool any = false;
    for (auto& d : ir.types) {
        if (d.is_abstract) continue;
        any = true;
        int words = d.fields.empty() ? 1 : (int)d.fields.size();
        int bytes = words * 8;
        int lines = (bytes + 63) / 64;
        bool flat = true;
        for (auto& f : d.fields)
            if (!is_scalar(type_name_of(f))) flat = false;
        out += "  forge " + d.name + ": " + std::to_string(bytes) +
               " bytes (" + std::to_string(words) + " words, " +
               std::to_string(lines) + " cache line" +
               (lines == 1 ? "" : "s") + ")" +
               (flat ? ", flat scalar block (memcpy clone/free)" : "") +
               "\n";
        std::vector<std::pair<int, std::string>> hot, cold;
        for (size_t i = 0; i < d.fields.size(); i++) {
            auto& f = d.fields[i];
            int uses = 0;
            auto it = member_uses.find(f.name);
            if (it != member_uses.end()) uses = it->second;
            out += "    +" + std::to_string(i * 8) + " " + f.name +
                   ": " + type_name_of(f) + "  accesses=" +
                   std::to_string(uses) + "\n";
            (uses > 0 ? hot : cold).push_back({uses, f.name});
        }
        if (bytes > 64 && !cold.empty() && !hot.empty()) {
            out += "    hot/cold split candidate: hot {";
            for (size_t i = 0; i < hot.size(); i++)
                out += (i ? ", " : "") + hot[i].second;
            out += "} cold {";
            for (size_t i = 0; i < cold.size(); i++)
                out += (i ? ", " : "") + cold[i].second;
            out += "} — cold fields drag cache lines on every sweep\n";
        }
        if (vec_elems.count(d.name) && d.fields.size() >= 3) {
            out += "    SoA candidate: Vec<" + d.name +
                   "> is array-of-structs; column layout {";
            for (size_t i = 0; i < d.fields.size(); i++)
                out += (i ? ", " : "") + std::string("Vec<") +
                       type_name_of(d.fields[i]) + "> " +
                       d.fields[i].name;
            out += "} streams one field per cache line "
                   "(unit-stride, SIMD-friendly)\n";
        }
        // Stable FFI contract when this forge crosses extern.
        bool crosses = false;
        for (auto& s : extern_types)
            if (s.find(d.name) != std::string::npos) crosses = true;
        if (crosses) {
            int align = 8;
            int sz = c_size(d.name, align);
            if (sz >= 0) {
                out += "    FFI layout contract (stable): C struct, " +
                       std::to_string(sz) + " bytes, align " +
                       std::to_string(align) + ", fields:";
                int off = 0;
                for (auto& f : d.fields) {
                    int fa = 8;
                    int fs = c_size(type_name_of(f), fa);
                    off = (off + fa - 1) / fa * fa;
                    out += " " + f.name + "@" + std::to_string(off);
                    off += fs;
                }
                out += "\n";
            }
        }
    }
    for (auto& e : ir.enums) {
        any = true;
        size_t mx = 0;
        bool flat = true;
        for (auto& v : e.variants) {
            mx = std::max(mx, v.payload.size());
            for (auto& pl : v.payload)
                if (!is_scalar(type_name_of(pl))) flat = false;
        }
        int words = 1 + (int)mx;
        out += "  enum " + e.name + ": " +
               std::to_string(words * 8) + " bytes (tag + " +
               std::to_string(mx) + " payload words)" +
               (flat ? ", flat scalar block (memcpy clone/free)" : "") +
               "\n";
    }
    if (!any) out += "  no forge/enum declarations\n";
    out += "  runtime layout:\n";
    out += "    Vec<T>: small-vector inline storage — header + "
           "first 8 elements in one allocation, element stream "
           "16-byte aligned (SIMD-friendly); growth moves to its "
           "own block, clone is one allocation\n";
    out += "    str: header + inline buffer in one allocation "
           "(capacity >= 16), copies are independent buffers\n";
    out += "    World<T>: struct-of-arrays slot table "
           "(slots/generations/free_list columns; hot generation "
           "column split from cold free list)\n";
    auto bce_e = ir.meta.find("bce_eliminated");
    auto bce_t = ir.meta.find("bce_total_gets");
    if (bce_e != ir.meta.end() && bce_t != ir.meta.end())
        out += "  proof-based check elimination: " + bce_e->second +
               " of " + bce_t->second +
               " Vec index bounds checks proven redundant and "
               "removed (the rest keep their panic contract)\n";
    out += "  FFI/serialization contract: declaration order is "
           "the layout; the compiler does not reorder fields, so "
           "extern C structs and stored formats stay stable\n";
    if (!g_pgo_summary.empty()) out += g_pgo_summary;
    return out;
}



} // namespace detail
} // namespace xphage::interface
