// xphage_middle — bounds-check elimination (split from ir_lower.cpp, structural refactor 2026-12-22)
#include "middle_detail.hpp"

namespace xphage::middle {
namespace detail {

namespace bce {

using Pair = std::pair<std::string, std::string>; // (index id, vec id)
struct Facts {
    std::set<Pair> upper;        // index < len(vec)
    std::set<std::string> lower; // index >= 0
    // Loop check propagation: index < bound (counted-loop guard)
    // and len(vec) >= n (dominating length proof). Together with
    // bound <= n they prove index < len(vec) inside the loop.
    std::set<std::pair<std::string, long long>> below;
    std::set<std::pair<std::string, long long>> len_at_least;
    bool operator==(const Facts& o) const {
        return upper == o.upper && lower == o.lower &&
               below == o.below && len_at_least == o.len_at_least;
    }
    void clear_all() {
        upper.clear(); lower.clear();
        below.clear(); len_at_least.clear();
    }
};

// Per-pulse summary for fact survival across calls: whether the
// callee may mutate global storage (transitively), and which
// parameters alias caller storage (ref/mut_ref).
struct FnSummary {
    bool known = false;
    bool mutates_globals = true;
    bool kills_all = false; // e.g. unbalanced capsule exit
    std::vector<char> param_ref;
};
bool is_pure_callee(const std::string& name) {
    static const std::set<std::string> kPure = {
        "$cast", "iter_has_next", "xp_to_string",
        "xp_str_len", "xp_str_char_len_at", "panic"};
    return kPure.count(name) > 0;
}
struct ModuleFacts {
    std::unordered_map<std::string, FnSummary> fns;
    std::set<std::string> globals;
};

bool is_reg(const std::string& s) {
    return !s.empty() && s[0] == '%';
}
std::string reg_name(const std::string& s) {
    return is_reg(s) ? s.substr(1) : s;
}
bool parse_const(const std::string& s, long long& v) {
    if (s.empty() || is_reg(s)) return false;
    char* end = nullptr;
    v = std::strtoll(s.c_str(), &end, 10);
    return end && *end == '\0';
}
bool coll_method(const std::string& extra, std::string& method) {
    if (extra.compare(0, 6, "$coll:") == 0) {
        method = extra.substr(6);
        return true;
    }
    if (extra.compare(0, 9, "$collptr:") == 0) {
        method = extra.substr(9);
        return true;
    }
    return false;
}

struct FnFacts {
    // reg name -> identity (field temps fold to base.field)
    std::unordered_map<std::string, std::string> ident;
    // temp reg name -> defining instruction (for len/compare/add)
    std::unordered_map<std::string, const IRInstr*> def;
    std::set<std::string> nonneg; // identities proven >= 0

    std::string id_of(const std::string& operand) const {
        if (!is_reg(operand)) return operand;
        auto it = ident.find(reg_name(operand));
        return it != ident.end() ? it->second : reg_name(operand);
    }
    // Vec identity when `operand` is a $coll:len result temp.
    bool len_vec(const std::string& operand, std::string& vec) const {
        if (!is_reg(operand)) return false;
        auto it = def.find(reg_name(operand));
        if (it == def.end() || it->second->op != IROpcode::Call)
            return false;
        std::string m;
        if (!coll_method(it->second->extra, m)) return false;
        if (m != "len" && m != "size") return false;
        // Only a Vec length bounds an index; Map/Set len does not
        // prove anything about a key lookup.
        if (it->second->ty.compare(0, 4, "Vec<") != 0) return false;
        if (it->second->operands.empty()) return false;
        vec = id_of(it->second->operands[0]);
        return true;
    }
    bool operand_nonneg(const std::string& operand) const {
        long long v;
        if (parse_const(operand, v)) return v >= 0;
        if (!is_reg(operand)) return false;
        if (nonneg.count(id_of(operand))) return true;
        std::string vec;
        return len_vec(operand, vec);
    }
};

void kill_id(Facts& f, const std::string& id) {
    for (auto it = f.upper.begin(); it != f.upper.end();) {
        const std::string& idx = it->first;
        const std::string& vec = it->second;
        bool hit = idx == id || vec == id ||
                   idx.compare(0, id.size() + 1, id + ".") == 0 ||
                   vec.compare(0, id.size() + 1, id + ".") == 0;
        if (hit) it = f.upper.erase(it);
        else ++it;
    }
    for (auto it = f.lower.begin(); it != f.lower.end();) {
        if (*it == id ||
            it->compare(0, id.size() + 1, id + ".") == 0)
            it = f.lower.erase(it);
        else ++it;
    }
    for (auto it = f.below.begin(); it != f.below.end();) {
        if (it->first == id ||
            it->first.compare(0, id.size() + 1, id + ".") == 0)
            it = f.below.erase(it);
        else ++it;
    }
    for (auto it = f.len_at_least.begin();
         it != f.len_at_least.end();) {
        if (it->first == id ||
            it->first.compare(0, id.size() + 1, id + ".") == 0)
            it = f.len_at_least.erase(it);
        else ++it;
    }
}
std::string fact_root(const std::string& id) {
    size_t cut = id.find('.');
    return cut == std::string::npos ? id : id.substr(0, cut);
}
void kill_global_facts(Facts& f, const ModuleFacts& mf) {
    for (auto it = f.upper.begin(); it != f.upper.end();)
        if (mf.globals.count(fact_root(it->first)) ||
            mf.globals.count(fact_root(it->second)))
            it = f.upper.erase(it);
        else ++it;
    for (auto it = f.lower.begin(); it != f.lower.end();)
        if (mf.globals.count(fact_root(*it))) it = f.lower.erase(it);
        else ++it;
    for (auto it = f.below.begin(); it != f.below.end();)
        if (mf.globals.count(fact_root(it->first)))
            it = f.below.erase(it);
        else ++it;
    for (auto it = f.len_at_least.begin();
         it != f.len_at_least.end();)
        if (mf.globals.count(fact_root(it->first)))
            it = f.len_at_least.erase(it);
        else ++it;
}

// Apply one instruction's effect to `f`. When `mark` is set, a
// proven get is rewritten in place and counted.
void transfer(const FnFacts& ff, const ModuleFacts& mf,
                     IRInstr& ins, Facts& f,
                     bool mark, int& eliminated, int& total) {
    std::string method;
    bool is_coll = ins.op == IROpcode::Call &&
                   coll_method(ins.extra, method);
    if (is_coll && (method == "get" || method == "at") &&
        ins.ty.compare(0, 4, "Vec<") == 0 &&
        ins.operands.size() >= 2) {
        std::string vec = ff.id_of(ins.operands[0]);
        std::string idx = ff.id_of(ins.operands[1]);
        long long cv;
        bool idx_const = parse_const(ins.operands[1], cv);
        bool lower = ff.operand_nonneg(ins.operands[1]) ||
                     f.lower.count(idx) > 0;
        bool upper = f.upper.count({idx, vec}) > 0;
        if (!upper) {
            // Counted-loop propagation: idx < bound and
            // len(vec) >= bound prove idx < len(vec).
            for (auto& b : f.below) {
                if (b.first != idx) continue;
                for (auto& la : f.len_at_least)
                    if (la.first == vec && la.second >= b.second)
                        upper = true;
            }
        }
        if (mark) {
            total++;
            if (lower && upper && !idx_const) {
                ins.extra += "_unchecked";
                eliminated++;
            } else if (lower && upper && idx_const && cv >= 0) {
                ins.extra += "_unchecked";
                eliminated++;
            }
        }
        // The checked get itself proves the pair from here on
        // (execution only continues past it when in bounds).
        if (!idx_const) {
            f.upper.insert({idx, vec});
            f.lower.insert(idx);
        } else if (cv >= 0) {
            f.len_at_least.insert({vec, cv + 1});
        }
        return;
    }
    if (is_coll) {
        // Pure reads keep every fact. push/add/set keep the
        // upper fact (len grows or is unchanged); shrinking
        // operations kill facts about that vec.
        if (method == "len" || method == "size" ||
            method == "is_empty" || method == "has" ||
            method == "get_or" || method == "keys" ||
            method == "values" || method == "to_vec" ||
            method == "push" || method == "add" ||
            method == "reserve" ||
            method == "set" || method == "get_unchecked" ||
            method == "at_unchecked" || method == "get" ||
            method == "at")
            return;
        if (!ins.operands.empty())
            kill_id(f, ff.id_of(ins.operands[0]));
        return;
    }
    switch (ins.op) {
        case IROpcode::Store:
            if (ins.operands.size() == 2)
                kill_id(f, ff.id_of(ins.operands[1]));
            break;
        case IROpcode::Call:
        case IROpcode::TailCall: {
            // Summary survival: a known pulse that cannot
            // mutate globals keeps facts about caller locals;
            // facts about ref/mut_ref arguments die (the callee
            // aliases that storage), as do global facts when
            // the callee may mutate globals. Unknown, extern
            // and signature-only callees kill everything.
            if (is_pure_callee(ins.extra)) break;
            auto it = mf.fns.find(ins.extra);
            if (it == mf.fns.end() || !it->second.known ||
                it->second.kills_all) {
                f.clear_all();
                break;
            }
            const FnSummary& sum = it->second;
            for (size_t i = 0; i < sum.param_ref.size() &&
                               i < ins.operands.size(); i++)
                if (sum.param_ref[i])
                    kill_id(f, ff.id_of(ins.operands[i]));
            if (sum.mutates_globals) kill_global_facts(f, mf);
            break;
        }
        case IROpcode::CallClosure:
        case IROpcode::CapsuleExit:
            // Unknown aliasing / arena release.
            f.clear_all();
            break;
        default:
            break;
    }
}

// Edge facts from a block-final brcond on a compare: what the
// true/false successor may assume.
void edge_facts(const FnFacts& ff, const IRBlock& blk,
                       Facts& on_true, Facts& on_false) {
    if (blk.instrs.empty()) return;
    const IRInstr& last = blk.instrs.back();
    if (last.op != IROpcode::BrCond || last.operands.empty()) return;
    if (!is_reg(last.operands[0])) return;
    auto it = ff.def.find(reg_name(last.operands[0]));
    if (it == ff.def.end()) return;
    const IRInstr& cmp = *it->second;
    if (cmp.operands.size() != 2) return;
    const std::string& a = cmp.operands[0];
    const std::string& b = cmp.operands[1];
    std::string vec;
    // index ? len(vec)
    auto upper_on = [&](bool true_branch, const std::string& idx_op,
                        const std::string& vec_id) {
        long long cv;
        if (parse_const(idx_op, cv)) return;
        (true_branch ? on_true : on_false)
            .upper.insert({ff.id_of(idx_op), vec_id});
    };
    if (ff.len_vec(b, vec)) {
        if (cmp.op == IROpcode::Lt) upper_on(true, a, vec);
        else if (cmp.op == IROpcode::Ge) upper_on(false, a, vec);
    } else if (ff.len_vec(a, vec)) {
        if (cmp.op == IROpcode::Gt) upper_on(true, b, vec);
        else if (cmp.op == IROpcode::Le) upper_on(false, b, vec);
    }
    // index ? 0  (lower bound)
    long long cv;
    auto lower_on = [&](bool true_branch, const std::string& idx_op) {
        long long c;
        if (parse_const(idx_op, c)) return;
        (true_branch ? on_true : on_false).lower.insert(ff.id_of(idx_op));
    };
    if (parse_const(b, cv) && cv == 0) {
        if (cmp.op == IROpcode::Ge) lower_on(true, a);
        else if (cmp.op == IROpcode::Lt) lower_on(false, a);
    } else if (parse_const(a, cv) && cv == 0) {
        if (cmp.op == IROpcode::Le) lower_on(true, b);
        else if (cmp.op == IROpcode::Gt) lower_on(false, b);
    }
    // Counted-loop guard: index < bound on one edge.
    auto below_on = [&](bool true_branch, const std::string& idx_op,
                        long long bound) {
        long long c;
        if (parse_const(idx_op, c)) return;
        (true_branch ? on_true : on_false)
            .below.insert({ff.id_of(idx_op), bound});
    };
    if (parse_const(b, cv)) {
        if (cmp.op == IROpcode::Lt) below_on(true, a, cv);
        else if (cmp.op == IROpcode::Le) below_on(true, a, cv + 1);
        else if (cmp.op == IROpcode::Ge) below_on(false, a, cv);
        else if (cmp.op == IROpcode::Gt) below_on(false, a, cv + 1);
    } else if (parse_const(a, cv)) {
        if (cmp.op == IROpcode::Gt) below_on(true, b, cv);
        else if (cmp.op == IROpcode::Ge) below_on(true, b, cv + 1);
        else if (cmp.op == IROpcode::Le) below_on(false, b, cv);
        else if (cmp.op == IROpcode::Lt) below_on(false, b, cv + 1);
    }
    // Dominating length proof: len(vec) >= n on one edge.
    auto len_on = [&](bool true_branch, const std::string& vec_id,
                      long long n) {
        if (n <= 0) return;
        (true_branch ? on_true : on_false)
            .len_at_least.insert({vec_id, n});
    };
    std::string vec2;
    if (ff.len_vec(b, vec2) && parse_const(a, cv)) {
        // cv ? len(vec)
        if (cmp.op == IROpcode::Le) len_on(true, vec2, cv);
        else if (cmp.op == IROpcode::Lt) len_on(true, vec2, cv + 1);
        else if (cmp.op == IROpcode::Gt) len_on(false, vec2, cv);
        else if (cmp.op == IROpcode::Ge) len_on(false, vec2, cv + 1);
    } else if (ff.len_vec(a, vec2) && parse_const(b, cv)) {
        // len(vec) ? cv
        if (cmp.op == IROpcode::Ge) len_on(true, vec2, cv);
        else if (cmp.op == IROpcode::Gt) len_on(true, vec2, cv + 1);
        else if (cmp.op == IROpcode::Lt) len_on(false, vec2, cv);
        else if (cmp.op == IROpcode::Le) len_on(false, vec2, cv + 1);
    }
}

void run_function(IRFunction& fn, const ModuleFacts& mf,
                         int& eliminated, int& total) {
    if (fn.blocks.empty()) return;
    FnFacts ff;
    for (auto& p : fn.params) ff.ident[p.name] = p.name;
    for (auto& blk : fn.blocks)
        for (auto& ins : blk.instrs) {
            if (!ins.dest.empty() && is_reg(ins.dest))
                ff.def[reg_name(ins.dest)] = &ins;
            if ((ins.op == IROpcode::GEP || ins.op == IROpcode::GEPAddr) &&
                !ins.dest.empty() && !ins.operands.empty())
                ff.ident[reg_name(ins.dest)] =
                    ff.id_of(ins.operands[0]) + "." + ins.extra;
        }
    // Non-negative identities: a slot is >= 0 when EVERY store
    // to it stores a provably non-negative value (constant,
    // len(), non-negative slot, or non-negative + constant).
    // Must-analysis: start optimistic, drop on any bad store.
    {
        std::set<std::string> cand;
        for (auto& blk : fn.blocks)
            for (auto& ins : blk.instrs)
                if (ins.op == IROpcode::Store && ins.operands.size() == 2 &&
                    is_reg(ins.operands[1]))
                    cand.insert(ff.id_of(ins.operands[1]));
        ff.nonneg = cand;
        auto src_nonneg = [&](const std::string& src) {
            if (ff.operand_nonneg(src)) return true;
            if (!is_reg(src)) return false;
            auto it = ff.def.find(reg_name(src));
            if (it == ff.def.end()) return false;
            const IRInstr& d = *it->second;
            if (d.op == IROpcode::Add && d.operands.size() == 2) {
                long long v;
                if (parse_const(d.operands[1], v) && v >= 0 &&
                    ff.operand_nonneg(d.operands[0])) return true;
                if (parse_const(d.operands[0], v) && v >= 0 &&
                    ff.operand_nonneg(d.operands[1])) return true;
            }
            return false;
        };
        bool changed = true;
        while (changed) {
            changed = false;
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs) {
                    if (ins.op != IROpcode::Store ||
                        ins.operands.size() != 2) continue;
                    std::string dst = ff.id_of(ins.operands[1]);
                    if (!ff.nonneg.count(dst)) continue;
                    // Compound store dst += k keeps non-negativity
                    // for k >= 0; other compounds do not.
                    bool ok;
                    if (ins.extra == "+=") {
                        long long v;
                        ok = parse_const(ins.operands[0], v) && v >= 0;
                    } else if (ins.extra == "-=" || ins.extra == "*=" ||
                               ins.extra == "/=" || ins.extra == "%=" ||
                               ins.extra == "&=" || ins.extra == "|=" ||
                               ins.extra == "^=" || ins.extra == "<<=" ||
                               ins.extra == ">>=") {
                        ok = false;
                    } else {
                        ok = src_nonneg(ins.operands[0]);
                    }
                    if (!ok) {
                        ff.nonneg.erase(dst);
                        changed = true;
                    }
                }
        }
        // A slot never stored to in this function (parameter,
        // field) is not proven: cand only held stored slots,
        // but a stored slot whose identity is a field of a
        // parameter could be mutated by a callee between guard
        // and get — call invalidation covers that. A slot with
        // no store at all never entered cand.
    }
    // CFG + must-analysis.
    int nb = (int)fn.blocks.size();
    std::unordered_map<std::string, int> blk_idx;
    for (int i = 0; i < nb; i++) blk_idx[fn.blocks[i].label] = i;
    struct Edge { int from; bool is_true; bool is_cond; };
    std::vector<std::vector<Edge>> preds(nb);
    for (int i = 0; i < nb; i++) {
        for (auto& ins : fn.blocks[i].instrs) {
            // Only the first terminator is a real edge: lowering
            // emits unreachable instructions after a ret (the
            // join br of an if whose arm returned), and treating
            // that br as a path would intersect away the guard
            // fact the returning arm never reaches the join with.
            if (ins.op == IROpcode::Ret) break;
            if (ins.op == IROpcode::Br && !ins.operands.empty()) {
                auto it = blk_idx.find(ins.operands[0]);
                if (it != blk_idx.end())
                    preds[it->second].push_back({i, true, false});
            } else if (ins.op == IROpcode::BrCond &&
                       ins.operands.size() >= 3) {
                auto t = blk_idx.find(ins.operands[1]);
                auto f = blk_idx.find(ins.operands[2]);
                if (t != blk_idx.end())
                    preds[t->second].push_back({i, true, true});
                if (f != blk_idx.end())
                    preds[f->second].push_back({i, false, true});
            }
            if (ins.op == IROpcode::Br || ins.op == IROpcode::BrCond)
                break;
        }
        // Fall-through to the next block when no terminator.
        bool has_term = false;
        for (auto& ins : fn.blocks[i].instrs)
            if (ins.op == IROpcode::Br || ins.op == IROpcode::BrCond ||
                ins.op == IROpcode::Ret)
                has_term = true;
        if (!has_term && i + 1 < nb)
            preds[i + 1].push_back({i, true, false});
    }
    // Universe for the optimistic initialisation.
    Facts universe;
    {
        std::set<std::string> idxs, vecs;
        std::set<long long> bounds;
        for (auto& blk : fn.blocks)
            for (auto& ins : blk.instrs) {
                std::string m;
                if (ins.op == IROpcode::Call &&
                    coll_method(ins.extra, m) &&
                    (m == "get" || m == "at") &&
                    ins.operands.size() >= 2) {
                    universe.upper.insert({ff.id_of(ins.operands[1]),
                                           ff.id_of(ins.operands[0])});
                    universe.lower.insert(ff.id_of(ins.operands[1]));
                    idxs.insert(ff.id_of(ins.operands[1]));
                    vecs.insert(ff.id_of(ins.operands[0]));
                    long long c;
                    if (parse_const(ins.operands[1], c))
                        bounds.insert(c + 1);
                }
                if ((ins.op == IROpcode::Lt || ins.op == IROpcode::Le ||
                     ins.op == IROpcode::Gt || ins.op == IROpcode::Ge) &&
                    ins.operands.size() == 2) {
                    long long c;
                    if (parse_const(ins.operands[0], c)) {
                        bounds.insert(c); bounds.insert(c + 1);
                    }
                    if (parse_const(ins.operands[1], c)) {
                        bounds.insert(c); bounds.insert(c + 1);
                    }
                }
            }
        for (auto& i : idxs)
            for (long long b : bounds) universe.below.insert({i, b});
        for (auto& v : vecs)
            for (long long b : bounds)
                universe.len_at_least.insert({v, b});
    }
    std::vector<Facts> entry(nb, universe), exit_f(nb, universe);
    entry[0] = Facts{};
    auto intersect = [](const Facts& a, const Facts& b) {
        Facts r;
        for (auto& p : a.upper) if (b.upper.count(p)) r.upper.insert(p);
        for (auto& s : a.lower) if (b.lower.count(s)) r.lower.insert(s);
        for (auto& p : a.below) if (b.below.count(p)) r.below.insert(p);
        for (auto& p : a.len_at_least)
            if (b.len_at_least.count(p)) r.len_at_least.insert(p);
        return r;
    };
    for (int iter = 0; iter < 100; iter++) {
        bool changed = false;
        for (int i = 0; i < nb; i++) {
            if (i != 0 && !preds[i].empty()) {
                Facts acc;
                bool first = true;
                for (auto& e : preds[i]) {
                    Facts ef = exit_f[e.from];
                    if (e.is_cond) {
                        Facts on_true, on_false;
                        edge_facts(ff, fn.blocks[e.from], on_true, on_false);
                        const Facts& add = e.is_true ? on_true : on_false;
                        ef.upper.insert(add.upper.begin(), add.upper.end());
                        ef.lower.insert(add.lower.begin(), add.lower.end());
                        ef.below.insert(add.below.begin(), add.below.end());
                        ef.len_at_least.insert(add.len_at_least.begin(),
                                               add.len_at_least.end());
                    }
                    acc = first ? ef : intersect(acc, ef);
                    first = false;
                }
                if (!(acc == entry[i])) { entry[i] = acc; changed = true; }
            }
            Facts f = entry[i];
            int dummy_e = 0, dummy_t = 0;
            for (auto& ins : fn.blocks[i].instrs)
                transfer(ff, mf, ins, f, false, dummy_e, dummy_t);
            if (!(f == exit_f[i])) { exit_f[i] = f; changed = true; }
        }
        if (!changed) break;
    }
    // Marking pass with the converged entry facts.
    for (int i = 0; i < nb; i++) {
        Facts f = entry[i];
        for (auto& ins : fn.blocks[i].instrs)
            transfer(ff, mf, ins, f, true, eliminated, total);
    }
}

} // namespace bce

bce::ModuleFacts compute_module_facts(IRModule& mod) {
    bce::ModuleFacts mf;
    for (auto& g : mod.globals) mf.globals.insert(g.name);
    static const std::set<std::string> kMutating = {
        "push", "pop", "set", "clear", "remove", "remove_at",
        "reserve", "add", "insert", "sort", "reverse"};
    std::unordered_map<std::string, IRFunction*> by_name;
    for (auto& fn : mod.functions) by_name[fn.name] = &fn;
    for (auto& fn : mod.functions) {
        bce::FnSummary sum;
        sum.known = !fn.blocks.empty();
        sum.mutates_globals = false;
        for (auto& p : fn.params)
            sum.param_ref.push_back(
                (p.type_name.rfind("ref ", 0) == 0 ||
                 p.type_name.rfind("mut_ref ", 0) == 0) ? 1 : 0);
        if (sum.known) {
            // Identity roots, mirroring FnFacts.
            std::unordered_map<std::string, std::string> ident;
            std::set<std::string> params;
            for (auto& p : fn.params) {
                ident[p.name] = p.name;
                params.insert(p.name);
            }
            auto id_of = [&](const std::string& op) {
                if (!bce::is_reg(op)) return op;
                auto it = ident.find(bce::reg_name(op));
                return it == ident.end() ? bce::reg_name(op)
                                         : it->second;
            };
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs)
                    if ((ins.op == IROpcode::GEP ||
                         ins.op == IROpcode::GEPAddr) &&
                        !ins.dest.empty() && !ins.operands.empty())
                        ident[bce::reg_name(ins.dest)] =
                            id_of(ins.operands[0]) + "." + ins.extra;
            int capsule_depth = 0;
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs) {
                    if (ins.op == IROpcode::CapsuleEnter)
                        capsule_depth++;
                    else if (ins.op == IROpcode::CapsuleExit) {
                        if (--capsule_depth < 0) sum.kills_all = true;
                    } else if (ins.op == IROpcode::Store &&
                               ins.operands.size() == 2) {
                        std::string root =
                            bce::fact_root(id_of(ins.operands[1]));
                        if (mf.globals.count(root))
                            sum.mutates_globals = true;
                        // A store through an unknown root (call
                        // result, deref) may reach a global.
                        else if (!params.count(root) &&
                                 ident.find(root) == ident.end() &&
                                 root.rfind("$", 0) != 0 &&
                                 id_of(ins.operands[1]).find('.') !=
                                     std::string::npos)
                            sum.mutates_globals = true;
                    } else if (ins.op == IROpcode::CallClosure) {
                        sum.mutates_globals = true;
                    } else if (ins.op == IROpcode::Call ||
                               ins.op == IROpcode::TailCall) {
                        std::string m;
                        if (bce::coll_method(ins.extra, m)) {
                            if (kMutating.count(m) &&
                                !ins.operands.empty()) {
                                std::string root = bce::fact_root(
                                    id_of(ins.operands[0]));
                                if (mf.globals.count(root))
                                    sum.mutates_globals = true;
                            }
                        } else if (!bce::is_pure_callee(ins.extra) &&
                                   !by_name.count(ins.extra)) {
                            sum.mutates_globals = true;
                        }
                    }
                }
        }
        mf.fns[fn.name] = sum;
    }
    // Transitive closure over the call graph.
    bool changed = true;
    while (changed) {
        changed = false;
        for (auto& fn : mod.functions) {
            auto& sum = mf.fns[fn.name];
            if (!sum.known) continue;
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs) {
                    if (ins.op != IROpcode::Call &&
                        ins.op != IROpcode::TailCall) continue;
                    auto it = mf.fns.find(ins.extra);
                    if (it == mf.fns.end()) continue;
                    if ((it->second.mutates_globals ||
                         !it->second.known) &&
                        !sum.mutates_globals) {
                        sum.mutates_globals = true;
                        changed = true;
                    }
                    if (it->second.kills_all && !sum.kills_all) {
                        sum.kills_all = true;
                        changed = true;
                    }
                }
        }
    }
    return mf;
}

void eliminate_proven_bounds_checks(IRModule& mod) {
    int eliminated = 0, total = 0;
    bce::ModuleFacts mf = compute_module_facts(mod);
    for (auto& fn : mod.functions)
        bce::run_function(fn, mf, eliminated, total);
    mod.meta["bce_eliminated"] = std::to_string(eliminated);
    mod.meta["bce_total_gets"] = std::to_string(total);
}


// ── Module lowering ───────────────────────────────────────────

} // namespace detail
} // namespace xphage::middle
