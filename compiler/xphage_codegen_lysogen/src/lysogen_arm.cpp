// xphage_codegen_lysogen — AArch64 function generation (split from lysogen_codegen.cpp, structural refactor 2026-12-22)
#include "lysogen_detail.hpp"

namespace xphage::codegen_lysogen {
namespace detail {

    bool FnGenArm::move_eligible(const std::string& operand) {
        if (!is_reg(operand)) return false;
        std::string n = reg_name(operand);
        auto it = move_def_at_.find(n);
        return move_eligible_.count(n) && it != move_def_at_.end() &&
               it->second.first == cur_block_ &&
               it->second.second < cur_instr_;
    }

    FnGenArm::FnGenArm(Codegen& c, const IRFunction& f, const FnSig& s) : cg(c), fn(f), sig(s) {}

    void FnGenArm::compute_regalloc() {
        if (std::getenv("XPHAGE_NO_REGALLOC")) return;
        auto candidates = regalloc_candidates(
            cg, fn, reg_type, slot, field_refs, captures_,
            ref_params_, env_param_);
        auto alloc = linear_scan_allocate(fn, candidates, 8);
        std::set<int> used;
        for (auto& [n, r] : alloc) {
            alloc_regs_[n] = 19 + r;
            used.insert(19 + r);
        }
        alloc_save_regs_.assign(used.begin(), used.end());
        if (!alloc_save_regs_.empty())
            frame_size += (int32_t)(
                (alloc_save_regs_.size() * 8 + 15) / 16 * 16);
    }

    Emitter& FnGenArm::e() { return cg.e; }

    bool FnGenArm::fail(const std::string& m) { if (err.empty()) err = m; return false; }

    bool FnGenArm::unsup(const std::string& what) {
        return fail(cg.unsupported(fn.name, what));
    }

    std::string FnGenArm::unique_label(const std::string& hint) {
        return ".L" + mangle(fn.name) + "_arm_" + hint + "_" +
               std::to_string(label_counter++);
    }

    // ── instruction helpers (x0 = accumulator, x1 = tmp,
    //    x9 = tmp2, x16/x17 = scratch, d0 = float accumulator)
    void FnGenArm::w(uint32_t v) { e().word(v); }

    void FnGenArm::mov_r(int d, int s) { if (d != s) w(0xAA0003E0u | (s << 16) | d); }

    void FnGenArm::mov_imm64(int d, uint64_t v) {
        bool first = true;
        for (int hw = 0; hw < 4; hw++) {
            uint64_t chunk = (v >> (16 * hw)) & 0xffff;
            if (!first && chunk == 0) continue;
            w((first ? 0xD2800000u : 0xF2800000u) | (hw << 21) |
              ((uint32_t)chunk << 5) | d);
            first = false;
        }
    }

    void FnGenArm::add_imm(int d, int n, int32_t imm) {
        if (imm >= 0 && imm < 4096) w(0x91000000u | (imm << 10) | (n << 5) | d);
        else if (imm < 0 && imm > -4096) w(0xD1000000u | ((-imm) << 10) | (n << 5) | d);
        else { mov_imm64(16, (uint64_t)(int64_t)imm);
               w(0x8B000000u | (16 << 16) | (n << 5) | d); }
    }

    void FnGenArm::alu_r(uint32_t base, int d, int n, int m) {
        w(base | (m << 16) | (n << 5) | d);
    }

    void FnGenArm::cmp_r(int n, int m) { w(0xEB00001Fu | (m << 16) | (n << 5)); }

    void FnGenArm::cmp_imm0(int n) { w(0xF100001Fu | (n << 5)); }

    void FnGenArm::cset(int d, int cond) { // cond: AArch64 condition code
        w(0x9A800400u | (31 << 16) | ((cond ^ 1) << 12) | (31 << 5) | d);
    }

    void FnGenArm::extend_x0(int width, bool uns) {
        if (width >= 64) return;
        if (uns) {
            if (width == 8) w(0x53001C00u);       // uxtb w0, w0
            else if (width == 16) w(0x53003C00u); // uxth w0, w0
            else w(0x2A0003E0u);                  // mov w0, w0
        } else {
            uint32_t imms = width == 8 ? 7 : width == 16 ? 15 : 31;
            w(0x93400000u | (imms << 10));        // sxt* x0, w0
        }
    }

    void FnGenArm::slot_addr_x16(int32_t off) { add_imm(16, 29, off); }

    void FnGenArm::load_slot(int d, int32_t off) {
        if (off >= -256 && off <= 255)
            w(0xF8400000u | (((uint32_t)off & 0x1ff) << 12) | (29 << 5) | d);
        else { slot_addr_x16(off); w(0xF9400000u | (16 << 5) | d); }
    }

    void FnGenArm::store_slot(int32_t off, int s) {
        if (off >= -256 && off <= 255)
            w(0xF8000000u | (((uint32_t)off & 0x1ff) << 12) | (29 << 5) | s);
        else { slot_addr_x16(off); w(0xF9000000u | (16 << 5) | s); }
    }

    void FnGenArm::consume_move_body(const std::string& operand) {
        std::string n = reg_name(operand);
        if (slot.count(n)) store_slot(slot[n], 31); // xzr
    }

    void FnGenArm::load_slot_d(int d, int32_t off) {
        if (off >= -256 && off <= 255)
            w(0xFC400000u | (((uint32_t)off & 0x1ff) << 12) | (29 << 5) | d);
        else { slot_addr_x16(off); w(0xFD400000u | (16 << 5) | d); }
    }

    void FnGenArm::store_slot_d(int32_t off, int s) {
        if (off >= -256 && off <= 255)
            w(0xFC000000u | (((uint32_t)off & 0x1ff) << 12) | (29 << 5) | s);
        else { slot_addr_x16(off); w(0xFD000000u | (16 << 5) | s); }
    }

    // ldr/str xD, [xBase, #off]
    void FnGenArm::load_ptr_off(int d, int base, int32_t off) {
        if (off >= 0 && off % 8 == 0 && off / 8 < 4096)
            w(0xF9400000u | ((off / 8) << 10) | (base << 5) | d);
        else { add_imm(16, base, off); w(0xF9400000u | (16 << 5) | d); }
    }

    void FnGenArm::store_ptr_off(int base, int32_t off, int s) {
        if (off >= 0 && off % 8 == 0 && off / 8 < 4096)
            w(0xF9000000u | ((off / 8) << 10) | (base << 5) | s);
        else { add_imm(16, base, off); w(0xF9000000u | (16 << 5) | s); }
    }

    int32_t FnGenArm::arg_temp(int i) const {
        return -(int32_t)(16 + 8 * (slot.size() + 1 + i));
    }

    void FnGenArm::stage_x0(int i) { store_slot(arg_temp(i), 0); }

    void FnGenArm::stage_d0(int i) { store_slot_d(arg_temp(i), 0); }

    void FnGenArm::jmp_label(const std::string& l) {
        e().arm_fixups.push_back({e().pos(), l, 0}); w(0x14000000u);
    }

    void FnGenArm::jcc_label(int cond, const std::string& l) {
        e().arm_fixups.push_back({e().pos(), l, 1}); w(0x54000000u | cond);
    }

    void FnGenArm::call_sym(const std::string& sym) {
        e().externs.insert(sym);
        e().relocs.push_back({e().pos(), sym, 283, 0}); // R_AARCH64_CALL26
        w(0x94000000u); // bl
    }

    void FnGenArm::lea_sym(int d, const std::string& sym) {
        e().relocs.push_back({e().pos(), sym, 275, 0}); // ADR_PREL_PG_HI21
        w(0x90000000u | d);                             // adrp xD, sym
        e().relocs.push_back({e().pos(), sym, 277, 0}); // ADD_ABS_LO12_NC
        w(0x91000000u | (d << 5) | d);                  // add xD, xD, :lo12:
    }

    void FnGenArm::load_sym(int d, const std::string& sym) {
        e().relocs.push_back({e().pos(), sym, 275, 0});
        w(0x90000000u | 16);                            // adrp x16, sym
        e().relocs.push_back({e().pos(), sym, 286, 0}); // LDST64_ABS_LO12_NC
        w(0xF9400000u | (16 << 5) | d);                 // ldr xD, [x16, :lo12:]
    }

    void FnGenArm::store_sym(const std::string& sym, int s) {
        e().relocs.push_back({e().pos(), sym, 275, 0});
        w(0x90000000u | 16);
        e().relocs.push_back({e().pos(), sym, 286, 0});
        w(0xF9000000u | (16 << 5) | s);                 // str xS, [x16, :lo12:]
    }

    void FnGenArm::panic_msg(const std::string& msg) {
        std::string sym = e().intern_rodata(msg, true);
        lea_sym(0, sym);
        call_sym("xprt_str_new");
        call_sym("xprt_panic"); // x0 = XpStr*
        w(0xD4200020u);         // brk #1 (unreachable)
    }

    VType FnGenArm::operand_type(const std::string& o) {
        if (is_reg(o)) {
            auto it = reg_type.find(reg_name(o));
            if (it != reg_type.end()) return it->second;
            auto git = cg.globals.find(reg_name(o));
            if (git != cg.globals.end()) return git->second.type;
            return VType{};
        }
        return parse_literal(o).type;
    }

    void FnGenArm::note_type(const std::string& dest, VType t) {
        if (dest.empty() || !t.known()) return;
        std::string n = reg_name(dest);
        auto it = reg_type.find(n);
        if (it == reg_type.end() || !it->second.known()) reg_type[n] = t;
    }

    void FnGenArm::infer_types() {
        for (size_t i = 0; i < fn.params.size(); i++) {
            reg_type[fn.params[i].name] = sig.params[i];
            if (i < sig.param_ref.size() && sig.param_ref[i]) {
                ref_params_.insert(fn.params[i].name);
                field_refs.insert(fn.params[i].name);
            }
        }
        if (!fn.params.empty() &&
            fn.params[0].type_name.rfind("$env:", 0) == 0)
            env_param_ = fn.params[0].name;
        {
            auto caps = xphage::fntype::parse_captures(fn.captures);
            for (size_t i = 0; i < caps.size(); i++) {
                VType ct = type_from_name(caps[i].second);
                captures_[caps[i].first] = {(int32_t)(8 * i), ct};
                reg_type[caps[i].first] = ct;
            }
        }
        for (auto& [name, gi] : cg.globals) reg_type[name] = gi.type;
        // Field references known before emission (see x86_64:
        // a Ret in an early-layout block can execute after a
        // GEP in a later-layout block via a loop back edge).
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
            if ((ins.op == IROpcode::GEP || ins.op == IROpcode::GEPAddr) &&
                !ins.dest.empty())
                field_refs.insert(reg_name(ins.dest));
        for (int pass = 0; pass < 6; pass++)
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs) infer_instr(ins);
    }

    void FnGenArm::infer_instr(const IRInstr& ins) {
        switch (ins.op) {
            case IROpcode::Alloca: {
                if (ins.extra.rfind("struct:", 0) == 0)
                    note_type(ins.dest, vt_agg(ins.extra.substr(7)));
                else if (ins.extra.rfind("flux:", 0) == 0)
                    note_type(ins.dest, vt_unsupported("flux value"));
                else if (ins.extra == "lambda")
                    note_type(ins.dest, vt_unsupported("closure/lambda value"));
                else if (!ins.extra.empty())
                    note_type(ins.dest, type_from_name(ins.extra));
                break;
            }
            case IROpcode::Store: {
                if (ins.operands.size() == 2) {
                    VType vt = operand_type(ins.operands[0]);
                    if (ins.extra == "=" || ins.extra.empty() ||
                        cg.globals.count(reg_name(ins.operands[1])) == 0)
                        note_type(ins.operands[1], vt);
                }
                break;
            }
            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod: {
                if (ins.operands.size() != 2) break;
                VType a = operand_type(ins.operands[0]);
                VType b = operand_type(ins.operands[1]);
                if (ins.op == IROpcode::Add && ins.extra == "+" &&
                    (a.kind == Kind::Str || b.kind == Kind::Str)) {
                    note_type(ins.dest, vt_simple(Kind::Str)); break;
                }
                if (!ins.ty.empty()) { note_type(ins.dest, type_from_name(ins.ty)); break; }
                if (a.kind == Kind::Float || b.kind == Kind::Float)
                    note_type(ins.dest, vt_float(a.f32 || b.f32));
                else if (a.kind == Kind::Char && b.is_int_like())
                    note_type(ins.dest, vt_simple(Kind::Char));
                else if (a.is_int_like() || b.is_int_like())
                    note_type(ins.dest, vt_int(64));
                break;
            }
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
            case IROpcode::And: case IROpcode::Or:
                note_type(ins.dest, vt_simple(Kind::Bool)); break;
            case IROpcode::Not:
                note_type(ins.dest, ins.extra == "bitwise"
                    ? operand_type(ins.operands.empty() ? "" : ins.operands[0])
                    : vt_simple(Kind::Bool));
                break;
            case IROpcode::Call: case IROpcode::TailCall:
                note_type(ins.dest, call_ret_type(ins)); break;
            case IROpcode::Load:
                if (!ins.ty.empty()) note_type(ins.dest, type_from_name(ins.ty));
                else if (!ins.operands.empty())
                    note_type(ins.dest, operand_type(ins.operands[0]));
                break;
            case IROpcode::AddrOf:
                note_type(ins.dest, vt_simple(Kind::Ptr)); break;
            case IROpcode::GEP: case IROpcode::GEPAddr: {
                if (!ins.operands.empty()) {
                    VType bt = operand_type(ins.operands[0]);
                    if (bt.kind == Kind::Agg) {
                        std::string ft = agg_field_type(cg.mod, bt.name, ins.extra, nullptr);
                        if (!ft.empty()) note_type(ins.dest, type_from_name(ft));
                    }
                }
                break;
            }
            case IROpcode::Spawn: {
                if (ins.extra == "tuple") {
                    std::string tt = "(";
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) tt += ", ";
                        VType ot = operand_type(ins.operands[i]);
                        tt += ot.known() ? type_desc(ot) : "int";
                    }
                    note_type(ins.dest, vt_agg(tt + ")"));
                } else {
                    size_t cc = ins.extra.rfind("::");
                    if (cc != std::string::npos)
                        note_type(ins.dest, vt_agg(ins.extra.substr(0, cc)));
                }
                break;
            }
            case IROpcode::EnumMatch: {
                note_type(ins.dest, vt_simple(Kind::Bool));
                if (ins.operands.size() >= 2 && !ins.operands[1].empty()) {
                    size_t dot = ins.extra.rfind('.');
                    if (dot != std::string::npos) {
                        AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, dot));
                        std::string var = ins.extra.substr(dot + 1);
                        long idx = ins.operands.size() >= 3
                            ? std::strtol(ins.operands[2].c_str(), nullptr, 10) : 0;
                        if (L.enm)
                            for (auto& v : L.enm->variants)
                                if (v.name == var && idx >= 0 &&
                                    idx < (long)v.payload.size())
                                    note_type(ins.operands[1],
                                        type_from_name(param_type_name(v.payload[idx])));
                    }
                }
                break;
            }
            case IROpcode::Proc: case IROpcode::Env:
                note_type(ins.dest, vt_simple(Kind::Str)); break;
            case IROpcode::MakeClosure: {
                size_t n1 = ins.extra.find('\n');
                size_t n2 = n1 == std::string::npos ? n1 : ins.extra.find('\n', n1 + 1);
                std::string ft = n1 == std::string::npos ? ""
                    : ins.extra.substr(n1 + 1, n2 == std::string::npos
                        ? std::string::npos : n2 - n1 - 1);
                std::string caps = n2 == std::string::npos ? ""
                    : ins.extra.substr(n2 + 1);
                bool bad = false; std::string bad_ty;
                for (auto& [cn, ct] : xphage::fntype::parse_captures(caps)) {
                    VType vt = type_from_name(ct);
                    if (!scalar_kind(vt.kind)) { bad = true; bad_ty = ct; break; }
                }
                if (bad)
                    note_type(ins.dest, vt_unsupported(
                        "closure capturing a value of type '" + bad_ty +
                        "' (native closures capture scalar/str/closure/aggregate values only)"));
                else
                    note_type(ins.dest, vt_closure(ft));
                break;
            }
            case IROpcode::CallClosure: {
                std::vector<std::string> ps; std::string r;
                if (xphage::fntype::split_fn_type(ins.extra, ps, r))
                    note_type(ins.dest, type_from_name(r.empty() ? "void" : r));
                break;
            }
            case IROpcode::Phi:
                for (auto& o : ins.operands) {
                    VType t = operand_type(o);
                    if (t.known()) { note_type(ins.dest, t); break; }
                }
                break;
            default: break;
        }
    }

    VType FnGenArm::call_ret_type(const IRInstr& ins) {
        const std::string& callee = ins.extra;
        if (callee.rfind("$coll", 0) == 0 && !ins.operands.empty()) {
            std::string method = callee.substr(callee.find(':') + 1);
            VType rt = operand_type(ins.operands[0]);
            AggLayout L = rt.kind == Kind::Agg ? agg_layout(cg.mod, rt.name)
                                               : AggLayout{};
            if (method == "len" || method == "size") return vt_int(64);
            if (method == "has" || method == "is_empty" || method == "add")
                return vt_simple(Kind::Bool);
            if (method == "remove") return vt_int(64);
            if (method == "keys" && L.args.size() == 2)
                return vt_agg("Vec<" + L.args[0] + ">");
            if (method == "values" && L.args.size() == 2)
                return vt_agg("Vec<" + L.args[1] + ">");
            if (method == "to_vec" && L.args.size() == 1)
                return vt_agg("Vec<" + L.args[0] + ">");
            if (L.kind == "Vec" && L.args.size() == 1)
                return type_from_name(L.args[0]);
            if (L.kind == "Map" && L.args.size() == 2)
                return type_from_name(L.args[1]);
            return vt_simple(Kind::Void);
        }
        if (callee == "xp_str_len" || callee == "xp_str_char_len_at") return vt_int(64);
        if (callee == "xp_str_byte_at") return vt_int(8, true);
        if (callee == "xp_str_char_at") return vt_simple(Kind::Char);
        if (callee == "xp_str_slice") return vt_simple(Kind::Str);
        if (callee == "xp_to_string" || callee == "iter_has_next")
            return callee == "xp_to_string" ? vt_simple(Kind::Str) : vt_simple(Kind::Bool);
        if (callee == "$cast") return type_from_name(ins.ty);
        if (callee == "$str_append_at" || callee == "$str_append_at_ptr")
            return vt_simple(Kind::Str);
        if (callee == "panic") return vt_simple(Kind::Void);
        auto it = cg.fns.find(callee);
        if (it != cg.fns.end()) return it->second.ret;
        return VType{};
    }

    void FnGenArm::allocate_slots() {
        std::set<std::string> names;
        for (auto& p : fn.params) names.insert(p.name);
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) {
            if (!ins.dest.empty() && !cg.globals.count(reg_name(ins.dest)))
                names.insert(reg_name(ins.dest));
            if (ins.op == IROpcode::EnumMatch && ins.operands.size() >= 2 &&
                !ins.operands[1].empty())
                names.insert(reg_name(ins.operands[1]));
            for (auto& o : ins.operands)
                if (is_reg(o) && !cg.globals.count(reg_name(o)))
                    names.insert(reg_name(o));
        }
        int32_t idx = 0;
        for (auto& n : names) slot[n] = -(16 + 8 * (idx++ + 1));
        int32_t bytes = 32 + (int32_t)(names.size() + 80) * 8; // 64+ = string-literal temporaries
        frame_size = (bytes + 15) / 16 * 16;
    }

    // Convert x0/d0 from have to want (mirrors x86_64 convert).
    bool FnGenArm::convert(VType have, VType want) {
        if (!have.known() || !want.known()) return true;
        if (have.kind == Kind::Unsupported) return unsup("value of type '" + have.name + "'");
        if (want.kind == Kind::Unsupported) return unsup("value of type '" + want.name + "'");
        if (want.kind == Kind::Void) return true;
        if (want.kind == Kind::Float) {
            if (have.kind == Kind::Float) {
                if (want.f32 && !have.f32) {
                    w(0x1E624000u); // fcvt s0, d0
                    w(0x1E22C000u); // fcvt d0, s0
                }
                return true;
            }
            if (have.is_int_like()) {
                bool uns = have.kind == Kind::Int && have.uns;
                w(uns ? 0x9E630000u : 0x9E620000u); // u/scvtf d0, x0
                if (want.f32) { w(0x1E624000u); w(0x1E22C000u); }
                return true;
            }
            return unsup("conversion from " + type_desc(have) + " to float");
        }
        if (want.kind == Kind::Closure) {
            if (have.kind == Kind::Closure || have.kind == Kind::Int) return true;
            return unsup("conversion from " + type_desc(have) + " to closure");
        }
        if (want.kind == Kind::Ptr) {
            if (have.kind == Kind::Ptr || have.kind == Kind::Int ||
                have.kind == Kind::Agg) return true;
            return unsup("conversion from " + type_desc(have) + " to pointer");
        }
        if (want.kind == Kind::Agg) {
            if (have.kind == Kind::Agg || have.kind == Kind::Ptr ||
                have.kind == Kind::Int) return true;
            return unsup("conversion from " + type_desc(have) + " to " + want.name);
        }
        if (have.kind == Kind::Agg)
            return unsup("conversion from " + have.name + " to " + type_desc(want));
        if (have.kind == Kind::Ptr && want.kind == Kind::Int) return true;
        if (have.kind == Kind::Closure || have.kind == Kind::Ptr)
            return unsup("conversion from " + type_desc(have) + " to " + type_desc(want));
        if (want.kind == Kind::Str) {
            if (have.kind == Kind::Str) return true;
            return unsup("conversion from " + type_desc(have) + " to str");
        }
        if (have.kind == Kind::Float) {
            // fcvtz{s,u} saturates to 64 bits and maps NaN to 0.
            // Narrower targets clamp to the target width first
            // (csel), or cast(1.0e30, i32) would wrap to -1.
            bool uns = want.kind == Kind::Int && want.uns;
            w(uns ? 0x9E790000u : 0x9E780000u); // fcvtzu/fcvtzs x0, d0
            if (want.kind == Kind::Int && want.width < 64) {
                auto csel_x0_x9 = [&](int cond) {
                    w(0x9A800120u | (cond << 12)); // csel x0, x9, x0, cond
                };
                if (want.uns) {
                    mov_imm64(9, (1ULL << want.width) - 1);
                    cmp_r(0, 9);
                    csel_x0_x9(8); // hi
                } else {
                    mov_imm64(9, (1ULL << (want.width - 1)) - 1);
                    cmp_r(0, 9);
                    csel_x0_x9(12); // gt
                    mov_imm64(9, (uint64_t)(-(1LL << (want.width - 1))));
                    cmp_r(0, 9);
                    csel_x0_x9(11); // lt
                }
            }
            if (want.kind == Kind::Int) extend_x0(want.width, want.uns);
            if (want.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
            return true;
        }
        if (have.kind == Kind::Str)
            return unsup("conversion from str to " + type_desc(want));
        if (want.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
        else if (want.kind == Kind::Int) extend_x0(want.width, want.uns);
        else if (want.kind == Kind::Char && have.kind != Kind::Char) {
            // int -> char: non-scalar becomes U+FFFD (x86_64).
            std::string l_bad = unique_label("char_bad");
            std::string l_ok = unique_label("char_ok");
            mov_imm64(9, 0xD800);
            alu_r(0xCB000000u, 1, 0, 9);         // sub x1, x0, x9
            mov_imm64(9, 0x7FF);
            cmp_r(1, 9);
            jcc_label(9, l_bad);                 // ls (surrogate)
            mov_imm64(9, 0x10FFFF);
            cmp_r(0, 9);
            jcc_label(9, l_ok);                  // ls (unsigned)
            e().label(l_bad);
            mov_imm64(0, 0xFFFD);
            e().label(l_ok);
        }
        return true;
    }

    bool FnGenArm::load_operand(const std::string& o, VType want) {
        VType have = operand_type(o);
        if (have.kind == Kind::Unsupported)
            return unsup("value of type '" + have.name + "'");
        if (!want.known()) want = have;
        if (!want.known())
            return unsup("value '" + o + "' whose type cannot be inferred");
        if (is_reg(o)) {
            std::string n = reg_name(o);
            auto cap_it = captures_.find(n);
            if (cap_it != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                load_slot(0, slot[env_param_]);       // x0 = env/box ptr
                load_ptr_off(0, 0, cap_it->second.first);
                if (have.kind == Kind::Float) w(0x9E670000u); // fmov d0, x0
                return convert(have, want);
            }
            auto git = cg.globals.find(n);
            bool is_global = git != cg.globals.end() && !slot.count(n);
            if (field_refs.count(n) && slot.count(n)) {
                load_slot(0, slot[n]);   // x0 = &field word
                load_ptr_off(0, 0, 0);   // x0 = field value
                if (have.kind == Kind::Float) w(0x9E670000u);
            } else if (have.kind == Kind::Float) {
                if (is_global) { load_sym(0, git->second.sym); w(0x9E670000u); }
                else if (slot.count(n)) load_slot_d(0, slot[n]);
                else return unsup("register '" + o + "' with no storage");
            } else {
                auto ar = alloc_regs_.find(n);
                if (ar != alloc_regs_.end()) mov_r(0, ar->second);
                else if (is_global) load_sym(0, git->second.sym);
                else if (slot.count(n)) load_slot(0, slot[n]);
                else return unsup("register '" + o + "' with no storage");
            }
        } else {
            Literal lit = parse_literal(o);
            if (!lit.is_literal)
                return unsup("operand '" + o + "' (not a register or known literal)");
            if (lit.type.kind == Kind::Str) {
                if (lit.s.find('\0') != std::string::npos)
                    return unsup("string literal containing an embedded NUL");
                std::string sym = e().intern_rodata(lit.s, true);
                lea_sym(0, sym);
                call_sym("xprt_str_new"); // x0 = XpStr*
                if (lit_depth_ > 0 && lit_temps_.size() < 16) {
                    int t = 64 + (int)lit_temps_.size();
                    stage_x0(t);
                    lit_temps_.push_back(t);
                }
                have = vt_simple(Kind::Str);
            } else if (lit.type.kind == Kind::Float) {
                double d = lit.f;
                if (lit.type.f32) d = (float)d;
                uint64_t bits; std::memcpy(&bits, &d, 8);
                mov_imm64(0, bits);
                w(0x9E670000u); // fmov d0, x0
                have = lit.type;
            } else {
                mov_imm64(0, (uint64_t)lit.i);
                if (!have.known()) have = lit.type;
            }
        }
        return convert(have, want);
    }

    bool FnGenArm::owned_kind(Kind k) { return k == Kind::Str || k == Kind::Closure; }

    // Copy a str/closure word in x0 into a fresh owned word:
    // str clones (result in x0), closure retains (same pointer).
    // Identical ownership model to x86_64 (see FnGen::copy_in_rax).
    void FnGenArm::copy_in_x0(Kind k) {
        if (k == Kind::Str) {
            call_sym("xprt_str_clone");
        } else {
            stage_x0(31);
            call_sym("xprt_closure_retain");
            load_slot(0, arg_temp(31));
        }
    }

    // ldr/str xD, [xBase, xIdx, lsl #3]
    void FnGenArm::load_indexed(int d, int base, int idx) {
        w(0xF8607800u | (idx << 16) | (base << 5) | d);
    }

    void FnGenArm::store_indexed(int base, int idx, int src) {
        w(0xF8207800u | (idx << 16) | (base << 5) | src);
    }

    void FnGenArm::release_x0(Kind k) {
        call_sym(k == Kind::Str ? "xprt_str_release" : "xprt_closure_release");
    }

    void FnGenArm::release_lit_temps() {
        for (int t : lit_temps_) {
            load_slot(0, arg_temp(t));
            release_x0(Kind::Str);
        }
        lit_temps_.clear();
    }

    void FnGenArm::free_handle_x0() { call_sym("xprt_vec_free"); }

    void FnGenArm::free_agg_x0(const std::string& type_name) {
        std::string desc = agg_descriptor(cg.mod, type_name);
        std::string sym = e().intern_rodata(desc, true);
        lea_sym(1, sym); // x1 = desc (x0 = value)
        call_sym("xprt_agg_free");
    }

    bool FnGenArm::clone_agg_x0(const std::string& type_name) {
        std::string desc = agg_descriptor(cg.mod, type_name);
        std::string sym = e().intern_rodata(desc, true);
        lea_sym(1, sym);
        call_sym("xprt_agg_clone"); // x0 = copy
        return true;
    }

    bool FnGenArm::copy_word_x0(VType t) {
        if (t.kind == Kind::Agg) return clone_agg_x0(t.name);
        if (owned_kind(t.kind)) copy_in_x0(t.kind);
        return true;
    }

    bool FnGenArm::slot_outside_capsule(const std::string& name) {
        if (capsule_slots_.empty()) return false;
        for (auto& frame : capsule_slots_)
            if (frame.count(name)) return false;
        return true;
    }

    void FnGenArm::heap_push_x0() {
        stage_x0(29);
        e().externs.insert("xprt_alloc_heap_push");
        call_sym("xprt_alloc_heap_push");
        load_slot(0, arg_temp(29));
    }

    void FnGenArm::heap_pop_x0() {
        stage_x0(29);
        e().externs.insert("xprt_alloc_heap_pop");
        call_sym("xprt_alloc_heap_pop");
        load_slot(0, arg_temp(29));
    }

    // Which aggregate slots this frame uniquely owns: identical
    // classification to x86_64 (see FnGen::classify_agg_slots).
    void FnGenArm::classify_agg_slots() {
        std::unordered_map<std::string, bool> all_owning;
        std::unordered_map<std::string, bool> all_handle;
        auto note_handle = [&](const std::string& name, bool handle) {
            if (name.empty()) return;
            auto it = all_handle.find(name);
            if (it == all_handle.end()) all_handle[name] = handle;
            else it->second = it->second && handle;
        };
        auto note = [&](const std::string& name, bool owning) {
            if (name.empty()) return;
            auto it = all_owning.find(name);
            if (it == all_owning.end()) all_owning[name] = owning;
            else it->second = it->second && owning;
        };
        for (size_t i = 0; i < fn.params.size(); i++) {
            if (sig.params[i].kind != Kind::Agg) continue;
            note(fn.params[i].name, fn.params[i].name != "self" &&
                 !(i < sig.param_ref.size() && sig.param_ref[i]));
        }
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) {
            if (!ins.dest.empty()) {
                bool owning = false;
                switch (ins.op) {
                    case IROpcode::Alloca:
                    case IROpcode::Spawn:
                    case IROpcode::CallClosure:
                        owning = true;
                        break;
                    case IROpcode::Call: case IROpcode::TailCall: {
                        auto it = cg.fns.find(ins.extra);
                        owning = it != cg.fns.end() && it->second.fn &&
                                 !it->second.fn->blocks.empty();
                        // An extern forge return is a fresh block
                        // this backend allocates and unpacks into
                        // (struct-by-value FFI): uniquely owned.
                        if (it != cg.fns.end() && it->second.fn &&
                            it->second.fn->is_extern &&
                            it->second.ret.kind == Kind::Agg)
                            owning = true;
                        // pop/remove_at transfer the element out of
                        // the container: this slot is its unique
                        // owner now (every escape copies/retains).
                        // get/first/last alias a live element and
                        // stay non-owning.
                        if (ins.extra == "$coll:pop" ||
                            ins.extra == "$collptr:pop" ||
                            ins.extra == "$coll:remove_at" ||
                            ins.extra == "$collptr:remove_at")
                            owning = true;
                        break;
                    }
                    default: break;
                }
                note(reg_name(ins.dest), owning);
                note_handle(reg_name(ins.dest),
                    ins.op == IROpcode::Call &&
                    (ins.extra == "$coll:keys" || ins.extra == "$coll:values" ||
                     ins.extra == "$coll:to_vec" || ins.extra == "$collptr:keys" ||
                     ins.extra == "$collptr:values" || ins.extra == "$collptr:to_vec"));
            }
            if (ins.op == IROpcode::EnumMatch &&
                ins.operands.size() >= 2 && !ins.operands[1].empty())
                note(reg_name(ins.operands[1]), true);
            if (ins.op == IROpcode::Store && ins.operands.size() == 2 &&
                is_reg(ins.operands[1])) {
                bool compound = ins.extra == "+=" || ins.extra == "-=" ||
                    ins.extra == "*=" || ins.extra == "/=" ||
                    ins.extra == "%=" || ins.extra == "&=" ||
                    ins.extra == "|=" || ins.extra == "^=" ||
                    ins.extra == "<<=" || ins.extra == ">>=";
                note(reg_name(ins.operands[1]), !compound);
                note_handle(reg_name(ins.operands[1]), false);
            }
        }
        for (auto& [name, owning] : all_owning) {
            if (!owning || !slot.count(name) || captures_.count(name))
                continue;
            auto it = reg_type.find(name);
            if (it != reg_type.end() && it->second.kind == Kind::Agg)
                agg_owned_slots.insert(name);
        }
        for (auto& [name, handle] : all_handle) {
            if (!handle || !slot.count(name) || captures_.count(name))
                continue;
            auto it = reg_type.find(name);
            if (it != reg_type.end() && it->second.kind == Kind::Agg &&
                !agg_owned_slots.count(name))
                agg_handle_slots.insert(name);
        }
        // Move-elision candidates (identical to x86_64).
        {
            std::unordered_map<std::string, int> uses, defs;
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
                for (auto& o : ins.operands)
                    if (is_reg(o)) uses[reg_name(o)]++;
            for (int bi = 0; bi < (int)fn.blocks.size(); bi++)
                for (int ii = 0; ii < (int)fn.blocks[bi].instrs.size(); ii++) {
                    const auto& ins = fn.blocks[bi].instrs[ii];
                    if (ins.dest.empty() || !is_reg(ins.dest)) continue;
                    std::string n = reg_name(ins.dest);
                    defs[n]++;
                    bool fresh = false;
                    switch (ins.op) {
                        case IROpcode::Alloca:
                        case IROpcode::Spawn:
                        case IROpcode::CallClosure:
                            fresh = true;
                            break;
                        case IROpcode::Call: case IROpcode::TailCall: {
                            auto it = cg.fns.find(ins.extra);
                            fresh = it != cg.fns.end() && it->second.fn &&
                                    !it->second.fn->blocks.empty();
                            if (it != cg.fns.end() && it->second.fn &&
                                it->second.fn->is_extern &&
                                it->second.ret.kind == Kind::Agg)
                                fresh = true;
                            if (ins.extra == "$coll:pop" ||
                                ins.extra == "$collptr:pop" ||
                                ins.extra == "$coll:remove_at" ||
                                ins.extra == "$collptr:remove_at")
                                fresh = true;
                            break;
                        }
                        default: break;
                    }
                    if (fresh) move_def_at_[n] = {bi, ii};
                    else move_def_at_.erase(n);
                }
            for (auto& [n, at] : move_def_at_) {
                (void)at;
                if (defs[n] != 1 || uses[n] != 1) continue;
                if (!slot.count(n) || captures_.count(n) ||
                    field_refs.count(n) || cg.globals.count(n))
                    continue;
                auto it = reg_type.find(n);
                if (it == reg_type.end() || it->second.kind != Kind::Agg)
                    continue;
                move_eligible_.insert(n);
            }
        }
    }

    void FnGenArm::release_all_owned_slots() {
        for (auto& [n, off] : slot) {
            auto it = reg_type.find(n);
            if (it == reg_type.end()) continue;
            if (captures_.count(n)) continue;
            if (field_refs.count(n)) continue;
            if (owned_kind(it->second.kind)) {
                load_slot(0, off);
                release_x0(it->second.kind);
            } else if (it->second.kind == Kind::Agg &&
                       agg_owned_slots.count(n)) {
                load_slot(0, off);
                free_agg_x0(it->second.name);
            } else if (it->second.kind == Kind::Agg &&
                       agg_handle_slots.count(n)) {
                load_slot(0, off);
                free_handle_x0();
            } else continue;
            store_slot(off, 31); // xzr
        }
    }

    // Store x0/d0 (converted to t) into dest register/global.
    // plain=true: word as-is, no copy-in/release (append path).
    bool FnGenArm::store_dest(const std::string& dest, VType t, bool plain,
                    bool fresh) {
        std::string n = reg_name(dest);
        if (field_refs.count(n) && slot.count(n)) {
            // Displaced field value freed/released (see x86_64).
            if (!plain && !fresh && owned_kind(t.kind)) copy_in_x0(t.kind);
            if (t.kind == Kind::Float) w(0x9E660000u); // fmov x0, d0
            if (!plain && (owned_kind(t.kind) || t.kind == Kind::Agg)) {
                stage_x0(31);
                load_slot(0, slot[n]);          // x0 = &field
                load_ptr_off(0, 0, 0);          // x0 = old value
                if (t.kind == Kind::Agg) free_agg_x0(t.name);
                else release_x0(t.kind);
                load_slot(0, arg_temp(31));
            }
            mov_r(1, 0);                        // x1 = value
            load_slot(0, slot[n]);              // x0 = &field
            store_ptr_off(0, 0, 1);
            return true;
        }
        if (!plain && owned_kind(t.kind)) {
            if (!fresh) {
            // Copy in first, then release displaced (see x86_64).
            copy_in_x0(t.kind);
            }
            stage_x0(31);
            auto cap0 = captures_.find(n);
            if (cap0 != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                load_slot(0, slot[env_param_]);
                load_ptr_off(0, 0, cap0->second.first);
                release_x0(t.kind);
            } else {
                auto git0 = cg.globals.find(n);
                if (git0 != cg.globals.end() && !slot.count(n)) {
                    load_sym(0, git0->second.sym);
                    release_x0(t.kind);
                } else if (slot.count(n)) {
                    load_slot(0, slot[n]);
                    release_x0(t.kind);
                }
            }
            load_slot(0, arg_temp(31));
        }
        if (!plain && t.kind == Kind::Agg) {
            // Displaced aggregate freed (see x86_64 store_dest).
            auto cap0 = captures_.find(n);
            auto git0 = cg.globals.find(n);
            bool owned_slot = agg_owned_slots.count(n) && slot.count(n) &&
                              !captures_.count(n) && !field_refs.count(n);
            bool handle_slot = agg_handle_slots.count(n) && slot.count(n) &&
                               !captures_.count(n) && !field_refs.count(n);
            if (owned_slot || handle_slot || cap0 != captures_.end() ||
                (git0 != cg.globals.end() && !slot.count(n))) {
                stage_x0(31);
                if (cap0 != captures_.end()) {
                    if (env_param_.empty() || !slot.count(env_param_))
                        return unsup("closure capture '" + n +
                                     "' without an environment");
                    load_slot(0, slot[env_param_]);
                    load_ptr_off(0, 0, cap0->second.first);
                } else if (owned_slot || handle_slot) {
                    load_slot(0, slot[n]);
                } else {
                    load_sym(0, git0->second.sym);
                }
                if (handle_slot && !owned_slot && cap0 == captures_.end())
                    free_handle_x0();
                else
                    free_agg_x0(t.name);
                load_slot(0, arg_temp(31));
            }
        }
        auto cap_it = captures_.find(n);
        if (cap_it != captures_.end()) {
            if (env_param_.empty() || !slot.count(env_param_))
                return unsup("closure capture '" + n + "' without an environment");
            if (t.kind == Kind::Float) w(0x9E660000u);
            mov_r(1, 0);
            load_slot(0, slot[env_param_]);
            store_ptr_off(0, cap_it->second.first, 1);
            return true;
        }
        auto git = cg.globals.find(n);
        if (git != cg.globals.end() && !slot.count(n)) {
            if (t.kind == Kind::Float) w(0x9E660000u);
            store_sym(git->second.sym, 0);
            return true;
        }
        auto sit = slot.find(n);
        if (sit == slot.end()) return unsup("register '" + dest + "' with no storage");
        if (t.kind == Kind::Float) store_slot_d(sit->second, 0);
        else {
            store_slot(sit->second, 0);
            auto ar = alloc_regs_.find(n);
            if (ar != alloc_regs_.end()) mov_r(ar->second, 0);
        }
        return true;
    }

    // Call with args staged in arg temps 0..n-1 (types given);
    // indirect_temp >= 0 calls through the fn pointer staged there.
    bool FnGenArm::call_staged(const std::string& sym, const std::vector<VType>& arg_types,
                     int indirect_temp,
                     const std::vector<bool>& force_stack) {
        int n_int = 0, n_float = 0, stack_bytes = 0;
        struct Place { bool is_float; int reg; int stack_off; };
        std::vector<Place> places;
        for (size_t ai = 0; ai < arg_types.size(); ai++) {
            auto& t = arg_types[ai];
            if (ai < force_stack.size() && force_stack[ai]) {
                places.push_back({t.kind == Kind::Float, -1, stack_bytes});
                stack_bytes += 8;
            } else if (t.kind == Kind::Float) {
                if (n_float < 8) places.push_back({true, n_float++, -1});
                else { places.push_back({true, -1, stack_bytes}); stack_bytes += 8; }
            } else {
                if (n_int < 8) places.push_back({false, n_int++, -1});
                else { places.push_back({false, -1, stack_bytes}); stack_bytes += 8; }
            }
        }
        int stack_alloc = (stack_bytes + 15) / 16 * 16;
        if (stack_alloc) add_imm(31, 31, -stack_alloc); // sub sp, sp, #n
        for (size_t i = 0; i < arg_types.size(); i++) {
            auto& pl = places[i];
            if (pl.stack_off >= 0) {
                load_slot(9, arg_temp((int)i));
                w(0xF9000000u | ((pl.stack_off / 8) << 10) | (31 << 5) | 9);
            } else if (pl.is_float) {
                load_slot_d(pl.reg, arg_temp((int)i));
            } else {
                load_slot(pl.reg, arg_temp((int)i));
            }
        }
        if (indirect_temp >= 0) {
            load_slot(9, arg_temp(indirect_temp));
            w(0xD63F0000u | (9 << 5)); // blr x9
        } else {
            call_sym(sym);
        }
        if (stack_alloc) add_imm(31, 31, stack_alloc);
        return true;
    }

    bool FnGenArm::emit_call(const std::string& sym,
                   const std::vector<std::pair<std::string, VType>>& args) {
        if ((int)args.size() > 24) return unsup("call with more than 24 arguments");
        for (size_t i = 0; i < args.size(); i++) {
            if (!load_operand(args[i].first, args[i].second)) return false;
            if (args[i].second.kind == Kind::Float) stage_d0((int)i);
            else stage_x0((int)i);
        }
        std::vector<VType> ts;
        for (auto& a : args) ts.push_back(a.second);
        return call_staged(sym, ts);
    }

    bool FnGenArm::stage_ref_arg(const std::string& o, VType pt, int i) {
        if (is_reg(o)) {
            std::string n = reg_name(o);
            auto cap_it = captures_.find(n);
            if (cap_it != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                load_slot(0, slot[env_param_]);
                if (cap_it->second.first) add_imm(0, 0, cap_it->second.first);
                stage_x0(i);
                return true;
            }
            if (field_refs.count(n) && slot.count(n)) {
                load_slot(0, slot[n]);
                stage_x0(i);
                return true;
            }
            auto git = cg.globals.find(n);
            if (git != cg.globals.end() && !slot.count(n)) {
                lea_sym(0, git->second.sym);
                stage_x0(i);
                return true;
            }
            if (slot.count(n)) {
                add_imm(0, 29, slot[n]);
                stage_x0(i);
                return true;
            }
            return unsup("ref/mut_ref argument '" + o + "' with no storage");
        }
        if (!load_operand(o, pt)) return false;
        if (pt.kind == Kind::Float) stage_d0(32 + i);
        else stage_x0(32 + i);
        add_imm(0, 29, arg_temp(32 + i));
        stage_x0(i);
        return true;
    }

    bool FnGenArm::emit() {
        infer_types();
        allocate_slots();
        classify_agg_slots();
        compute_regalloc();
        std::string sym = mangle(fn.name);
        size_t start = e().pos();
        e().label(".Lfn_" + sym);
        w(0xA9BF7BFDu);            // stp x29, x30, [sp, #-16]!
        w(0x910003FDu);            // mov x29, sp
        if (frame_size > 16) add_imm(31, 31, -(frame_size - 16));
        for (size_t i = 0; i < alloc_save_regs_.size(); i++)
            store_slot(arg_temp(80 + (int)i), alloc_save_regs_[i]);
        // Zero the slots that need it via xzr (see x86_64):
        // x0 still holds the first argument (or main's argc),
        // stored into its slot below.
        {
            std::unordered_set<std::string> must_zero;
            for (auto& [n, t] : reg_type)
                if (owned_kind(t.kind) ||
                    (t.kind == Kind::Agg && (agg_owned_slots.count(n) || agg_handle_slots.count(n))))
                    must_zero.insert(n);
            auto need = slots_needing_zero(fn, must_zero);
            for (auto& [n, off] : slot)
                if (need.count(n)) store_slot(off, 31);
        }
        if (fn.name == "main") {
            store_slot(arg_temp(0), 0);
            store_slot(arg_temp(1), 1);
            if (!call_staged("xprt_args_init", {vt_int(32), vt_int(64)}))
                return false;
            for (auto& [gsym, tname] : cg.agg_globals) {
                mov_imm64(0, 0);
                if (!clone_agg_x0(tname)) return false; // empty shape
                store_sym(gsym, 0);
            }
            for (auto& [gsym, text] : cg.str_globals) {
                std::string rsym = e().intern_rodata(text, true);
                lea_sym(0, rsym);
                call_sym("xprt_str_new");
                store_sym(gsym, 0);
            }
        } else {
            int n_int = 0, n_float = 0, stack_off = 16; // [x29+16] first stack arg
            for (size_t i = 0; i < fn.params.size(); i++) {
                VType t = sig.params[i];
                if (t.kind == Kind::Unsupported)
                    return unsup("parameter '" + fn.params[i].name +
                                 "' of type '" + t.name + "'");
                bool is_ref = i < sig.param_ref.size() && sig.param_ref[i];
                int32_t off = slot[fn.params[i].name];
                if (t.kind == Kind::Float && !is_ref) {
                    if (n_float < 8) store_slot_d(off, n_float++);
                    else {
                        add_imm(16, 29, stack_off); stack_off += 8;
                        w(0xF9400000u | (16 << 5) | 9);
                        store_slot(off, 9);
                    }
                } else {
                    if (n_int < 8) store_slot(off, n_int++);
                    else {
                        add_imm(16, 29, stack_off); stack_off += 8;
                        w(0xF9400000u | (16 << 5) | 9);
                        store_slot(off, 9);
                    }
                }
            }
            for (size_t i = 0; i < fn.params.size(); i++) {
                if (!owned_kind(sig.params[i].kind)) continue;
                if (i < sig.param_ref.size() && sig.param_ref[i]) continue;
                load_slot(0, slot[fn.params[i].name]);
                copy_in_x0(sig.params[i].kind);
                store_slot(slot[fn.params[i].name], 0);
            }
            // Aggregate parameters are copies (value semantics),
            // except implicit self and ref/mut_ref parameters,
            // whose mutation must reach the caller.
            for (size_t i = 0; i < fn.params.size(); i++) {
                VType t = sig.params[i];
                if (t.kind != Kind::Agg) continue;
                if (fn.params[i].name == "self") continue;
                if (i < sig.param_ref.size() && sig.param_ref[i]) continue;
                load_slot(0, slot[fn.params[i].name]);
                if (!clone_agg_x0(t.name)) return false;
                store_slot(slot[fn.params[i].name], 0);
            }
        }
        for (auto& prm : fn.params) {
            auto ar = alloc_regs_.find(prm.name);
            if (ar != alloc_regs_.end())
                load_slot(ar->second, slot[prm.name]);
        }
        {
            // Compare+branch fusion (identical to x86_64).
            std::unordered_map<std::string, int> uses;
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
                for (auto& o : ins.operands)
                    if (is_reg(o)) uses[reg_name(o)]++;
            for (size_t bi = 0; bi < fn.blocks.size(); bi++) {
                const auto& blk = fn.blocks[bi];
                cur_block_ = (int)bi;
                e().label(".L" + sym + "_" + blk.label);
                for (size_t ii = 0; ii < blk.instrs.size(); ii++) {
                    cur_instr_ = (int)ii;
                    const auto& ins = blk.instrs[ii];
                    bool is_cmp = ins.op == IROpcode::Eq ||
                        ins.op == IROpcode::Ne || ins.op == IROpcode::Lt ||
                        ins.op == IROpcode::Le || ins.op == IROpcode::Gt ||
                        ins.op == IROpcode::Ge;
                    if (is_cmp && ii + 1 < blk.instrs.size() &&
                        blk.instrs[ii + 1].op == IROpcode::BrCond &&
                        blk.instrs[ii + 1].operands.size() == 3 &&
                        blk.instrs[ii + 1].operands[0] == ins.dest &&
                        uses[reg_name(ins.dest)] == 1) {
                        if (emit_compare_branch(ins, blk.instrs[ii + 1],
                                                sym)) {
                            if (!err.empty()) return false;
                            ii++;
                            continue;
                        }
                    }
                    if (!emit_instr(ins)) return false;
                }
            }
        }
        e().defined.push_back({sym, 1, start, e().pos() - start, true});
        return true;
    }

    // Compare + conditional branch fused (integer operands only;
    // identical contract to x86_64).
    bool FnGenArm::emit_compare_branch(const IRInstr& ins, const IRInstr& br,
                             const std::string& sym) {
        if (ins.operands.size() != 2) return false;
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        auto int_like = [](VType t) {
            return t.kind == Kind::Int || t.kind == Kind::Bool ||
                   t.kind == Kind::Char;
        };
        if (!int_like(a) && !int_like(b)) return false;
        if (a.kind == Kind::Float || b.kind == Kind::Float ||
            a.kind == Kind::Str || b.kind == Kind::Str ||
            a.kind == Kind::Agg || b.kind == Kind::Agg)
            return false;
        VType it = a.kind == Kind::Int ? a : b.kind == Kind::Int ? b
                                                                : vt_int(64);
        Literal rb = parse_literal(ins.operands[1]);
        if (!load_operand(ins.operands[0], it)) return true;
        if (rb.is_literal && rb.type.kind == Kind::Int) {
            mov_imm64(1, (uint64_t)rb.i);
        } else {
            mov_r(3, 0);                   // x3 = lhs
            if (!load_operand(ins.operands[1], it)) return true;
            mov_r(1, 0);                   // x1 = rhs
            mov_r(0, 3);
        }
        cmp_r(0, 1);
        int cond;
        if (it.uns) {
            cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                 : ins.op == IROpcode::Lt ? 3 : ins.op == IROpcode::Le ? 9
                 : ins.op == IROpcode::Gt ? 8 : 2;
        } else {
            cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                 : ins.op == IROpcode::Lt ? 11 : ins.op == IROpcode::Le ? 13
                 : ins.op == IROpcode::Gt ? 12 : 10;
        }
        jcc_label(cond, ".L" + sym + "_" + br.operands[1]);
        jmp_label(".L" + sym + "_" + br.operands[2]);
        return true;
    }

    void FnGenArm::epilogue() {
        for (size_t i = 0; i < alloc_save_regs_.size(); i++)
            load_slot(alloc_save_regs_[i], arg_temp(80 + (int)i));
        if (frame_size > 16) add_imm(31, 31, frame_size - 16);
        w(0xA8C17BFDu); // ldp x29, x30, [sp], #16
        w(0xD65F03C0u); // ret
    }

    bool FnGenArm::emit_instr(const IRInstr& ins) {
        lit_temps_.clear();
        lit_depth_++;
        bool ok = emit_instr_inner(ins);
        lit_depth_--;
        // Capsule arena: a str/agg/closure temporary produced
        // inside a capsule holds an arena pointer; record its
        // slot so capsule exit nulls it before bulk release
        // (otherwise the frame-exit release frees arena memory).
        if (ok && !capsule_slots_.empty() && !ins.dest.empty()) {
            auto it = reg_type.find(reg_name(ins.dest));
            if (it != reg_type.end() &&
                (it->second.kind == Kind::Str ||
                 it->second.kind == Kind::Agg ||
                 it->second.kind == Kind::Closure)) {
                capsule_slots_.back().insert(reg_name(ins.dest));
                if (it->second.kind == Kind::Closure &&
                    (ins.op == IROpcode::MakeClosure ||
                     ins.op == IROpcode::Call ||
                     ins.op == IROpcode::TailCall ||
                     ins.op == IROpcode::CallClosure))
                    capsule_closure_owned_.back().insert(
                        reg_name(ins.dest));
            }
        }
        if (ok && ins.op != IROpcode::Ret) release_lit_temps();
        else lit_temps_.clear();
        return ok;
    }

    bool FnGenArm::emit_instr_inner(const IRInstr& ins) {
        switch (ins.op) {
            case IROpcode::Nop:
                if (ins.extra == "unknown_stmt")
                    return unsup("statement the IR lowering could not represent (unknown_stmt)");
                return true;
            case IROpcode::Alloca: {
                VType t = operand_type(ins.dest);
                if (t.kind == Kind::Unsupported) return unsup(t.name);
                std::string n = reg_name(ins.dest);
                if (!capsule_slots_.empty()) capsule_slots_.back().insert(n);
                if (owned_kind(t.kind) && slot.count(n) && !captures_.count(n)) {
                    load_slot(0, slot[n]);
                    release_x0(t.kind);
                }
                if (ins.extra.rfind("struct:", 0) != 0 &&
                    t.kind == Kind::Agg && agg_owned_slots.count(n) &&
                    slot.count(n) && !captures_.count(n)) {
                    load_slot(0, slot[n]);
                    free_agg_x0(t.name);
                    store_slot(slot[n], 31);
                }
                if (ins.extra.rfind("struct:", 0) == 0 && t.kind == Kind::Agg) {
                    AggLayout L = agg_layout(cg.mod, t.name);
                    if (L.kind == "Vec") {
                        call_sym("xprt_vec_new");
                    } else if (L.kind == "Map" || L.kind == "Set") {
                        bool is_map = L.kind == "Map";
                        std::string key_t = L.args.empty() ? "int" : L.args[0];
                        VType kt = type_from_name(key_t);
                        if (kt.kind == Kind::Agg) {
                            std::string rsym = e().intern_rodata(
                                key_descriptor(cg.mod, key_t), true);
                            lea_sym(0, rsym);
                            call_sym(is_map ? "xprt_hmap_new_blob_desc"
                                            : "xprt_hset_new_blob_desc");
                        } else {
                            mov_imm64(0, kt.kind == Kind::Str ? 1 : 0);
                            call_sym(is_map ? "xprt_hmap_new" : "xprt_hset_new");
                        }
                    } else {
                        mov_imm64(0, (uint64_t)(agg_block_words(cg.mod, t.name) * 8));
                        call_sym("xprt_env_alloc");
                    }
                    return store_dest(ins.dest, t);
                }
                mov_imm64(0, 0);
                return store_dest(ins.dest, vt_int(64));
            }
            case IROpcode::Load: {
                if (ins.operands.size() != 1) return unsup("load with bad operands");
                VType t = operand_type(ins.dest);
                if (!t.known()) t = vt_int(64);
                VType ot = operand_type(ins.operands[0]);
                // Self snapshot: see the x86_64 emitter.
                if (ins.ty.empty() && ot.kind == Kind::Agg) {
                    if (!load_operand(ins.operands[0], ot)) return false;
                    return store_dest(ins.dest, ot);
                }
                VType want = (ot.kind == Kind::Agg || ot.kind == Kind::Ptr ||
                              ot.kind == Kind::Str || ot.kind == Kind::Closure)
                                 ? ot : vt_int(64);
                if (!load_operand(ins.operands[0], want)) return false;
                load_ptr_off(0, 0, 0);
                if (t.kind == Kind::Float) w(0x9E670000u);
                else if (t.kind == Kind::Int) extend_x0(t.width, t.uns);
                return store_dest(ins.dest, t);
            }
            case IROpcode::AddrOf: {
                if (ins.operands.size() != 1 || !is_reg(ins.operands[0]))
                    return unsup("address-of a non-variable");
                std::string n = reg_name(ins.operands[0]);
                // Aggregate receiver first (see x86_64 AddrOf):
                // a ref aggregate parameter dereferences to the
                // aggregate pointer; the slot address is not self.
                VType ot = operand_type(ins.operands[0]);
                if (ot.kind == Kind::Agg) {
                    if (!load_operand(ins.operands[0], ot)) return false;
                    return store_dest(ins.dest, ot);
                }
                if (ref_params_.count(n) && slot.count(n)) {
                    load_slot(0, slot[n]);
                    return store_dest(ins.dest, vt_int(64));
                }
                auto cap_it = captures_.find(n);
                if (cap_it != captures_.end()) {
                    if (env_param_.empty() || !slot.count(env_param_))
                        return unsup("closure capture '" + n + "' without an environment");
                    load_slot(0, slot[env_param_]);
                    if (cap_it->second.first) add_imm(0, 0, cap_it->second.first);
                    return store_dest(ins.dest, vt_int(64));
                }
                auto git = cg.globals.find(n);
                if (git != cg.globals.end() && !slot.count(n))
                    lea_sym(0, git->second.sym);
                else if (slot.count(n)) add_imm(0, 29, slot[n]);
                else return unsup("address-of unknown register '" + ins.operands[0] + "'");
                return store_dest(ins.dest, vt_int(64));
            }
            case IROpcode::Store: return emit_store(ins);
            case IROpcode::Br:
                jmp_label(".L" + mangle(fn.name) + "_" + ins.operands[0]);
                return true;
            case IROpcode::BrCond: {
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                cmp_imm0(0);
                jcc_label(1, ".L" + mangle(fn.name) + "_" + ins.operands[1]); // ne
                jmp_label(".L" + mangle(fn.name) + "_" + ins.operands[2]);
                return true;
            }
            case IROpcode::Ret: return emit_ret(ins);
            case IROpcode::Beam: return emit_beam(ins);
            case IROpcode::CapsuleEnter:
                capsule_slots_.emplace_back();
                capsule_closure_owned_.emplace_back();
                return emit_call("xprt_capsule_enter", {});
            case IROpcode::CapsuleExit: {
                if (!capsule_slots_.empty()) {
                    for (auto& n : capsule_slots_.back()) {
                        if (!slot.count(n) || captures_.count(n)) continue;
                        if (capsule_closure_owned_.back()
                                .count(n)) {
                            load_slot(0, slot[n]);
                            release_x0(Kind::Closure);
                        }
                        store_slot(slot[n], 31); // xzr
                    }
                    if (!ins.extra.empty()) {
                        capsule_slots_.pop_back();
                        capsule_closure_owned_.pop_back();
                    }
                }
                return emit_call("xprt_capsule_exit", {});
            }
            case IROpcode::Call: case IROpcode::TailCall:
                return emit_call_instr(ins);
            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod:
                return emit_arith(ins);
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
                return emit_compare(ins);
            case IROpcode::And: case IROpcode::Or: {
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                stage_x0(0);
                if (!load_operand(ins.operands[1], vt_simple(Kind::Bool))) return false;
                load_slot(1, arg_temp(0));
                alu_r(ins.op == IROpcode::And ? 0x8A000000u : 0xAA000000u, 0, 0, 1);
                return store_dest(ins.dest, vt_simple(Kind::Bool));
            }
            case IROpcode::Not: {
                if (ins.extra == "bitwise") {
                    VType t = operand_type(ins.dest);
                    if (!t.known()) t = vt_int(64);
                    if (!ins.ty.empty()) t = type_from_name(ins.ty);
                    if (!load_operand(ins.operands[0], t)) return false;
                    w(0xAA2003E0u); // mvn x0, x0
                    if (t.kind == Kind::Int) extend_x0(t.width, t.uns);
                    return store_dest(ins.dest, t);
                }
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                mov_imm64(1, 1);
                alu_r(0xCA000000u, 0, 0, 1); // eor x0, x0, x1
                return store_dest(ins.dest, vt_simple(Kind::Bool));
            }
            case IROpcode::Chronos:
                return emit_call("xprt_chronos", {{ins.operands[0], vt_int(64)}});
            case IROpcode::Bypass: case IROpcode::Proc: case IROpcode::Env: {
                std::string sym = ins.op == IROpcode::Bypass ? "xprt_bypass"
                                : ins.op == IROpcode::Proc ? "xprt_proc" : "xprt_env_get";
                if (ins.op == IROpcode::Env) {
                    std::string rsym = e().intern_rodata(ins.extra, true);
                    lea_sym(0, rsym);
                    call_sym(sym);
                } else {
                    if (!load_operand(ins.operands[0], vt_simple(Kind::Str))) return false;
                    stage_x0(0);
                    if (!call_staged("xprt_str_cstr", {vt_simple(Kind::Str)})) return false;
                    stage_x0(0);
                    if (!call_staged(sym, {vt_int(64)})) return false;
                }
                if (!ins.dest.empty())
                    return store_dest(ins.dest, vt_simple(Kind::Str));
                return true;
            }
            case IROpcode::Unreachable:
                w(0xD4200020u); // brk #1
                return true;
            case IROpcode::Spawn: return emit_spawn(ins);
            case IROpcode::GEP: case IROpcode::GEPAddr:
                return emit_gep(ins);
            case IROpcode::EnumMatch: return emit_enum_match(ins);
            case IROpcode::MakeClosure: return emit_make_closure(ins);
            case IROpcode::CallClosure: return emit_call_closure(ins);
            case IROpcode::Phi:
                return unsup("phi node (not produced by current IR lowering)");
            case IROpcode::Emit: case IROpcode::Absorb:
                return emit_event(ins);
            case IROpcode::Quantum: case IROpcode::Await: case IROpcode::Yield:
                return unsup("async/quantum construct '" + ir_opcode_name(ins.op) + "'");
            case IROpcode::Trunc: case IROpcode::ZExt: case IROpcode::SExt:
            case IROpcode::FPToI: case IROpcode::IToFP: case IROpcode::Bitcast:
                return unsup("conversion opcode '" + ir_opcode_name(ins.op) + "'");
            default:
                return unsup("opcode '" + ir_opcode_name(ins.op) + "'");
        }
    }

// emit/absorb: see the x86_64 emitter — synchronous xprt
    // event-bus dispatch, registration order.
    bool FnGenArm::emit_event(const IRInstr& ins) {
        if (ins.operands.empty())
            return unsup("event emit/absorb with no event name");
        Literal ev = parse_literal(ins.operands[0]);
        if (!ev.is_literal || ev.type.kind != Kind::Str)
            return unsup("event emit/absorb with a non-literal event name");
        std::string sym = e().intern_rodata(ev.s, true);
        lea_sym(0, sym);                     // x0 = event name
        if (ins.op == IROpcode::Absorb) {
            if (!cg.fns.count(ins.extra))
                return unsup("absorb handler '" + ins.extra + "' not found");
            lea_sym(1, mangle(ins.extra));   // x1 = handler
            call_sym("xprt_absorb");
        } else {
            std::string empty = e().intern_rodata("", true);
            lea_sym(1, empty);               // x1 = data ("")
            call_sym("xprt_emit");
        }
        return true;
    }

} // namespace detail
} // namespace xphage::codegen_lysogen
