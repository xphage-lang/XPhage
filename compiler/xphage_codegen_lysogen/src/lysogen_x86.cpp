// xphage_codegen_lysogen — x86_64 function generation (split from lysogen_codegen.cpp, structural refactor 2026-12-22)
#include "lysogen_detail.hpp"

namespace xphage::codegen_lysogen {
namespace detail {

    bool FnGen::move_eligible(const std::string& operand) {
        if (!is_reg(operand)) return false;
        std::string n = reg_name(operand);
        auto it = move_def_at_.find(n);
        return move_eligible_.count(n) && it != move_def_at_.end() &&
               it->second.first == cur_block_ &&
               it->second.second < cur_instr_;
    }

    void FnGen::consume_move(const std::string& operand) {
        std::string n = reg_name(operand);
        if (slot.count(n)) {
            e().mov_imm32(0, 0);
            e().store_slot(slot[n], 0);
        }
    }

    FnGen::FnGen(Codegen& c, const IRFunction& f, const FnSig& s) : cg(c), fn(f), sig(s) {}

    void FnGen::compute_regalloc() {
        if (std::getenv("XPHAGE_NO_REGALLOC")) return;
        static const int kHwRegs[] = {3, 12, 13, 14, 15};
        auto candidates = regalloc_candidates(
            cg, fn, reg_type, slot, field_refs, captures_,
            ref_params_, env_param_);
        auto alloc = linear_scan_allocate(fn, candidates, 5);
        std::set<int> used;
        for (auto& [n, r] : alloc) {
            alloc_regs_[n] = kHwRegs[r];
            used.insert(kHwRegs[r]);
        }
        alloc_save_regs_.assign(used.begin(), used.end());
        // Save area below the 80 arg temps.
        if (!alloc_save_regs_.empty())
            frame_size += (int32_t)(
                (alloc_save_regs_.size() * 8 + 15) / 16 * 16);
    }

    Emitter& FnGen::e() { return cg.e; }

    bool FnGen::fail(const std::string& m) { if (err.empty()) err = m; return false; }

    bool FnGen::unsup(const std::string& what) { return fail(cg.unsupported(fn.name, what)); }

    VType FnGen::operand_type(const std::string& o) {
        if (is_reg(o)) {
            auto it = reg_type.find(reg_name(o));
            if (it != reg_type.end()) return it->second;
            auto git = cg.globals.find(reg_name(o));
            if (git != cg.globals.end()) return git->second.type;
            return VType{};
        }
        return parse_literal(o).type;
    }

    void FnGen::note_type(const std::string& dest, VType t) {
        if (dest.empty() || !t.known()) return;
        std::string n = reg_name(dest);
        auto it = reg_type.find(n);
        if (it == reg_type.end() || !it->second.known()) reg_type[n] = t;
    }

    // Fixed-point type inference for registers in this function.
    void FnGen::infer_types() {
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
                captures_[caps[i].first] = {(int32_t)(8 * i), ct}; // env = box+16
                reg_type[caps[i].first] = ct;
            }
        }
        for (auto& [name, gi] : cg.globals) reg_type[name] = gi.type;
        // Field references are known before emission: a Ret in an
        // early-layout block can execute after a GEP in a later-
        // layout block (loop back edge), and release_all_owned_
        // slots must already know that slot holds an address,
        // not a str/aggregate value (it released a forge block
        // as a str in jsonx_parse_string).
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
            if ((ins.op == IROpcode::GEP || ins.op == IROpcode::GEPAddr) &&
                !ins.dest.empty())
                field_refs.insert(reg_name(ins.dest));
        for (int pass = 0; pass < 6; pass++) {
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) infer_instr(ins);
        }
    }

    void FnGen::infer_instr(const IRInstr& ins) {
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
                    // compound assign keeps dest type; plain store may define it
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
            case IROpcode::Call: case IROpcode::TailCall: {
                note_type(ins.dest, call_ret_type(ins));
                break;
            }
            case IROpcode::Load:
                // A raw-pointer deref carries its pointee type in
                // ins.ty; other loads (self snapshot) keep the
                // operand's type.
                if (!ins.ty.empty()) note_type(ins.dest, type_from_name(ins.ty));
                else if (!ins.operands.empty()) note_type(ins.dest, operand_type(ins.operands[0]));
                break;
            case IROpcode::AddrOf:
                // Address of a plain variable: one word (the slot
                // address), the FFI out-parameter shape.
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
                // payload binding register type from the enum decl
                if (ins.operands.size() >= 3 && !ins.operands[1].empty()) {
                    size_t dot = ins.extra.rfind('.');
                    if (dot != std::string::npos) {
                        AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, dot));
                        std::string var = ins.extra.substr(dot + 1);
                        long idx = std::strtol(ins.operands[2].c_str(), nullptr, 10);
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
                // extra = "<lifted>\n<fn type>\n<captures>"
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

    VType FnGen::call_ret_type(const IRInstr& ins) {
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

    bool FnGen::allocate_slots() {
        std::set<std::string> names;
        for (auto& p : fn.params) names.insert(p.name);
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) {
            if (!ins.dest.empty() && !cg.globals.count(reg_name(ins.dest)))
                names.insert(reg_name(ins.dest));
            // EnumMatch payload binding is a definition too.
            if (ins.op == IROpcode::EnumMatch && ins.operands.size() >= 2 &&
                !ins.operands[1].empty())
                names.insert(reg_name(ins.operands[1]));
            for (auto& o : ins.operands)
                if (is_reg(o) && !cg.globals.count(reg_name(o)))
                    names.insert(reg_name(o));
        }
        int32_t disp = 0;
        for (auto& n : names) { disp -= 8; slot[n] = disp; }
        // arg-temp area below locals for call argument staging
        frame_size = (int32_t)((-disp + 80 * 8 + 15) / 16 * 16); // 80 arg-temp slots (32+ = ref temporaries, 64+ = string-literal temporaries)
        return true;
    }

    int32_t FnGen::arg_temp(int i) const { return -(int32_t)(slot.size() * 8) - 8 * (i + 1); }

    // ── value loading / storing ──
    // Load operand into rax (int-like/str/bool/char) or xmm0 (float),
    // converting to `want` when known. Returns false on hard error.
    bool FnGen::load_operand(const std::string& o, VType want) {
        VType have = operand_type(o);
        if (have.kind == Kind::Unsupported)
            return unsup("value of type '" + have.name + "'");
        if (!want.known()) want = have;
        if (!want.known())
            return unsup("value '" + o + "' whose type cannot be inferred");
        // materialize raw value: float -> xmm0, else rax
        if (is_reg(o)) {
            std::string n = reg_name(o);
            auto cap_it = captures_.find(n);
            if (cap_it != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                e().load_slot(0, slot[env_param_]);       // rax = env/box ptr
                e().load_ptr_off(0, 0, cap_it->second.first);
                if (have.kind == Kind::Float) e().movq_xmm_rax(0);
                return convert(have, want);
            }
            auto git = cg.globals.find(n);
            bool is_global = git != cg.globals.end() && !slot.count(n);
            if (field_refs.count(n) && slot.count(n)) {
                e().load_slot(0, slot[n]);   // rax = &field word
                e().load_ptr(0, 0);          // rax = field value
                if (have.kind == Kind::Float) e().movq_xmm_rax(0);
            } else if (have.kind == Kind::Float) {
                if (is_global) { e().load_sym(0, git->second.sym); e().movq_xmm_rax(0); }
                else e().movsd_load_slot(0, slot[n]);
            } else {
                auto ar = alloc_regs_.find(n);
                if (ar != alloc_regs_.end()) e().mov_rr(0, ar->second);
                else if (is_global) e().load_sym(0, git->second.sym);
                else if (slot.count(n)) e().load_slot(0, slot[n]);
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
                e().lea_sym(7, sym);                 // rdi = cstr
                e().externs.insert("xprt_str_new");
                e().call_sym("xprt_str_new");        // rax = XpStr*
                if (lit_depth_ > 0 && lit_temps_.size() < 16) {
                    int t = 64 + (int)lit_temps_.size();
                    stage_rax(t);
                    lit_temps_.push_back(t);
                }
                have = vt_simple(Kind::Str);
            } else if (lit.type.kind == Kind::Float) {
                uint64_t bits; double d = lit.f;
                if (lit.type.f32) d = (float)d;
                std::memcpy(&bits, &d, 8);
                e().mov_imm64(0, bits); e().movq_xmm_rax(0);
                have = lit.type;
            } else {
                e().mov_imm64(0, (uint64_t)lit.i);
                if (!have.known()) have = lit.type;
            }
        }
        return convert(have, want);
    }

    // Convert value in rax/xmm0 from `have` to `want` (result in
    // rax for int-like/str, xmm0 for float).
    bool FnGen::convert(VType have, VType want) {
        if (!have.known() || !want.known()) return true;
        if (have.kind == Kind::Unsupported) return unsup("value of type '" + have.name + "'");
        if (want.kind == Kind::Unsupported) return unsup("value of type '" + want.name + "'");
        if (want.kind == Kind::Void) return true;
        if (want.kind == Kind::Float) {
            if (have.kind == Kind::Float) {
                if (want.f32 && !have.f32) { e().cvtsd2ss_xmm0(); e().cvtss2sd_xmm0(); }
                return true;
            }
            if (have.is_int_like()) {
                if (have.kind == Kind::Int && have.uns && have.width == 64) {
                    // u64 -> double via unsigned conversion sequence:
                    // if high bit set: (x>>1 | x&1) * 2
                    // Simple correct path: cvtsi2sd of signed, then add 2^64 if negative.
                    e().mov_rr(1, 0);                       // rcx = rax
                    e().cvtsi2sd(0, 0);
                    e().test_rr(1, 1);
                    std::string lbl = unique_label("u64f");
                    e().jcc_label(9, lbl);                  // jns
                    uint64_t bits; double two64 = 18446744073709551616.0;
                    std::memcpy(&bits, &two64, 8);
                    e().mov_imm64(0, bits); e().movq_xmm_rax(1);
                    e().sse_rr(0x58, 0, 1);                 // addsd xmm0, xmm1
                    e().label(lbl);
                } else e().cvtsi2sd(0, 0);
                if (want.f32) { e().cvtsd2ss_xmm0(); e().cvtss2sd_xmm0(); }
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
        if (have.kind == Kind::Ptr && want.kind == Kind::Int)
            return true; // ptr -> int: the word itself, no code needed
        if (have.kind == Kind::Closure || have.kind == Kind::Ptr)
            return unsup("conversion from " + type_desc(have) + " to " + type_desc(want));
        if (want.kind == Kind::Str) {
            if (have.kind == Kind::Str) return true;
            return unsup("conversion from " + type_desc(have) + " to str");
        }
        // want int-like
        if (have.kind == Kind::Float) {
            // float -> int: truncate, saturate, NaN -> 0 (matches _xp_f2i)
            return float_to_int(want);
        }
        if (have.kind == Kind::Str)
            return unsup("conversion from str to " + type_desc(want));
        // int-like -> int-like: wrap to target width
        if (want.kind == Kind::Bool) {
            e().test_rr(0, 0); e().setcc(5, 0); e().movzx_byte(0); // setne
        } else if (want.kind == Kind::Int) {
            e().extend_rax(want.width, want.uns);
        } else if (want.kind == Kind::Char &&
                   have.kind != Kind::Char) {
            // int -> char: a non-scalar value (negative,
            // > U+10FFFF, or a surrogate) becomes U+FFFD,
            // matching the transpiler/LLVM cast semantics.
            std::string l_bad = unique_label("char_bad");
            std::string l_ok = unique_label("char_ok");
            e().mov_rr(1, 0);                    // rcx = rax
            e().alu_imm(5, 1, 0xD800);           // sub rcx, 0xD800
            e().alu_imm(7, 1, 0x7FF);            // cmp rcx, 0x7FF
            e().jcc_label(6, l_bad);             // jbe (surrogate)
            e().alu_imm(7, 0, 0x10FFFF);         // cmp rax, max
            e().jcc_label(6, l_ok);              // jbe (unsigned:
                                                 // negatives fail)
            e().label(l_bad);
            e().mov_imm32(0, 0xFFFD);
            e().label(l_ok);
        }
        return true;
    }

    std::string FnGen::unique_label(const std::string& hint) {
        return ".L" + mangle(fn.name) + "_" + hint + "_" + std::to_string(label_counter++);
    }

    // xmm0 -> rax saturated to want (int/bool/char)
    bool FnGen::float_to_int(VType want) {
        int width = want.kind == Kind::Int ? want.width : 64;
        bool uns = want.kind == Kind::Int && want.uns;
        if (width == 64 && !uns) {
            // cvttsd2si saturates to INT64_MIN on overflow/NaN in
            // hardware; language semantics: NaN->0, >max->max.
            // Compare against bounds first.
            std::string l_nan = unique_label("f2i_nan");
            std::string l_hi = unique_label("f2i_hi");
            std::string l_done = unique_label("f2i_done");
            e().movsd_rr(1, 0); e().comisd(1, 1);   // NaN? PF set
            e().jcc_label(10, l_nan);               // jp
            uint64_t bits; double hi = 9223372036854775808.0; // 2^63
            std::memcpy(&bits, &hi, 8);
            e().mov_imm64(0, bits); e().movq_xmm_rax(1);
            e().comisd(0, 1); e().jcc_label(3, l_hi); // jae (xmm0 >= 2^63)
            e().cvttsd2si(0, 0);
            e().jmp_label(l_done);
            e().label(l_nan); e().mov_imm32(0, 0); e().jmp_label(l_done);
            e().label(l_hi); e().mov_imm64(0, 0x7fffffffffffffffULL);
            e().label(l_done);
            return true;
        }
        if (width == 64 && uns) {
            std::string l_nan = unique_label("f2u_nan");
            std::string l_big = unique_label("f2u_big");
            std::string l_done = unique_label("f2u_done");
            e().movsd_rr(1, 0); e().comisd(1, 1); e().jcc_label(10, l_nan);
            e().xorps_xmm(1); e().comisd(0, 1);
            std::string l_pos = unique_label("f2u_pos");
            e().jcc_label(7, l_pos); // ja (x > 0)
            e().mov_imm32(0, 0); e().jmp_label(l_done);
            e().label(l_pos);
            uint64_t bits; double two63 = 9223372036854775808.0;
            std::memcpy(&bits, &two63, 8);
            e().mov_imm64(0, bits); e().movq_xmm_rax(1);
            e().comisd(0, 1); e().jcc_label(3, l_big); // x >= 2^63
            e().cvttsd2si(0, 0); e().jmp_label(l_done);
            e().label(l_big);
            // (x - 2^63) as i64, then set top bit; saturate at 2^64
            uint64_t bits2; double two64 = 18446744073709551616.0;
            std::memcpy(&bits2, &two64, 8);
            e().mov_imm64(0, bits2); e().movq_xmm_rax(1);
            e().comisd(0, 1);
            std::string l_sat = unique_label("f2u_sat");
            e().jcc_label(3, l_sat);
            e().mov_imm64(0, bits); e().movq_xmm_rax(1);
            e().sse_rr(0x5C, 0, 1); // subsd
            e().cvttsd2si(0, 0);
            e().mov_imm64(1, 0x8000000000000000ULL); e().alu_rr(1, 0, 1); // or
            e().jmp_label(l_done);
            e().label(l_sat); e().mov_imm64(0, ~0ULL); e().jmp_label(l_done);
            e().label(l_nan); e().mov_imm32(0, 0);
            e().label(l_done);
            return true;
        }
        // narrow: clamp via double bounds then cvttsd2si + extend
        double lo, hi;
        if (uns) { lo = 0; hi = (double)((1ULL << width) - 1); }
        else { lo = -(double)(1LL << (width - 1)); hi = (double)((1LL << (width - 1)) - 1); }
        std::string l_nan = unique_label("f2n_nan");
        std::string l_lo = unique_label("f2n_lo");
        std::string l_hi = unique_label("f2n_hi");
        std::string l_done = unique_label("f2n_done");
        e().movsd_rr(1, 0); e().comisd(1, 1); e().jcc_label(10, l_nan);
        uint64_t bits; std::memcpy(&bits, &lo, 8);
        e().mov_imm64(0, bits); e().movq_xmm_rax(1);
        e().comisd(0, 1); e().jcc_label(2, l_lo); // jb (x < lo)
        std::memcpy(&bits, &hi, 8);
        e().mov_imm64(0, bits); e().movq_xmm_rax(1);
        e().comisd(0, 1); e().jcc_label(7, l_hi); // ja (x > hi)
        e().cvttsd2si(0, 0); e().jmp_label(l_done);
        e().label(l_nan); e().mov_imm32(0, 0); e().jmp_label(l_done);
        e().label(l_lo); e().mov_imm64(0, (uint64_t)(int64_t)lo); e().jmp_label(l_done);
        e().label(l_hi); e().mov_imm64(0, (uint64_t)(int64_t)hi);
        e().label(l_done);
        e().extend_rax(width, uns);
        return true;
    }

    // Deterministic ownership (Stage 5): every str/closure slot
    // store copies the new value in (str: an independent clone,
    // matching std::string value semantics on the C++ backends —
    // a shared refcounted buffer would make in-place string
    // append observable through aliases; closure: retain) and
    // releases the overwritten one; every such local slot is
    // released before return.
    // arg_temp(31) is reserved as the ownership staging slot.
    bool FnGen::owned_kind(Kind k) { return k == Kind::Str || k == Kind::Closure; }

    void FnGen::call_retain_release(Kind k, bool retain) {
        // value in rax; clobbers rax/rdi
        e().mov_rr(7, 0);
        std::string sym = k == Kind::Str
            ? (retain ? "xprt_str_retain" : "xprt_str_release")
            : (retain ? "xprt_closure_retain" : "xprt_closure_release");
        e().externs.insert(sym);
        e().call_sym(sym);
    }

    // Copy a str/closure word in rax into a fresh owned word:
    // str clones (result in rax), closure retains (same pointer).
    void FnGen::copy_in_rax(Kind k) {
        if (k == Kind::Str) {
            e().mov_rr(7, 0);
            e().externs.insert("xprt_str_clone");
            e().call_sym("xprt_str_clone");
        } else {
            stage_rax(31);
            call_retain_release(k, true);
            e().load_slot(0, arg_temp(31));
        }
    }

    // panic(msg) + ud2, the shared runtime panic shape.
    void FnGen::emit_panic_msg(const std::string& msg) {
        std::string sym = e().intern_rodata(msg, true);
        e().lea_sym(7, sym);
        e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
        e().mov_rr(7, 0);
        e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
        e().bytes({0x0F, 0x0B});
    }

    void FnGen::release_rax(Kind k) { call_retain_release(k, false); }

    void FnGen::release_lit_temps() {
        for (int t : lit_temps_) {
            e().load_slot(0, arg_temp(t));
            release_rax(Kind::Str);
        }
        lit_temps_.clear();
    }

    // Free the aggregate pointer in rax per its descriptor
    // (xprt_agg_free, the inverse of the clone that produced
    // every owned aggregate). Clobbers rax/rdi/rsi only, so the
    // staged return value in arg_temp(31) survives it.
    void FnGen::free_handle_rax() {
        e().mov_rr(7, 0);
        e().externs.insert("xprt_vec_free");
        e().call_sym("xprt_vec_free");
    }

    void FnGen::free_agg_rax(const std::string& type_name) {
        std::string desc = agg_descriptor(cg.mod, type_name);
        e().mov_rr(7, 0);                            // rdi = value
        std::string sym = e().intern_rodata(desc, true);
        e().lea_sym(6, sym);                         // rsi = desc
        e().externs.insert("xprt_agg_free");
        e().call_sym("xprt_agg_free");
    }

    // Which aggregate slots does this frame uniquely own?
    // Value-copy semantics clone at every binding store,
    // parameter (except self), return, container insertion,
    // field store, closure capture and probe extraction, so a
    // slot owns its aggregate iff EVERY definition of it is one
    // of those fresh/cloned shapes:
    //   owning:     spawn/alloca fresh block, plain Store
    //               (clones), user-pulse/closure call result
    //               (callee cloned its return), probe payload
    //               (cloned), non-self aggregate parameter
    //               (cloned in the prologue)
    //   not owning: field reference (GEP), AddrOf receiver,
    //               Load, $coll get/pop/first/last/set result
    //               (aliases the element/stored value),
    //               $coll keys/values/to_vec (fresh container,
    //               aliasing elements), extern call result
    //               (unknown ownership), self (aliases the
    //               caller's aggregate), captures (env-owned;
    //               aggregate captures still leak with the env)
    // A slot with any non-owning definition is never freed
    // here: leaking is recoverable, a double free is not.
    // Field/global/capture overwrites and container
    // clear/remove/set-overwrite free the displaced value in
    // store_dest / the xprt *_free container operations: every
    // escape from those slots copies or retains, so the slot
    // uniquely owns the displaced word.
    void FnGen::classify_agg_slots() {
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
                note(reg_name(ins.operands[1]), true); // payload cloned
            if (ins.op == IROpcode::Store && ins.operands.size() == 2 &&
                is_reg(ins.operands[1])) {
                bool compound = ins.extra == "+=" || ins.extra == "-=" ||
                    ins.extra == "*=" || ins.extra == "/=" ||
                    ins.extra == "%=" || ins.extra == "&=" ||
                    ins.extra == "|=" || ins.extra == "^=" ||
                    ins.extra == "<<=" || ins.extra == ">>=";
                // Plain store clones aggregates (emit_store).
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
        // Move-elision candidates (see move_eligible_).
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

    void FnGen::release_all_owned_slots() {
        for (auto& [n, disp] : slot) {
            auto it = reg_type.find(n);
            if (it == reg_type.end()) continue;
            if (captures_.count(n)) continue;  // env-owned, not a local slot
            if (field_refs.count(n)) continue; // slot holds &field, not the value
            if (owned_kind(it->second.kind)) {
                e().load_slot(0, disp);
                release_rax(it->second.kind);
            } else if (it->second.kind == Kind::Agg &&
                       agg_owned_slots.count(n)) {
                e().load_slot(0, disp);
                free_agg_rax(it->second.name);
            } else if (it->second.kind == Kind::Agg &&
                       agg_handle_slots.count(n)) {
                e().load_slot(0, disp);
                free_handle_rax();
            } else continue;
            e().mov_imm32(0, 0);
            e().store_slot(disp, 0);
        }
    }

    // Deep-copy the aggregate pointer in rax per its type
    // descriptor (value semantics); result in rax.
    bool FnGen::clone_agg_rax(const std::string& type_name) {
        // Direct register call (no arg-temp staging), so callers
        // may hold staged arguments in arg temps across a clone.
        std::string desc = agg_descriptor(cg.mod, type_name);
        e().mov_rr(7, 0);                            // rdi = value
        std::string sym = e().intern_rodata(desc, true);
        e().lea_sym(6, sym);                         // rsi = desc
        e().externs.insert("xprt_agg_clone");
        e().call_sym("xprt_agg_clone");              // rax = copy
        return true;
    }

    // Copy a value word in rax for storage into an aggregate
    // slot/element/payload: agg deep-clone, str clone,
    // closure retain.
    bool FnGen::copy_word_rax(VType t) {
        if (t.kind == Kind::Agg) return clone_agg_rax(t.name);
        if (owned_kind(t.kind)) copy_in_rax(t.kind);
        return true;
    }

    // A copy whose target lives outside the active capsule
    // (outer container element, outer slot/field store)
    // must allocate on the heap: an arena copy dangles at
    // capsule exit. heap_push/pop preserve rax.
    bool FnGen::slot_outside_capsule(const std::string& name) {
        if (capsule_slots_.empty()) return false;
        for (auto& frame : capsule_slots_)
            if (frame.count(name)) return false;
        return true;
    }

    void FnGen::heap_push_rax() {
        stage_rax(29);
        e().externs.insert("xprt_alloc_heap_push");
        e().call_sym("xprt_alloc_heap_push");
        e().load_slot(0, arg_temp(29));
    }

    void FnGen::heap_pop_rax() {
        stage_rax(29);
        e().externs.insert("xprt_alloc_heap_pop");
        e().call_sym("xprt_alloc_heap_pop");
        e().load_slot(0, arg_temp(29));
    }

    // Store rax/xmm0 (already converted to t) into dest register/global.
    // plain=true stores the word as-is (no copy-in, no release of
    // the displaced value): the string-append fast path, where the
    // slot keeps owning the same (grown) buffer.
    bool FnGen::store_dest(const std::string& dest, VType t, bool plain,
                    bool fresh) {
        // GEP field reference: write through the field address.
        // The displaced field value is freed/released: field
        // stores copy in (emit_store clones aggregates, retain
        // below for str/closure), and every escape from a field
        // copies or retains, so the field slot uniquely owns it.
        // A fresh spawn block's field word is zero (free is
        // NULL-safe), so construction stores are unaffected.
        if (field_refs.count(reg_name(dest)) && slot.count(reg_name(dest))) {
            if (!plain && !fresh && owned_kind(t.kind)) copy_in_rax(t.kind);
            if (t.kind == Kind::Float) e().movq_rax_xmm(0);
            if (!plain && (owned_kind(t.kind) || t.kind == Kind::Agg)) {
                stage_rax(31);
                e().load_slot(0, slot[reg_name(dest)]); // rax = &field
                e().load_ptr_off(0, 0, 0);              // rax = old value
                if (t.kind == Kind::Agg) free_agg_rax(t.name);
                else release_rax(t.kind);
                e().load_slot(0, arg_temp(31));
            }
            e().mov_rr(1, 0);                        // rcx = value
            e().load_slot(0, slot[reg_name(dest)]);  // rax = &field
            e().store_ptr_off(0, 0, 1);
            return true;
        }
        if (!plain && owned_kind(t.kind)) {
            // fresh=true: rax already carries a uniquely-owned
            // word (concat/call result); cloning it would orphan
            // the original. Displaced release still applies.
            if (!fresh) {
            // Copy the new value in FIRST (a str clone reads the
            // source buffer), then release the displaced value:
            // self-assignment s = s must not free before cloning.
            copy_in_rax(t.kind);
            }
            stage_rax(31);
            std::string n0 = reg_name(dest);
            auto cap0 = captures_.find(n0);
            if (cap0 != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n0 + "' without an environment");
                e().load_slot(0, slot[env_param_]);
                e().load_ptr_off(0, 0, cap0->second.first);
                release_rax(t.kind);
            } else {
                auto git0 = cg.globals.find(n0);
                if (git0 != cg.globals.end() && !slot.count(n0)) {
                    e().load_sym(0, git0->second.sym);
                    release_rax(t.kind);
                } else if (slot.count(n0)) {
                    e().load_slot(0, slot[n0]);
                    release_rax(t.kind);
                }
            }
            e().load_slot(0, arg_temp(31));
        }
        if (!plain && t.kind == Kind::Agg) {
            // Overwriting an aggregate frees the displaced value
            // (the new one in rax is a fresh clone or block, never
            // an alias of the old): a uniquely-owned local slot, a
            // global, or a closure capture slot. Every escape
            // from those slots copies, so each uniquely owns its
            // aggregate. A non-owned local slot (aliasing shape:
            // get result, self, field read) is never freed here.
            std::string n0 = reg_name(dest);
            auto cap0 = captures_.find(n0);
            auto git0 = cg.globals.find(n0);
            bool owned_slot = agg_owned_slots.count(n0) && slot.count(n0) &&
                              !captures_.count(n0) && !field_refs.count(n0);
            bool handle_slot = agg_handle_slots.count(n0) && slot.count(n0) &&
                               !captures_.count(n0) && !field_refs.count(n0);
            if (owned_slot || handle_slot || cap0 != captures_.end() ||
                (git0 != cg.globals.end() && !slot.count(n0))) {
                stage_rax(31);
                if (cap0 != captures_.end()) {
                    if (env_param_.empty() || !slot.count(env_param_))
                        return unsup("closure capture '" + n0 +
                                     "' without an environment");
                    e().load_slot(0, slot[env_param_]);
                    e().load_ptr_off(0, 0, cap0->second.first);
                } else if (owned_slot || handle_slot) {
                    e().load_slot(0, slot[n0]);
                } else {
                    e().load_sym(0, git0->second.sym);
                }
                if (handle_slot && !owned_slot && cap0 == captures_.end())
                    free_handle_rax();
                else
                    free_agg_rax(t.name);
                e().load_slot(0, arg_temp(31));
            }
        }
        std::string n = reg_name(dest);
        auto cap_it = captures_.find(n);
        if (cap_it != captures_.end()) {
            if (env_param_.empty() || !slot.count(env_param_))
                return unsup("closure capture '" + n + "' without an environment");
            if (t.kind == Kind::Float) e().movq_rax_xmm(0);
            e().mov_rr(1, 0);                             // rcx = value
            e().load_slot(0, slot[env_param_]);           // rax = env/box ptr
            e().store_ptr_off(0, cap_it->second.first, 1);
            return true;
        }
        auto git = cg.globals.find(n);
        if (git != cg.globals.end() && !slot.count(n)) {
            if (t.kind == Kind::Float) e().movq_rax_xmm(0);
            e().store_sym(git->second.sym, 0);
            return true;
        }
        auto sit = slot.find(n);
        if (sit == slot.end()) return unsup("register '" + dest + "' with no storage");
        if (t.kind == Kind::Float) e().movsd_store_slot(sit->second, 0);
        else {
            e().store_slot(sit->second, 0);
            auto ar = alloc_regs_.find(n);
            if (ar != alloc_regs_.end()) e().mov_rr(ar->second, 0);
        }
        return true;
    }

    // Call helper: stage args (already converted values described by
    // (operand, want-type) pairs) into arg temps, then load SysV
    // registers/stack and call. Result left in rax/xmm0 per ret type.
    bool FnGen::emit_call(const std::string& sym,
                   const std::vector<std::pair<std::string, VType>>& args,
                   bool variadic_al) {
        if ((int)args.size() > 24)
            return unsup("call with more than 24 arguments");
        for (size_t i = 0; i < args.size(); i++) {
            if (!load_operand(args[i].first, args[i].second)) return false;
            if (args[i].second.kind == Kind::Float) e().movsd_store_slot(arg_temp((int)i), 0);
            else e().store_slot(arg_temp((int)i), 0);
        }
        return emit_call_staged(sym, [&] {
            std::vector<VType> ts;
            for (auto& a : args) ts.push_back(a.second);
            return ts;
        }(), variadic_al);
    }

    bool FnGen::emit_call_staged(const std::string& sym, const std::vector<VType>& arg_types,
                          bool variadic_al, int indirect_temp,
                          const std::vector<bool>& force_stack) {
        static const int int_regs[] = {7, 6, 2, 1, 8, 9}; // rdi rsi rdx rcx r8 r9
        int n_int = 0, n_float = 0;
        struct Placement { bool is_float; int reg; int stack_off; };
        std::vector<Placement> places;
        int stack_bytes = 0;
        for (size_t ai = 0; ai < arg_types.size(); ai++) {
            auto& t = arg_types[ai];
            if (ai < force_stack.size() && force_stack[ai]) {
                // MEMORY-class struct eightbyte (SysV): always stack.
                places.push_back({t.kind == Kind::Float, -1, stack_bytes});
                stack_bytes += 8;
            } else if (t.kind == Kind::Float) {
                if (n_float < 8) places.push_back({true, n_float++, -1});
                else { places.push_back({true, -1, stack_bytes}); stack_bytes += 8; }
            } else {
                if (n_int < 6) places.push_back({false, int_regs[n_int++], -1});
                else { places.push_back({false, -1, stack_bytes}); stack_bytes += 8; }
            }
        }
        int stack_alloc = (stack_bytes + 15) / 16 * 16;
        if (stack_alloc) e().sub_rsp(stack_alloc);
        for (size_t i = 0; i < arg_types.size(); i++) {
            auto& pl = places[i];
            if (pl.stack_off >= 0) {
                e().load_slot(0, arg_temp((int)i));
                // mov [rsp+off], rax
                e().rex(true, 0, 4); e().b(0x89);
                if (pl.stack_off == 0) { e().b(0x04); e().b(0x24); }
                else if (pl.stack_off < 128) { e().b(0x44); e().b(0x24); e().b((uint8_t)pl.stack_off); }
                else { e().b(0x84); e().b(0x24); e().imm32(pl.stack_off); }
            } else if (pl.is_float) {
                e().movsd_load_slot(pl.reg, arg_temp((int)i));
            } else {
                e().load_slot(pl.reg, arg_temp((int)i));
            }
        }
        if (variadic_al) e().mov_imm32(0, n_float); // AL = # vector regs
        if (indirect_temp >= 0) {
            e().load_slot(10, arg_temp(indirect_temp)); // r10 = fn ptr
            e().call_r(10);
        } else {
            e().externs.insert(sym);
            e().call_sym(sym);
        }
        if (stack_alloc) e().add_rsp(stack_alloc);
        return true;
    }

    // Call an xprt/libc helper with values already in rax/xmm0 form:
    // stage current rax (or xmm0) as arg0 temp, etc. Simpler: callers
    // use emit_call with operands. This variant takes pre-staged types.
    bool FnGen::call_runtime(const std::string& sym, const std::vector<VType>& arg_types) {
        return emit_call_staged(sym, arg_types, false);
    }

    void FnGen::stage_rax(int i) { e().store_slot(arg_temp(i), 0); }

    void FnGen::stage_xmm0(int i) { e().movsd_store_slot(arg_temp(i), 0); }

    bool FnGen::emit() {
        infer_types();
        allocate_slots();
        classify_agg_slots();
        compute_regalloc();
        std::string sym = mangle(fn.name);
        size_t start = e().pos();
        e().label(".Lfn_" + sym);
        e().push_r(5);                 // push rbp
        e().mov_rr(5, 4);              // mov rbp, rsp
        e().sub_rsp(frame_size);
        // Save callee-saved registers the allocator uses.
        for (size_t i = 0; i < alloc_save_regs_.size(); i++)
            e().store_slot(arg_temp(80 + (int)i), alloc_save_regs_[i]);
        // Zero the slots that need it (owned slots the frame
        // release reads, and any slot possibly read before a
        // definition: uninitialized reads are defined as 0,
        // matching the C++ emitter's value-initialized
        // registers). Slots provably defined before every use
        // skip the store (see slots_needing_zero).
        {
            std::unordered_set<std::string> must_zero;
            for (auto& [n, t] : reg_type)
                if (owned_kind(t.kind) ||
                    (t.kind == Kind::Agg && (agg_owned_slots.count(n) || agg_handle_slots.count(n))))
                    must_zero.insert(n);
            auto need = slots_needing_zero(fn, must_zero);
            e().mov_imm32(0, 0);
            for (auto& [n, disp] : slot)
                if (need.count(n)) e().store_slot(disp, 0);
        }
        // parameters from SysV registers / stack
        {
            static const int int_regs[] = {7, 6, 2, 1, 8, 9};
            int n_int = 0, n_float = 0, stack_off = 16; // [rbp+16] first stack arg
            if (fn.name == "main") {
                // main(argc, argv): capture args for os_argc/os_arg
                e().store_slot(arg_temp(0), 7);
                e().store_slot(arg_temp(1), 6);
                if (!call_runtime("xprt_args_init", {vt_int(32), vt_int(64)})) return false;
                for (auto& [gsym, tname] : cg.agg_globals) {
                    e().mov_imm32(7, 0);
                    std::string rsym = e().intern_rodata(
                        agg_descriptor(cg.mod, tname), true);
                    e().lea_sym(6, rsym);
                    e().externs.insert("xprt_agg_clone");
                    e().call_sym("xprt_agg_clone");
                    e().store_sym(gsym, 0);
                }
                for (auto& [gsym, text] : cg.str_globals) {
                    std::string rsym = e().intern_rodata(text, true);
                    e().lea_sym(7, rsym);
                    e().externs.insert("xprt_str_new");
                    e().call_sym("xprt_str_new");
                    e().store_sym(gsym, 0);
                }
            } else {
                for (size_t i = 0; i < fn.params.size(); i++) {
                    VType t = sig.params[i];
                    if (t.kind == Kind::Unsupported)
                        return unsup("parameter '" + fn.params[i].name + "' of type '" + t.name + "'");
                    int32_t disp = slot[fn.params[i].name];
                    bool is_ref = i < sig.param_ref.size() && sig.param_ref[i];
                    if (t.kind == Kind::Float && !is_ref) {
                        if (n_float < 8) e().movsd_store_slot(disp, n_float++);
                        else { e().load_slot(0, stack_off); stack_off += 8; e().store_slot(disp, 0); }
                    } else {
                        if (n_int < 6) e().store_slot(disp, int_regs[n_int++]);
                        else { e().load_slot(0, stack_off); stack_off += 8; e().store_slot(disp, 0); }
                    }
                }
                // Owned parameters: copy str/closure params in
                // (str clone stored back, so appending to the
                // parameter never touches the caller's buffer);
                // the matching release is release_all_owned_slots
                // at ret.
                for (size_t i = 0; i < fn.params.size(); i++) {
                    VType t = sig.params[i];
                    if (!owned_kind(t.kind)) continue;
                    if (i < sig.param_ref.size() && sig.param_ref[i]) continue;
                    e().load_slot(0, slot[fn.params[i].name]);
                    copy_in_rax(t.kind);
                    e().store_slot(slot[fn.params[i].name], 0);
                }
                // Aggregate parameters are copies (value
                // semantics), except implicit self, whose
                // mutation must reach the caller.
                for (size_t i = 0; i < fn.params.size(); i++) {
                    VType t = sig.params[i];
                    if (t.kind != Kind::Agg) continue;
                    if (fn.params[i].name == "self") continue;
                    if (i < sig.param_ref.size() && sig.param_ref[i]) continue;
                    e().load_slot(0, slot[fn.params[i].name]);
                    if (!clone_agg_rax(t.name)) return false;
                    e().store_slot(slot[fn.params[i].name], 0);
                }
            }
        }
        // Initialise allocated parameter registers from their
        // slots. Non-parameter names sharing a register are
        // written by store_dest before any load, and loading
        // them here would clobber a parameter sharing the
        // register (linear scan reuses registers across
        // non-overlapping intervals).
        for (auto& prm : fn.params) {
            auto ar = alloc_regs_.find(prm.name);
            if (ar != alloc_regs_.end())
                e().load_slot(ar->second, slot[prm.name]);
        }
        {
            // Use counts for compare+branch fusion: a comparison
            // whose only use is the immediately following brcond
            // branches on the flags directly (no setcc, slot
            // store, reload, test).
            std::unordered_map<std::string, int> uses;
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
                for (auto& o : ins.operands)
                    if (is_reg(o)) uses[reg_name(o)]++;
            for (size_t bi = 0; bi < fn.blocks.size(); bi++) {
                auto& blk = fn.blocks[bi];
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
    // returns false when not applicable and the caller emits the
    // pair normally). Nothing is emitted on the false path.
    bool FnGen::emit_compare_branch(const IRInstr& ins, const IRInstr& br,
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
        bool imm_rhs = rb.is_literal && rb.type.kind == Kind::Int &&
                       rb.i >= INT32_MIN && rb.i <= INT32_MAX;
        if (!load_operand(ins.operands[0], it)) return true;
        if (imm_rhs) {
            e().alu_imm(7, 0, (int32_t)rb.i);      // cmp rax, imm
        } else {
            stage_rax(0);
            if (!load_operand(ins.operands[1], it)) return true;
            e().mov_rr(1, 0);
            e().load_slot(0, arg_temp(0));
            e().alu_rr(7, 0, 1);                   // cmp rax, rcx
        }
        int cc;
        if (it.uns) {
            cc = ins.op == IROpcode::Eq ? 4 : ins.op == IROpcode::Ne ? 5
               : ins.op == IROpcode::Lt ? 2 : ins.op == IROpcode::Le ? 6
               : ins.op == IROpcode::Gt ? 7 : 3;
        } else {
            cc = ins.op == IROpcode::Eq ? 4 : ins.op == IROpcode::Ne ? 5
               : ins.op == IROpcode::Lt ? 12 : ins.op == IROpcode::Le ? 14
               : ins.op == IROpcode::Gt ? 15 : 13;
        }
        e().jcc_label(cc, ".L" + sym + "_" + br.operands[1]);
        e().jmp_label(".L" + sym + "_" + br.operands[2]);
        return true;
    }

    void FnGen::emit_epilogue() {
        for (size_t i = 0; i < alloc_save_regs_.size(); i++)
            e().load_slot(alloc_save_regs_[i], arg_temp(80 + (int)i));
        e().add_rsp(frame_size);
        e().pop_r(5);
        e().b(0xC3); // ret
    }

    bool FnGen::emit_instr(const IRInstr& ins) {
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
        // Ret releases its literal temporaries before the
        // epilogue (emit_ret); Br/BrCond carry no str literal.
        if (ok && ins.op != IROpcode::Ret) release_lit_temps();
        else lit_temps_.clear();
        return ok;
    }

    bool FnGen::emit_instr_inner(const IRInstr& ins) {
        switch (ins.op) {
            case IROpcode::Nop: {
                if (ins.extra == "unknown_stmt")
                    return unsup("statement the IR lowering could not represent (unknown_stmt)");
                return true;
            }
            case IROpcode::Alloca: {
                VType t = operand_type(ins.dest);
                if (t.kind == Kind::Unsupported) return unsup(t.name);
                std::string n = reg_name(ins.dest);
                if (!capsule_slots_.empty()) capsule_slots_.back().insert(n);
                if (owned_kind(t.kind) && slot.count(n) && !captures_.count(n)) {
                    e().load_slot(0, slot[n]);
                    release_rax(t.kind);
                }
                // A plain alloca re-entered in a loop discards the
                // previous iteration's value: free an owned
                // aggregate before the slot is zeroed below. (The
                // struct: branch frees via store_dest instead.)
                if (ins.extra.rfind("struct:", 0) != 0 &&
                    t.kind == Kind::Agg && agg_owned_slots.count(n) &&
                    slot.count(n) && !captures_.count(n)) {
                    e().load_slot(0, slot[n]);
                    free_agg_rax(t.name);
                    e().mov_imm32(0, 0);
                    e().store_slot(slot[n], 0);
                }
                // struct:<type> is a fresh aggregate value (spawn
                // target); a plain alloca is a variable slot that
                // starts zeroed and is stored into next.
                if (ins.extra.rfind("struct:", 0) == 0 && t.kind == Kind::Agg) {
                    AggLayout L = agg_layout(cg.mod, t.name);
                    if (L.kind == "Vec") {
                        e().externs.insert("xprt_vec_new");
                        e().call_sym("xprt_vec_new");
                    } else if (L.kind == "Map" || L.kind == "Set") {
                        bool is_map = L.kind == "Map";
                        std::string key_t = L.args.empty() ? "int" : L.args[0];
                        VType kt = type_from_name(key_t);
                        if (kt.kind == Kind::Agg) {
                            // composite key: descriptor-aware blob
                            // table (str fields hash by content)
                            std::string rsym = e().intern_rodata(
                                key_descriptor(cg.mod, key_t), true);
                            e().lea_sym(7, rsym);
                            std::string sym = is_map ? "xprt_hmap_new_blob_desc"
                                                     : "xprt_hset_new_blob_desc";
                            e().externs.insert(sym); e().call_sym(sym);
                        } else {
                            e().mov_imm32(7, kt.kind == Kind::Str ? 1 : 0);
                            std::string sym = is_map ? "xprt_hmap_new"
                                                     : "xprt_hset_new";
                            e().externs.insert(sym); e().call_sym(sym);
                        }
                    } else {
                        int words = agg_block_words(cg.mod, t.name);
                        e().mov_imm32(7, words * 8);
                        e().externs.insert("xprt_env_alloc");
                        e().call_sym("xprt_env_alloc");
                    }
                    return store_dest(ins.dest, t);
                }
                e().mov_imm32(0, 0);
                return store_dest(ins.dest, vt_int(64));
            }
            case IROpcode::Load: {
                if (ins.operands.size() != 1) return unsup("load with bad operands");
                VType t = operand_type(ins.dest);
                if (!t.known()) t = vt_int(64);
                VType ot = operand_type(ins.operands[0]);
                // Self snapshot (`load %self`, no pointee type):
                // the aggregate value IS the block pointer word;
                // dereferencing would read field 0. The snapshot
                // copy happens at the capture/store clone.
                if (ins.ty.empty() && ot.kind == Kind::Agg) {
                    if (!load_operand(ins.operands[0], ot)) return false;
                    return store_dest(ins.dest, ot);
                }
                VType want = (ot.kind == Kind::Agg || ot.kind == Kind::Ptr ||
                              ot.kind == Kind::Str || ot.kind == Kind::Closure)
                                 ? ot : vt_int(64);
                if (!load_operand(ins.operands[0], want)) return false;
                e().load_ptr(0, 0);
                if (t.kind == Kind::Float) e().movq_xmm_rax(0);
                else if (t.kind == Kind::Int) e().extend_rax(t.width, t.uns);
                return store_dest(ins.dest, t);
            }
            case IROpcode::AddrOf: {
                if (ins.operands.size() != 1 || !is_reg(ins.operands[0]))
                    return unsup("address-of a non-variable");
                // Aggregate receiver: self is the aggregate
                // pointer value itself, not &slot. This must
                // precede the ref-parameter case: for a
                // ref Counter parameter the slot holds the
                // caller's slot address, and load_operand
                // dereferences it to the aggregate pointer —
                // passing the slot address as self read the
                // pointer word as field 0 (garbage result).
                VType ot = operand_type(ins.operands[0]);
                if (ot.kind == Kind::Agg) {
                    if (!load_operand(ins.operands[0], ot)) return false;
                    return store_dest(ins.dest, ot);
                }
                // Address of a scalar ref/mut_ref parameter is
                // the caller's address it already holds.
                if (ref_params_.count(reg_name(ins.operands[0])) &&
                    slot.count(reg_name(ins.operands[0]))) {
                    e().load_slot(0, slot[reg_name(ins.operands[0])]);
                    return store_dest(ins.dest, vt_int(64));
                }
                std::string n = reg_name(ins.operands[0]);
                auto git = cg.globals.find(n);
                if (git != cg.globals.end() && !slot.count(n)) e().lea_sym(0, git->second.sym);
                else if (slot.count(n)) e().lea_slot(0, slot[n]);
                else return unsup("address-of unknown register '" + ins.operands[0] + "'");
                return store_dest(ins.dest, vt_int(64));
            }
            case IROpcode::Store: return emit_store(ins);
            case IROpcode::Br: {
                e().jmp_label(".L" + mangle(fn.name) + "_" + ins.operands[0]);
                return true;
            }
            case IROpcode::BrCond: {
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                e().test_rr(0, 0);
                e().jcc_label(5, ".L" + mangle(fn.name) + "_" + ins.operands[1]); // jne
                e().jmp_label(".L" + mangle(fn.name) + "_" + ins.operands[2]);
                return true;
            }
            case IROpcode::Ret: return emit_ret(ins);
            case IROpcode::Beam: return emit_beam(ins);
            case IROpcode::CapsuleEnter:
                capsule_slots_.emplace_back();
                capsule_closure_owned_.emplace_back();
                return emit_call("xprt_capsule_enter", {}, false);
            case IROpcode::CapsuleExit: {
                if (!capsule_slots_.empty()) {
                    for (auto& n : capsule_slots_.back()) {
                        if (!slot.count(n) || captures_.count(n)) continue;
                        if (capsule_closure_owned_.back()
                                .count(n)) {
                            e().load_slot(0, slot[n]);
                            release_rax(Kind::Closure);
                        }
                        e().mov_imm32(0, 0);
                        e().store_slot(slot[n], 0);
                    }
                    // A crossing exit (break/return, extra empty)
                    // is an alternative path to the block-end exit
                    // still to be emitted: process slots but keep
                    // the compile-time frame for that exit.
                    if (!ins.extra.empty()) {
                        capsule_slots_.pop_back();
                        capsule_closure_owned_.pop_back();
                    }
                }
                return emit_call("xprt_capsule_exit", {}, false);
            }
            case IROpcode::Call: case IROpcode::TailCall: return emit_call_instr(ins);
            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod:
                return emit_arith(ins);
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
                return emit_compare(ins);
            case IROpcode::And: case IROpcode::Or: {
                VType want = vt_simple(Kind::Bool);
                if (!load_operand(ins.operands[0], want)) return false;
                stage_rax(0);
                if (!load_operand(ins.operands[1], want)) return false;
                e().load_slot(1, arg_temp(0)); // rcx = lhs
                e().alu_rr(ins.op == IROpcode::And ? 4 : 1, 0, 1);
                return store_dest(ins.dest, want);
            }
            case IROpcode::Not: {
                if (ins.extra == "bitwise") {
                    VType t = operand_type(ins.dest);
                    if (!t.known()) t = vt_int(64);
                    if (!ins.ty.empty()) t = type_from_name(ins.ty);
                    if (!load_operand(ins.operands[0], t)) return false;
                    e().not_r(0);
                    if (t.kind == Kind::Int) e().extend_rax(t.width, t.uns);
                    return store_dest(ins.dest, t);
                }
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                e().alu_imm(6, 0, 1); // xor rax,1
                return store_dest(ins.dest, vt_simple(Kind::Bool));
            }
            case IROpcode::Chronos: {
                if (!emit_call("xprt_chronos", {{ins.operands[0], vt_int(64)}}, false)) return false;
                return true;
            }
            case IROpcode::Bypass: case IROpcode::Proc: case IROpcode::Env: {
                // operand/extra is a str value (Bypass/Proc) or env key name (Env)
                std::string sym = ins.op == IROpcode::Bypass ? "xprt_bypass"
                                : ins.op == IROpcode::Proc ? "xprt_proc" : "xprt_env_get";
                if (ins.op == IROpcode::Env) {
                    std::string rsym = e().intern_rodata(ins.extra, true);
                    e().lea_sym(7, rsym);
                    e().externs.insert(sym); e().call_sym(sym);
                } else {
                    if (!load_operand(ins.operands[0], vt_simple(Kind::Str))) return false;
                    stage_rax(0);
                    if (!call_runtime("xprt_str_cstr", {vt_simple(Kind::Str)})) return false;
                    stage_rax(0);
                    if (!call_runtime(sym, {vt_int(64)})) return false;
                }
                if (!ins.dest.empty()) return store_dest(ins.dest, vt_simple(Kind::Str));
                return true;
            }
            case IROpcode::Unreachable: {
                e().bytes({0x0F, 0x0B}); // ud2
                return true;
            }
            case IROpcode::MakeClosure: return emit_make_closure(ins);
            case IROpcode::CallClosure: return emit_call_closure(ins);
            case IROpcode::Spawn: return emit_spawn(ins);
            case IROpcode::GEP: case IROpcode::GEPAddr:
                return emit_gep(ins);
            case IROpcode::EnumMatch: return emit_enum_match(ins);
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

    // emit/absorb: synchronous dispatch through the xprt event
    // bus, matching the transpiler EventBus (handlers run in
    // registration order, before emit returns). The handler
    // function takes no arguments; xprt calls it as
    // handler(event, data), and the extra argument registers
    // are ignored by a zero-parameter callee on SysV/AAPCS64.
    bool FnGen::emit_event(const IRInstr& ins) {
        if (ins.operands.empty())
            return unsup("event emit/absorb with no event name");
        Literal ev = parse_literal(ins.operands[0]);
        if (!ev.is_literal || ev.type.kind != Kind::Str)
            return unsup("event emit/absorb with a non-literal event name");
        std::string sym = e().intern_rodata(ev.s, true);
        e().lea_sym(7, sym);                 // rdi = event name
        if (ins.op == IROpcode::Absorb) {
            if (!cg.fns.count(ins.extra))
                return unsup("absorb handler '" + ins.extra + "' not found");
            e().lea_sym(6, mangle(ins.extra)); // rsi = handler
            e().externs.insert("xprt_absorb");
            e().call_sym("xprt_absorb");
        } else {
            std::string empty = e().intern_rodata("", true);
            e().lea_sym(6, empty);           // rsi = data ("")
            e().externs.insert("xprt_emit");
            e().call_sym("xprt_emit");
        }
        return true;
    }

    // Tuple / enum-variant construction: zeroed word block,
    // payload words copied in (agg/str cloned, closure retained).
    bool FnGen::emit_spawn(const IRInstr& ins) {
        VType dt = operand_type(ins.dest);
        if (dt.kind != Kind::Agg)
            return unsup("construction of '" + ins.extra + "'");
        int tag = -1;
        std::vector<std::string> payload_types;
        if (ins.extra != "tuple") {
            size_t cc = ins.extra.rfind("::");
            if (cc == std::string::npos)
                return unsup("construction of '" + ins.extra + "'");
            AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, cc));
            std::string var = ins.extra.substr(cc + 2);
            if (!L.enm)
                return unsup("enum construction '" + ins.extra +
                             "' with no enum declaration in the module");
            for (size_t v = 0; v < L.enm->variants.size(); v++)
                if (L.enm->variants[v].name == var) {
                    tag = (int)v;
                    for (auto& pl : L.enm->variants[v].payload)
                        payload_types.push_back(param_type_name(pl));
                }
            if (tag < 0)
                return unsup("enum variant '" + ins.extra + "' not declared");
        } else {
            AggLayout L = agg_layout(cg.mod, dt.name);
            payload_types = L.args;
        }
        if (ins.operands.size() > 20)
            return unsup("construction with more than 20 payload values");
        for (size_t i = 0; i < ins.operands.size(); i++) {
            VType pt = i < payload_types.size()
                ? type_from_name(payload_types[i])
                : operand_type(ins.operands[i]);
            if (!pt.known()) pt = vt_int(64);
            if (!load_operand(ins.operands[i], pt)) return false;
            if (pt.kind == Kind::Float) stage_xmm0((int)i + 1);
            else {
                bool mv = pt.kind == Kind::Agg &&
                          move_eligible(ins.operands[i]);
                if (!mv && !copy_word_rax(pt)) return false;
                stage_rax((int)i + 1);
                if (mv) consume_move(ins.operands[i]);
            }
        }
        int words = agg_block_words(cg.mod, dt.name);
        e().mov_imm32(7, words * 8);
        e().externs.insert("xprt_env_alloc");
        e().call_sym("xprt_env_alloc");            // rax = block
        stage_rax(0);
        int base = tag >= 0 ? 1 : 0;
        if (tag >= 0) {
            e().mov_imm32(1, tag);
            e().load_slot(0, arg_temp(0));
            e().store_ptr_off(0, 0, 1);
        }
        for (size_t i = 0; i < ins.operands.size(); i++) {
            e().load_slot(1, arg_temp((int)i + 1));  // rcx = payload
            e().load_slot(0, arg_temp(0));
            e().store_ptr_off(0, (int32_t)(8 * (base + (int)i)), 1);
        }
        e().load_slot(0, arg_temp(0));
        return store_dest(ins.dest, dt);
    }

} // namespace detail
} // namespace xphage::codegen_lysogen
