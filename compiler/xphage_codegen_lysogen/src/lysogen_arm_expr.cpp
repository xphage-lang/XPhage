// xphage_codegen_lysogen — AArch64 expression/instruction emission (split from lysogen_codegen.cpp, structural refactor 2026-12-22)
#include "lysogen_detail.hpp"

namespace xphage::codegen_lysogen {
namespace detail {

    bool FnGenArm::emit_spawn(const IRInstr& ins) {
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
            if (pt.kind == Kind::Float) stage_d0((int)i + 1);
            else {
                bool mv = pt.kind == Kind::Agg &&
                          move_eligible(ins.operands[i]);
                if (!mv && !copy_word_x0(pt)) return false;
                stage_x0((int)i + 1);
                if (mv) consume_move_body(ins.operands[i]);
            }
        }
        int words = agg_block_words(cg.mod, dt.name);
        mov_imm64(0, (uint64_t)(words * 8));
        call_sym("xprt_env_alloc");            // x0 = block
        stage_x0(0);
        int base = tag >= 0 ? 1 : 0;
        if (tag >= 0) {
            mov_imm64(1, (uint64_t)tag);
            load_slot(0, arg_temp(0));
            store_ptr_off(0, 0, 1);
        }
        for (size_t i = 0; i < ins.operands.size(); i++) {
            load_slot(1, arg_temp((int)i + 1));  // x1 = payload
            load_slot(0, arg_temp(0));
            store_ptr_off(0, (int32_t)(8 * (base + (int)i)), 1);
        }
        load_slot(0, arg_temp(0));
        return store_dest(ins.dest, dt);
    }

    bool FnGenArm::emit_gep(const IRInstr& ins) {
        if (ins.operands.empty()) return unsup("field access with no object");
        VType bt = operand_type(ins.operands[0]);
        if (bt.kind != Kind::Agg)
            return unsup("field access '." + ins.extra + "' on " + type_desc(bt));
        int idx = -1;
        std::string ft = agg_field_type(cg.mod, bt.name, ins.extra, &idx);
        if (idx < 0)
            return unsup("field '." + ins.extra + "' of '" + bt.name +
                         "' (no such field in the module declaration)");
        if (!load_operand(ins.operands[0], bt)) return false;
        cmp_imm0(0);
        std::string l_ok = unique_label("gep_ok");
        jcc_label(1, l_ok); // ne
        panic_msg("field access on an empty aggregate value");
        e().label(l_ok);
        if (idx > 0) add_imm(0, 0, idx * 8);
        field_refs.insert(reg_name(ins.dest));
        std::string n = reg_name(ins.dest);
        if (!slot.count(n)) return unsup("field reference with no storage");
        store_slot(slot[n], 0);
        return true;
    }

    bool FnGenArm::emit_enum_match(const IRInstr& ins) {
        if (ins.operands.empty()) return unsup("enum probe with no subject");
        size_t dot = ins.extra.rfind('.');
        if (dot == std::string::npos)
            return unsup("enum probe '" + ins.extra + "'");
        AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, dot));
        std::string var = ins.extra.substr(dot + 1);
        if (!L.enm)
            return unsup("enum probe '" + ins.extra +
                         "' with no enum declaration in the module");
        int tag = -1;
        std::vector<std::string> payload_types;
        for (size_t v = 0; v < L.enm->variants.size(); v++)
            if (L.enm->variants[v].name == var) {
                tag = (int)v;
                for (auto& pl : L.enm->variants[v].payload)
                    payload_types.push_back(param_type_name(pl));
            }
        if (tag < 0) return unsup("enum variant '" + ins.extra + "' not declared");
        VType st = operand_type(ins.operands[0]);
        if (!load_operand(ins.operands[0],
                          st.kind == Kind::Agg ? st : vt_int(64)))
            return false;
        stage_x0(0);                               // subject block
        cmp_imm0(0);
        std::string l_null = unique_label("enm_null");
        std::string l_done = unique_label("enm_done");
        jcc_label(0, l_null);                      // eq: empty -> no match
        load_ptr_off(0, 0, 0);                     // x0 = tag
        mov_imm64(1, (uint64_t)tag);
        cmp_r(0, 1);
        cset(0, 0);                                // eq
        stage_x0(1);                               // match flag
        // Payload extraction only on a tag match (see x86_64).
        std::string l_skip = unique_label("enm_skip");
        if (ins.operands.size() >= 2 && !ins.operands[1].empty()) {
            load_slot(0, arg_temp(1));
            cmp_imm0(0);
            jcc_label(0, l_skip);                  // eq: no match
            long idx = ins.operands.size() >= 3
                ? std::strtol(ins.operands[2].c_str(), nullptr, 10) : 0;
            VType pt = idx >= 0 && idx < (long)payload_types.size()
                ? type_from_name(payload_types[idx]) : vt_int(64);
            load_slot(0, arg_temp(0));
            load_ptr_off(0, 0, (int32_t)(8 * (1 + idx)));
            if (pt.kind == Kind::Float) w(0x9E670000u);
            else if (!copy_word_x0(pt)) return false;
            if (!store_dest(ins.operands[1], pt)) return false;
            e().label(l_skip);
        }
        load_slot(0, arg_temp(1));
        jmp_label(l_done);
        e().label(l_null);
        mov_imm64(0, 0);
        e().label(l_done);
        return store_dest(ins.dest, vt_simple(Kind::Bool));
    }

    bool FnGenArm::emit_make_closure(const IRInstr& ins) {
        size_t n1 = ins.extra.find('\n');
        size_t n2 = n1 == std::string::npos ? n1 : ins.extra.find('\n', n1 + 1);
        if (n1 == std::string::npos)
            return unsup("closure with malformed MakeClosure metadata");
        std::string lifted = ins.extra.substr(0, n1);
        std::string ft = ins.extra.substr(n1 + 1,
            n2 == std::string::npos ? std::string::npos : n2 - n1 - 1);
        std::string caps_str = n2 == std::string::npos ? "" : ins.extra.substr(n2 + 1);
        auto caps = xphage::fntype::parse_captures(caps_str);
        if (caps.size() != ins.operands.size())
            return unsup("closure capture count mismatch");
        if (!cg.fns.count(lifted))
            return unsup("closure body '" + lifted + "' not found");
        for (size_t i = 0; i < caps.size(); i++) {
            VType ct = type_from_name(caps[i].second);
            if (!scalar_kind(ct.kind))
                return unsup("closure capturing a value of type '" + caps[i].second +
                             "' (native closures capture scalar/str/closure/aggregate values only)");
            if (!load_operand(ins.operands[i], ct)) return false;
            if (ct.kind == Kind::Float) stage_d0((int)i);
            else {
                bool mv = ct.kind == Kind::Agg &&
                          move_eligible(ins.operands[i]);
                if (ct.kind == Kind::Agg && !mv &&
                    !clone_agg_x0(ct.name))
                    return false;
                stage_x0((int)i);
                if (mv) consume_move_body(ins.operands[i]);
            }
        }
        for (size_t i = 0; i < caps.size(); i++) {
            VType ct = type_from_name(caps[i].second);
            if (!owned_kind(ct.kind)) continue;
            load_slot(0, arg_temp((int)i));
            copy_in_x0(ct.kind);
            store_slot(arg_temp((int)i), 0);
        }
        mov_imm64(0, (uint64_t)(8 * caps.size()));
        call_sym("xprt_env_alloc");                    // x0 = env
        stage_x0(29);
        for (size_t i = 0; i < caps.size(); i++) {
            load_slot(1, arg_temp((int)i));
            load_slot(0, arg_temp(29));
            store_ptr_off(0, (int32_t)(8 * i), 1);
        }
        mov_imm64(0, 16);
        call_sym("xprt_env_alloc");                    // x0 = box
        stage_x0(30);
        lea_sym(1, mangle(lifted));                    // x1 = fn ptr
        load_slot(0, arg_temp(30));
        store_ptr_off(0, 0, 1);                        // box[0] = fn
        load_slot(1, arg_temp(29));                    // x1 = env
        load_slot(0, arg_temp(30));
        store_ptr_off(0, 8, 1);                        // box[1] = env
        load_slot(0, arg_temp(30));
        return store_dest(ins.dest, vt_closure(ft));
    }

    bool FnGenArm::emit_call_closure(const IRInstr& ins) {
        if (ins.operands.empty()) return unsup("closure call with no callee");
        std::vector<std::string> ps; std::string r;
        if (!xphage::fntype::split_fn_type(ins.extra, ps, r))
            return unsup("call through a value of non-function type '" + ins.extra + "'");
        if (ins.operands.size() - 1 != ps.size())
            return unsup("closure call arity mismatch");
        std::vector<VType> arg_types;
        arg_types.push_back(vt_simple(Kind::Ptr)); // env
        std::vector<char> ps_ref;
        for (auto& pt : ps) {
            ps_ref.push_back(pt.compare(0, 4, "ref ") == 0 ? 1
                             : pt.compare(0, 8, "mut_ref ") == 0 ? 2 : 0);
            VType vt = type_from_name(pt);
            if (!scalar_kind(vt.kind))
                return unsup("closure parameter of type '" + pt +
                             "' (native closures take scalar/str/closure/aggregate parameters only)");
            arg_types.push_back(ps_ref.back() ? vt_int(64) : vt);
        }
        VType rt = type_from_name(r.empty() ? "void" : r);
        if (rt.kind != Kind::Void && !scalar_kind(rt.kind))
            return unsup("closure returning '" + r +
                         "' (native closures return scalar/str/closure/aggregate values only)");
        if (!load_operand(ins.operands[0], vt_closure(ins.extra))) return false;
        stage_x0(29);                                     // box
        cmp_imm0(0);
        std::string l_ok = unique_label("clo_ok");
        jcc_label(1, l_ok);                               // ne ok
        panic_msg("called an empty closure (it was never assigned a value)");
        e().label(l_ok);
        load_slot(0, arg_temp(29));
        load_ptr_off(1, 0, 8);                            // x1 = env
        store_slot(arg_temp(0), 1);
        load_ptr_off(1, 0, 0);                            // x1 = fn ptr
        store_slot(arg_temp(30), 1);
        for (size_t i = 0; i < ps.size(); i++) {
            VType vt = type_from_name(ps[i]);
            if (ps_ref[i]) {
                if (!stage_ref_arg(ins.operands[i + 1], vt, (int)i + 1))
                    return false;
                continue;
            }
            if (!load_operand(ins.operands[i + 1], vt)) return false;
            if (vt.kind == Kind::Float) stage_d0((int)i + 1);
            else stage_x0((int)i + 1);
        }
        if (!call_staged("", arg_types, 30)) return false;
        if (!ins.dest.empty()) {
            if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
            if (rt.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
            if (rt.kind == Kind::Void) mov_imm64(0, 0);
            return store_dest(ins.dest, rt.known() ? rt : vt_int(64), false, owned_kind(rt.kind));
        }
        return true;
    }

    bool FnGenArm::emit_ret(const IRInstr& ins) {
        VType ret = sig.ret;
        if (ins.operands.empty() || ins.operands[0] == "void") {
            // Bare `return` default (see the x86_64 emitter):
            // zeroed aggregate block / empty str, never null.
            if (ret.kind == Kind::Agg) {
                mov_imm64(0, (uint64_t)(agg_block_words(cg.mod, ret.name) * 8));
                call_sym("xprt_env_alloc");
                stage_x0(31);
                release_all_owned_slots();
                release_lit_temps();
                load_slot(0, arg_temp(31));
            } else if (ret.kind == Kind::Str) {
                std::string empty = e().intern_rodata("", true);
                lea_sym(0, empty);
                call_sym("xprt_str_new");
                stage_x0(31);
                release_all_owned_slots();
                release_lit_temps();
                load_slot(0, arg_temp(31));
            } else {
                release_all_owned_slots();
                release_lit_temps();
                mov_imm64(0, 0);
                if (ret.kind == Kind::Float) {
                    stage_x0(31);
                    load_slot_d(0, arg_temp(31));
                }
            }
            epilogue();
            return true;
        }
        VType want = ret.known() && ret.kind != Kind::Void
            ? ret : operand_type(ins.operands[0]);
        if (fn.name == "main") want = vt_int(32);
        if (!load_operand(ins.operands[0], want)) return false;
        if (want.kind == Kind::Float) {
            stage_d0(31);
            release_all_owned_slots();
            load_slot_d(0, arg_temp(31));
        } else {
            if (owned_kind(want.kind)) copy_in_x0(want.kind);
            bool mv = want.kind == Kind::Agg &&
                      move_eligible(ins.operands[0]);
            if (want.kind == Kind::Agg && !mv &&
                !clone_agg_x0(want.name))
                return false;
            stage_x0(31);
            if (mv) consume_move_body(ins.operands[0]);
            release_all_owned_slots();
            release_lit_temps();
            load_slot(0, arg_temp(31));
        }
        epilogue();
        return true;
    }

    bool FnGenArm::emit_beam(const IRInstr& ins) {
        if (ins.operands.size() != 1) return unsup("beam with bad operands");
        VType t = operand_type(ins.operands[0]);
        if (t.kind == Kind::Unsupported) return unsup("beam of " + t.name);
        if (!t.known())
            return unsup("beam of value '" + ins.operands[0] +
                         "' whose type cannot be inferred");
        std::string sym; VType argt = t;
        switch (t.kind) {
            case Kind::Str: sym = "xprt_beam_str"; break;
            case Kind::Float: sym = "xprt_beam_float"; break;
            case Kind::Bool: sym = "xprt_beam_bool"; argt = vt_int(32); break;
            case Kind::Char: sym = "xprt_beam_char"; argt = vt_int(32); break;
            case Kind::Int:
                sym = (t.uns && t.width == 64) ? "xprt_beam_uint" : "xprt_beam_int";
                argt = vt_int(64);
                break;
            default: return unsup("beam of " + type_desc(t));
        }
        return emit_call(sym, {{ins.operands[0], argt}});
    }

    // dst += src in place (identical to x86_64).
    bool FnGenArm::emit_str_append_store(const std::string& src,
                               const std::string& dst) {
        Literal lit = parse_literal(src);
        if (lit.is_literal && lit.type.kind == Kind::Str &&
            lit.s.find('\0') == std::string::npos) {
            if (!load_operand(dst, vt_simple(Kind::Str))) return false;
            stage_x0(0);
            std::string sym = e().intern_rodata(lit.s, true);
            lea_sym(0, sym);
            stage_x0(1);
            mov_imm64(0, (uint64_t)lit.s.size());
            stage_x0(2);
            if (!call_staged("xprt_str_append_cstr",
                             {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
            return store_dest(dst, vt_simple(Kind::Str), true);
        }
        if (!load_operand(src, vt_simple(Kind::Str))) return false;
        stage_x0(1);
        if (!load_operand(dst, vt_simple(Kind::Str))) return false;
        stage_x0(0);
        if (!call_staged("xprt_str_append_assign",
                         {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
            return false;
        return store_dest(dst, vt_simple(Kind::Str), true);
    }

    bool FnGenArm::emit_store(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("store with bad operands");
        const std::string& src = ins.operands[0];
        const std::string& dst = ins.operands[1];
        VType dt = operand_type(dst);
        if (dt.kind == Kind::Unsupported) return unsup("store to " + dt.name);
        std::string op = ins.extra;
        if (op == "str_append") {
            // Append in place on the slot's own buffer (x86_64).
            return emit_str_append_store(src, dst);
        }
        bool compound = op == "+=" || op == "-=" || op == "*=" || op == "/=" ||
                        op == "%=" || op == "&=" || op == "|=" || op == "^=" ||
                        op == "<<=" || op == ">>=";
        if (!compound) {
            if (!dt.known()) dt = operand_type(src);
            if (!dt.known()) return unsup("store to '" + dst + "' of unknown type");
            // `self = value`: assign into the caller's block in
            // place (see the x86_64 emit_store).
            if (dst == "%self" && dt.kind == Kind::Agg) {
                if (!load_operand(src, dt)) return false;
                stage_x0(0);
                if (!load_operand(dst, dt)) return false;
                stage_x0(1);
                load_slot(0, arg_temp(1));           // x0 = dst block
                load_slot(1, arg_temp(0));           // x1 = src
                std::string rsym = e().intern_rodata(
                    agg_descriptor(cg.mod, dt.name), true);
                lea_sym(2, rsym);                    // x2 = desc
                call_sym("xprt_agg_assign");
                return true;
            }
            if (!load_operand(src, dt)) return false;
            bool mv = dt.kind == Kind::Agg && move_eligible(src);
            bool heap_copy = !mv &&
                (slot_outside_capsule(reg_name(dst)) ||
                 (!capsule_slots_.empty() &&
                  field_refs.count(reg_name(dst))));
            if (heap_copy) heap_push_x0();
            if (dt.kind == Kind::Agg && !mv && !clone_agg_x0(dt.name))
                return false;
            if (!store_dest(dst, dt)) return false;
            if (heap_copy) heap_pop_x0();
            if (mv) consume_move_body(src);
            return true;
        }
        VType ct = !ins.ty.empty() ? type_from_name(ins.ty) : dt;
        if (!ct.known()) ct = operand_type(src);
        if (ct.kind == Kind::Str && op == "+=")
            return emit_str_append_store(src, dst);
        IRInstr fake;
        fake.dest = dst;
        fake.operands = {dst, src};
        fake.ty = ins.ty;
        if (op == "+=") { fake.op = IROpcode::Add; fake.extra = "+"; }
        else if (op == "-=") { fake.op = IROpcode::Sub; fake.extra = "-"; }
        else if (op == "*=") { fake.op = IROpcode::Mul; fake.extra = "*"; }
        else if (op == "/=") { fake.op = IROpcode::Div; fake.extra = "/"; }
        else if (op == "%=") { fake.op = IROpcode::Mod; fake.extra = "%"; }
        else { fake.op = IROpcode::Add; fake.extra = op.substr(0, op.size() - 1); }
        return emit_arith(fake);
    }

    bool FnGenArm::emit_arith(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("arithmetic with bad operands");
        std::string op = ins.extra;
        bool bitwise = op == "&" || op == "|" || op == "^" || op == "<<" || op == ">>";
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        VType rt = operand_type(ins.dest);
        if (!ins.ty.empty()) rt = type_from_name(ins.ty);
        if (ins.op == IROpcode::Add && op == "+" &&
            (a.kind == Kind::Str || b.kind == Kind::Str || rt.kind == Kind::Str)) {
            if (!load_operand(ins.operands[0], vt_simple(Kind::Str))) return false;
            stage_x0(0);
            if (!load_operand(ins.operands[1], vt_simple(Kind::Str))) return false;
            stage_x0(1);
            if (!call_staged("xprt_str_concat",
                             {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
                return false;
            return store_dest(ins.dest, vt_simple(Kind::Str), false, true);
        }
        bool is_float = !bitwise &&
            (a.kind == Kind::Float || b.kind == Kind::Float || rt.kind == Kind::Float);
        if (is_float) {
            VType ft = rt.kind == Kind::Float ? rt : vt_float(a.f32 || b.f32);
            if (ins.op == IROpcode::Mod) {
                if (!load_operand(ins.operands[0], ft)) return false;
                stage_d0(0);
                if (!load_operand(ins.operands[1], ft)) return false;
                stage_d0(1);
                if (!call_staged("fmod", {vt_float(), vt_float()})) return false;
                if (ft.f32) { w(0x1E624000u); w(0x1E22C000u); }
                return store_dest(ins.dest, ft);
            }
            if (!load_operand(ins.operands[0], ft)) return false;
            stage_d0(0);
            if (!load_operand(ins.operands[1], ft)) return false;
            w(0x1E604001u);              // fmov d1, d0 (rhs)
            load_slot_d(0, arg_temp(0)); // d0 = lhs
            uint32_t base = ins.op == IROpcode::Add ? 0x1E602800u
                          : ins.op == IROpcode::Sub ? 0x1E603800u
                          : ins.op == IROpcode::Mul ? 0x1E600800u
                                                    : 0x1E601800u;
            w(base | (1 << 16) | (0 << 5) | 0); // fop d0, d0, d1
            if (ft.f32) { w(0x1E624000u); w(0x1E22C000u); }
            return store_dest(ins.dest, ft);
        }
        VType it = rt.kind == Kind::Int ? rt
                 : a.kind == Kind::Int ? a
                 : b.kind == Kind::Int ? b : vt_int(64);
        if (rt.kind == Kind::Char) it = vt_int(64);
        {
            // Immediate rhs + magic div/mod (identical to x86_64).
            Literal rb = parse_literal(ins.operands[1]);
            bool imm = rb.is_literal && rb.type.kind == Kind::Int;
            VType store_t0 = rt.known() ? rt : it;
            if (imm && (ins.op == IROpcode::Div || ins.op == IROpcode::Mod) &&
                it.width == 64 && !it.uns && rb.i != 0 && rb.i != 1 &&
                rb.i != -1) {
                if (!load_operand(ins.operands[0], it)) return false;
                mov_r(3, 0);                       // x3 = n
                DivMagic mg = div_magic_for(rb.i);
                mov_imm64(1, (uint64_t)mg.m);      // x1 = M
                w(0x9B407C00u | (1 << 16) | (0 << 5) | 0); // smulh x0,x0,x1
                if (rb.i > 0 && mg.m < 0) alu_r(0x8B000000u, 0, 0, 3);
                if (rb.i < 0 && mg.m > 0) alu_r(0xCB000000u, 0, 0, 3);
                if (mg.s > 0)
                    w(0x93400000u | (mg.s << 16) | (63 << 10) | 0);
                // asr x0, x0, #s (SBFM)
                w(0xD3400000u | (63 << 16) | (63 << 10) | (0 << 5) | 1);
                // lsr x1, x0, #63 (UBFM) — sign correction
                alu_r(0x8B000000u, 0, 0, 1);       // q
                if (ins.op == IROpcode::Mod) {
                    mov_r(1, 0);                   // x1 = q
                    mov_imm64(2, (uint64_t)rb.i);  // x2 = d
                    alu_r(0x9B007C00u, 1, 1, 2);   // x1 = q*d
                    alu_r(0xCB000000u, 0, 3, 1);   // r = n - q*d
                }
                return store_dest(ins.dest, store_t0);
            }
            if (imm && (ins.op == IROpcode::Add || ins.op == IROpcode::Sub ||
                        ins.op == IROpcode::Mul || bitwise)) {
                if (!load_operand(ins.operands[0], it)) return false;
                if (bitwise && (op == "<<" || op == ">>")) {
                    int cnt = (int)(rb.i & (it.width < 64
                                                ? it.width - 1 : 63));
                    if (op == "<<")
                        w(0xD3400000u | (((-cnt) & 63) << 16) |
                          ((63 - cnt) << 10) | 0); // lsl (UBFM)
                    else if (it.uns)
                        w(0xD3400000u | (cnt << 16) | (63 << 10) | 0);
                    else
                        w(0x93400000u | (cnt << 16) | (63 << 10) | 0);
                } else if (ins.op == IROpcode::Add && !bitwise) {
                    if (rb.i >= INT32_MIN && rb.i <= INT32_MAX)
                        add_imm(0, 0, (int32_t)rb.i);
                    else {
                        mov_imm64(1, (uint64_t)rb.i);
                        alu_r(0x8B000000u, 0, 0, 1);
                    }
                } else if (ins.op == IROpcode::Sub) {
                    if (rb.i >= INT32_MIN + 1 && rb.i <= INT32_MAX)
                        add_imm(0, 0, -(int32_t)rb.i);
                    else {
                        mov_imm64(1, (uint64_t)rb.i);
                        alu_r(0xCB000000u, 0, 0, 1);
                    }
                } else {
                    mov_imm64(1, (uint64_t)rb.i);
                    if (bitwise) {
                        if (op == "&") alu_r(0x8A000000u, 0, 0, 1);
                        else if (op == "|") alu_r(0xAA000000u, 0, 0, 1);
                        else alu_r(0xCA000000u, 0, 0, 1);
                    } else alu_r(0x9B007C00u, 0, 0, 1); // mul
                }
                if (store_t0.kind == Kind::Int)
                    extend_x0(store_t0.width, store_t0.uns);
                return store_dest(ins.dest, store_t0);
            }
        }
        if (!load_operand(ins.operands[0], it)) return false;
        stage_x0(0);
        if (!load_operand(ins.operands[1], it)) return false;
        mov_r(1, 0);                 // x1 = rhs
        load_slot(0, arg_temp(0));   // x0 = lhs
        if (bitwise) {
            if (op == "&") alu_r(0x8A000000u, 0, 0, 1);
            else if (op == "|") alu_r(0xAA000000u, 0, 0, 1);
            else if (op == "^") alu_r(0xCA000000u, 0, 0, 1);
            else {
                if (it.width < 64) {
                    mov_imm64(9, (uint64_t)(it.width - 1));
                    alu_r(0x8A000000u, 1, 1, 9); // and x1, x1, x9
                }
                uint32_t base = op == "<<" ? 0x9AC02000u
                              : it.uns ? 0x9AC02400u : 0x9AC02800u;
                alu_r(base, 0, 0, 1);
            }
        } else if (ins.op == IROpcode::Add) alu_r(0x8B000000u, 0, 0, 1);
        else if (ins.op == IROpcode::Sub) alu_r(0xCB000000u, 0, 0, 1);
        else if (ins.op == IROpcode::Mul) alu_r(0x9B007C00u, 0, 0, 1);
        else if (ins.op == IROpcode::Div || ins.op == IROpcode::Mod) {
            std::string l_ok = unique_label("div_ok");
            std::string l_panic = unique_label("div_zero");
            std::string l_overflow = unique_label("div_overflow");
            cmp_imm0(1);
            jcc_label(0, l_panic); // eq
            if (!it.uns) {
                std::string l_notmin = unique_label("div_notmin");
                mov_imm64(9, ~0ULL);
                cmp_r(1, 9);
                jcc_label(1, l_notmin); // ne
                uint64_t minv = it.width == 64 ? 0x8000000000000000ULL
                              : (uint64_t)(-(1LL << (it.width - 1)));
                mov_imm64(9, minv);
                cmp_r(0, 9);
                jcc_label(0, l_overflow); // eq
                e().label(l_notmin);
            }
            jmp_label(l_ok);
            e().label(l_panic);
            panic_msg("division by zero");
            e().label(l_overflow);
            panic_msg("division overflow");
            e().label(l_ok);
            if (ins.op == IROpcode::Div) {
                alu_r(it.uns ? 0x9AC00800u : 0x9AC00C00u, 0, 0, 1);
            } else {
                alu_r(it.uns ? 0x9AC00800u : 0x9AC00C00u, 9, 0, 1);
                w(0x9B008000u | (9 << 16) | (1 << 5) | 0); // msub x0, x1, x9, x0
            }
        }
        if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
        VType dt = rt.known() ? rt : it;
        return store_dest(ins.dest, dt);
    }

    bool FnGenArm::emit_compare(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("comparison with bad operands");
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        if (a.kind == Kind::Agg || b.kind == Kind::Agg) {
            VType at = a.kind == Kind::Agg ? a : b;
            if (!load_operand(ins.operands[0], at)) return false;
            stage_x0(0);
            if (!load_operand(ins.operands[1], at)) return false;
            stage_x0(1);
            load_slot(0, arg_temp(0));
            load_slot(1, arg_temp(1));
            std::string rsym = e().intern_rodata(
                agg_descriptor(cg.mod, at.name), true);
            lea_sym(2, rsym);                    // x2 = desc
            bool eq_op = ins.op == IROpcode::Eq || ins.op == IROpcode::Ne;
            call_sym(eq_op ? "xprt_agg_eq" : "xprt_agg_cmp");
            extend_x0(32, false);
            if (eq_op) {
                if (ins.op == IROpcode::Ne) {
                    mov_imm64(1, 1);
                    alu_r(0xCA000000u, 0, 0, 1);     // eor x0, x0, x1
                }
            } else {
                cmp_imm0(0);
                int cond = ins.op == IROpcode::Lt ? 11 : ins.op == IROpcode::Le ? 13
                         : ins.op == IROpcode::Gt ? 12 : 10;
                cset(0, cond);
            }
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        if (a.kind == Kind::Str || b.kind == Kind::Str) {
            auto norm = [](const std::string& o) {
                if (!o.empty() && o[0] != '%' && !parse_literal(o).is_literal)
                    return std::string("std::string(\"") + o + "\")";
                return o;
            };
            if (!load_operand(norm(ins.operands[0]), vt_simple(Kind::Str)))
                return false;
            stage_x0(0);
            if (!load_operand(norm(ins.operands[1]), vt_simple(Kind::Str)))
                return false;
            stage_x0(1);
            if (!call_staged("xprt_str_cmp",
                             {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
                return false;
            extend_x0(32, false);
            cmp_imm0(0);
            int cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                     : ins.op == IROpcode::Lt ? 11 : ins.op == IROpcode::Le ? 13
                     : ins.op == IROpcode::Gt ? 12 : 10;
            cset(0, cond);
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        bool is_float = a.kind == Kind::Float || b.kind == Kind::Float;
        int cond;
        if (is_float) {
            VType ft = vt_float(a.f32 || b.f32);
            if (!load_operand(ins.operands[0], ft)) return false;
            stage_d0(0);
            if (!load_operand(ins.operands[1], ft)) return false;
            w(0x1E604001u);              // fmov d1, d0
            load_slot_d(0, arg_temp(0));
            w(0x1E602000u | (1 << 16));  // fcmp d0, d1
            cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                 : ins.op == IROpcode::Lt ? 4 : ins.op == IROpcode::Le ? 9
                 : ins.op == IROpcode::Gt ? 12 : 10;
        } else {
            VType it = a.kind == Kind::Int ? a : b.kind == Kind::Int ? b : vt_int(64);
            if (!load_operand(ins.operands[0], it)) return false;
            stage_x0(0);
            if (!load_operand(ins.operands[1], it)) return false;
            mov_r(1, 0);
            load_slot(0, arg_temp(0));
            cmp_r(0, 1);
            bool uns = it.uns;
            cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                 : ins.op == IROpcode::Lt ? (uns ? 3 : 11)
                 : ins.op == IROpcode::Le ? (uns ? 9 : 13)
                 : ins.op == IROpcode::Gt ? (uns ? 8 : 12)
                                          : (uns ? 2 : 10);
        }
        cset(0, cond);
        return store_dest(ins.dest, vt_simple(Kind::Bool));
    }

    bool FnGenArm::emit_coll(const IRInstr& ins) {
        std::string method = ins.extra.substr(ins.extra.find(':') + 1);
        if (ins.operands.empty()) return unsup("collection method with no receiver");
        VType rt = operand_type(ins.operands[0]);
        if (rt.kind != Kind::Agg)
            return unsup("collection method '" + method + "' on " + type_desc(rt));
        AggLayout L = agg_layout(cg.mod, rt.name);
        if (L.kind != "Vec" && L.kind != "Map" && L.kind != "Set")
            return unsup("collection method '" + method + "' on '" + rt.name + "'");
        std::vector<VType> arg_types;
        auto elem_t = [&] { return L.args.empty() ? vt_int(64)
                                                  : type_from_name(L.args[0]); };
        auto val_t = [&] { return L.args.size() < 2 ? vt_int(64)
                                                    : type_from_name(L.args[1]); };
        bool copy_arg2 = false;
        if (method == "push" || method == "add") {
            arg_types = {elem_t()}; copy_arg2 = true;
        } else if (method == "get" || method == "at" ||
                   method == "get_unchecked" || method == "at_unchecked" ||
                   method == "remove_at") {
            arg_types = {L.kind == "Map" ? elem_t() : vt_int(64)};
        } else if (method == "set") {
            arg_types = L.kind == "Map" ? std::vector<VType>{elem_t(), val_t()}
                                        : std::vector<VType>{vt_int(64), elem_t()};
            copy_arg2 = true;
        } else if (method == "get_or") {
            arg_types = {elem_t(), val_t()}; copy_arg2 = true;
        } else if (method == "has" || method == "remove") {
            arg_types = {elem_t()};
        } else if (method == "reserve") {
            arg_types = {vt_int(64)};
        }
        if (ins.operands.size() - 1 != arg_types.size() &&
            !(method == "len" || method == "size" || method == "pop" ||
              method == "clear" || method == "is_empty" ||
              method == "first" || method == "last" ||
              method == "keys" || method == "values" || method == "to_vec"))
            return unsup("collection method '" + method + "' with " +
                         std::to_string(ins.operands.size() - 1) + " arguments");
        if (!load_operand(ins.operands[0], rt)) return false;
        cmp_imm0(0);
        std::string l_ok = unique_label("coll_ok");
        std::string l_ready = unique_label("coll_ready");
        jcc_label(1, l_ok); // ne
        if (!clone_agg_x0(rt.name)) return false;   // empty shape
        stage_x0(20);
        if (is_reg(ins.operands[0])) {
            load_slot(0, arg_temp(20));
            if (!store_dest(ins.operands[0], rt)) return false;
        }
        jmp_label(l_ready);
        e().label(l_ok);
        stage_x0(20);
        e().label(l_ready);
        for (size_t i = 0; i < arg_types.size(); i++) {
            VType at = arg_types[i];
            if (!load_operand(ins.operands[i + 1], at)) return false;
            if (at.kind == Kind::Float) stage_d0(21 + (int)i);
            else {
                bool is_value = copy_arg2 &&
                    ((method == "push" || method == "add") ||
                     (method == "set" && (i == 1 || L.kind == "Map")) ||
                     (method == "get_or" && i == 1));
                bool mv = is_value && at.kind == Kind::Agg &&
                          move_eligible(ins.operands[i + 1]);
                bool heap_copy = is_value && !mv &&
                    slot_outside_capsule(
                        reg_name(ins.operands[0]));
                if (heap_copy) heap_push_x0();
                if (is_value && !mv && !copy_word_x0(at)) return false;
                if (heap_copy) heap_pop_x0();
                stage_x0(21 + (int)i);
                if (mv) consume_move_body(ins.operands[i + 1]);
            }
        }
        if (L.kind == "Vec" &&
            (method == "push" || method == "get" || method == "at" ||
             method == "get_unchecked" || method == "at_unchecked" ||
             method == "len" || method == "size" || method == "is_empty")) {
            // Inline Vec hot paths (identical to x86_64).
            VType dest_t2 = call_ret_type(ins);
            if (method == "len" || method == "size" ||
                method == "is_empty") {
                load_slot(0, arg_temp(20));
                load_ptr_off(0, 0, 8);           // len
                if (method == "is_empty") { cmp_imm0(0); cset(0, 0); }
            } else if (method == "get" || method == "at" ||
                       method == "get_unchecked" ||
                       method == "at_unchecked") {
                bool unchecked = method == "get_unchecked" ||
                                 method == "at_unchecked";
                std::string l_panic = unique_label("vec_get_oob");
                std::string l_done = unique_label("vec_get_done");
                load_slot(1, arg_temp(20));      // x1 = vec
                load_slot(2, arg_temp(21));      // x2 = idx
                if (!unchecked) {
                    load_ptr_off(0, 1, 8);       // x0 = len
                    cmp_r(2, 0);
                    jcc_label(2, l_panic);       // hs (catches < 0)
                }
                load_ptr_off(0, 1, 0);           // data
                load_indexed(0, 0, 2);           // data[idx]
                if (!unchecked) {
                    jmp_label(l_done);
                    e().label(l_panic);
                    panic_msg("Vec.get: index out of range");
                    e().label(l_done);
                }
            } else { // push
                std::string l_slow = unique_label("vec_push_slow");
                std::string l_done = unique_label("vec_push_done");
                load_slot(1, arg_temp(20));      // x1 = vec
                load_ptr_off(0, 1, 8);           // x0 = len
                load_ptr_off(2, 1, 16);          // x2 = cap
                cmp_r(0, 2);
                jcc_label(2, l_slow);            // hs: grow
                load_ptr_off(3, 1, 0);           // x3 = data
                load_slot(4, arg_temp(21));      // x4 = value
                store_indexed(3, 0, 4);          // data[len] = value
                add_imm(0, 0, 1);
                store_ptr_off(1, 8, 0);
                jmp_label(l_done);
                e().label(l_slow);
                load_slot(0, arg_temp(20)); stage_x0(0);
                load_slot(0, arg_temp(21)); stage_x0(1);
                if (!call_staged("xprt_vec_push",
                                 {vt_int(64), vt_int(64)}))
                    return false;
                e().label(l_done);
                mov_imm64(0, 0);
            }
            if (!ins.dest.empty()) {
                VType st = dest_t2.known() ? dest_t2 : vt_int(64);
                if (st.kind == Kind::Float) w(0x9E670000u);
                return store_dest(ins.dest, st);
            }
            return true;
        }
        load_slot(0, arg_temp(20)); stage_x0(0);
        for (size_t i = 0; i < arg_types.size(); i++) {
            load_slot(0, arg_temp(21 + (int)i));
            stage_x0(1 + (int)i);
        }
        std::vector<VType> call_types(arg_types.size() + 1, vt_int(64));
        VType dest_t = call_ret_type(ins);
        std::string sym;
        bool void_result = false;
        bool returns_arg = false;
        if (L.kind == "Vec") {
            if (method == "push") { sym = "xprt_vec_push"; void_result = true; }
            else if (method == "get" || method == "at") sym = "xprt_vec_get";
            else if (method == "set") { sym = "xprt_vec_set"; returns_arg = true; }
            else if (method == "len" || method == "size") sym = "xprt_vec_len";
            else if (method == "pop") sym = "xprt_vec_pop";
            else if (method == "clear") { sym = "xprt_vec_clear"; void_result = true; }
            else if (method == "reserve") { sym = "xprt_vec_reserve"; void_result = true; }
            else if (method == "is_empty") sym = "xprt_vec_len";
            else if (method == "remove_at") sym = "xprt_vec_remove_at";
            else if (method == "first" || method == "last") {
                if (!call_staged("xprt_vec_len", {vt_int(64)})) return false;
                if (method == "last") add_imm(0, 0, -1);
                else mov_imm64(0, 0);
                stage_x0(1);
                sym = "xprt_vec_get";
                call_types = {vt_int(64), vt_int(64)};
            }
        } else if (L.kind == "Map") {
            if (method == "set") { sym = "xprt_hmap_set"; returns_arg = true; }
            else if (method == "get") sym = "xprt_hmap_get";
            else if (method == "get_or") sym = "xprt_hmap_get_or";
            else if (method == "has") sym = "xprt_hmap_has";
            else if (method == "remove") sym = "xprt_hmap_remove";
            else if (method == "len" || method == "size") sym = "xprt_hmap_len";
            else if (method == "clear") { sym = "xprt_hmap_clear"; void_result = true; }
            else if (method == "is_empty") sym = "xprt_hmap_len";
            else if (method == "keys") sym = "xprt_hmap_keys";
            else if (method == "values") sym = "xprt_hmap_values";
        } else {
            if (method == "add") sym = "xprt_hset_add";
            else if (method == "has") sym = "xprt_hset_has";
            else if (method == "remove") sym = "xprt_hset_remove";
            else if (method == "len" || method == "size") sym = "xprt_hset_len";
            else if (method == "clear") { sym = "xprt_hset_clear"; void_result = true; }
            else if (method == "is_empty") sym = "xprt_hset_len";
            else if (method == "to_vec") sym = "xprt_hset_to_vec";
        }
        if (sym.empty())
            return unsup("collection method '" + method + "' on '" + rt.name + "'");
        // Displaced-element freeing (identical to x86_64).
        {
            std::vector<std::string> descs;
            auto elem_desc = [&] {
                return agg_descriptor(cg.mod,
                                      L.args.empty() ? "int" : L.args[0]);
            };
            auto val_desc = [&] {
                return agg_descriptor(cg.mod,
                                      L.args.size() < 2 ? "int" : L.args[1]);
            };
            if (sym == "xprt_vec_set") { sym = "xprt_vec_set_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_vec_clear") { sym = "xprt_vec_clear_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_hmap_set") { sym = "xprt_hmap_set_free"; descs = {elem_desc(), val_desc()}; }
            else if (sym == "xprt_hmap_remove") { sym = "xprt_hmap_remove_free"; descs = {elem_desc(), val_desc()}; }
            else if (sym == "xprt_hmap_clear") { sym = "xprt_hmap_clear_free"; descs = {elem_desc(), val_desc()}; }
            else if (sym == "xprt_hset_add") { sym = "xprt_hset_add_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_hset_remove") { sym = "xprt_hset_remove_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_hset_clear") { sym = "xprt_hset_clear_free"; descs = {elem_desc()}; }
            for (auto& d : descs) {
                std::string rsym = e().intern_rodata(d, true);
                lea_sym(0, rsym);
                stage_x0((int)call_types.size());
                call_types.push_back(vt_int(64));
            }
        }
        if (!call_staged(sym, call_types)) return false;
        if (method == "is_empty") {
            cmp_imm0(0); cset(0, 0); // eq
        }
        if (dest_t.kind == Kind::Bool && method != "is_empty") {
            extend_x0(32, false);
            cmp_imm0(0); cset(0, 1); // ne
        }
        if (returns_arg) load_slot(0, arg_temp(2));
        if (void_result) mov_imm64(0, 0);
        if (!ins.dest.empty()) {
            VType st = dest_t.known() ? dest_t : vt_int(64);
            if (st.kind == Kind::Float) w(0x9E670000u); // fmov d0, x0
            return store_dest(ins.dest, st);
        }
        return true;
    }

    // v[i] += rhs / v[i] = v[i] + rhs (identical to x86_64).
    bool FnGenArm::emit_str_append_at(const IRInstr& ins) {
        if (ins.operands.size() != 3)
            return unsup("string append-at with bad operands");
        VType rt = operand_type(ins.operands[0]);
        if (rt.kind != Kind::Agg)
            return unsup("string append-at on " + type_desc(rt));
        if (!load_operand(ins.operands[0], rt)) return false;
        cmp_imm0(0);
        std::string l_ok = unique_label("append_at_ok");
        std::string l_ready = unique_label("append_at_ready");
        jcc_label(1, l_ok); // ne
        if (!clone_agg_x0(rt.name)) return false;
        stage_x0(20);
        if (is_reg(ins.operands[0])) {
            load_slot(0, arg_temp(20));
            if (!store_dest(ins.operands[0], rt)) return false;
        }
        jmp_label(l_ready);
        e().label(l_ok);
        stage_x0(20);
        e().label(l_ready);
        if (!load_operand(ins.operands[1], vt_int(64))) return false;
        stage_x0(21);
        if (!load_operand(ins.operands[2], vt_simple(Kind::Str)))
            return false;
        stage_x0(22);
        std::string l_panic = unique_label("append_at_oob");
        std::string l_in = unique_label("append_at_in");
        load_slot(1, arg_temp(20));
        load_slot(2, arg_temp(21));
        load_ptr_off(0, 1, 8);
        cmp_r(2, 0);
        jcc_label(2, l_panic); // hs
        jmp_label(l_in);
        e().label(l_panic);
        panic_msg("Vec.set: index out of range");
        e().label(l_in);
        load_slot(1, arg_temp(20));
        load_slot(2, arg_temp(21));
        load_ptr_off(0, 1, 0);
        load_indexed(0, 0, 2);
        stage_x0(0);
        load_slot(0, arg_temp(22)); stage_x0(1);
        if (!call_staged("xprt_str_append_assign",
                         {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
            return false;
        stage_x0(23);
        load_slot(1, arg_temp(20));
        load_slot(2, arg_temp(21));
        load_ptr_off(3, 1, 0);           // x3 = data
        load_slot(4, arg_temp(23));      // x4 = word
        store_indexed(3, 2, 4);
        load_slot(0, arg_temp(23));
        if (!ins.dest.empty())
            return store_dest(ins.dest, vt_simple(Kind::Str));
        return true;
    }

    // Extern call with a forge parameter and/or return
    // (struct-by-value FFI, AAPCS64): HFA in s/d registers,
    // <=16-byte composites in x registers (whole struct on the
    // stack when registers run out), >16 bytes by pointer to a
    // copy, >16-byte return through x8 (sret). Marshal through
    // C-layout buffers like the x86_64 path; buffer pointers in
    // arg temps 48.. (params), 60 (return buffer), 61 (block).
    bool FnGenArm::emit_extern_struct_call(const IRInstr& ins, const FnSig& csig,
                                 const IRFunction& cfn,
                                 const std::string& sym) {
        auto is_hfa = [](const FfiLayout& L) {
            if (L.fields.empty() || L.fields.size() > 4) return false;
            for (auto& f : L.fields)
                if (!f.is_float || f.f32 != L.fields[0].f32) return false;
            return true;
        };
        std::vector<FfiLayout> layouts(csig.params.size());
        for (size_t i = 0; i < csig.params.size(); i++) {
            if (csig.params[i].kind != Kind::Agg) continue;
            layouts[i] = ffi_layout(cg.mod, csig.params[i].name);
            if (!layouts[i].ok)
                return unsup("extern pulse '" + ins.extra +
                             "' taking aggregate parameter of type '" +
                             csig.params[i].name + "' (no C ABI layout)");
        }
        bool ret_agg = csig.ret.kind == Kind::Agg;
        FfiLayout ret_layout;
        if (ret_agg) {
            ret_layout = ffi_layout(cg.mod, csig.ret.name);
            if (!ret_layout.ok)
                return unsup("extern pulse '" + ins.extra +
                             "' returning aggregate of type '" +
                             csig.ret.name + "' (no C ABI layout)");
        }
        auto alloc_buf = [&](int size, int temp) {
            mov_imm64(0, (uint64_t)((size + 7) / 8 * 8));
            call_sym("xprt_env_alloc");
            stage_x0(temp);
        };
        auto free_buf = [&](int temp) {
            load_slot(0, arg_temp(temp));
            call_sym("xprt_env_release");
        };
        for (size_t i = 0; i < csig.params.size(); i++) {
            if (csig.params[i].kind != Kind::Agg) continue;
            alloc_buf(layouts[i].size, 48 + (int)i);
            if (!load_operand(ins.operands[i], csig.params[i]))
                return false;
            stage_x0(0);
            std::string dsym = e().intern_rodata(layouts[i].desc, true);
            lea_sym(0, dsym);
            stage_x0(1);
            load_slot(0, arg_temp(48 + (int)i));
            stage_x0(2);
            if (!call_staged("xprt_ffi_pack",
                             {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
        }
        bool ret_sret = ret_agg && ret_layout.size > 16 &&
                        !is_hfa(ret_layout);
        if (ret_agg) alloc_buf(ret_layout.size, 60);
        std::vector<VType> arg_types;
        std::vector<bool> force_stack;
        int stage = 0, n_int = 0, n_float = 0;
        auto push_stage = [&](VType t, bool force) {
            arg_types.push_back(t);
            force_stack.push_back(force);
            stage++;
        };
        for (size_t i = 0; i < csig.params.size(); i++) {
            VType pt = csig.params[i];
            bool is_ref = i < csig.param_ref.size() && csig.param_ref[i];
            if (pt.kind == Kind::Agg && !is_ref) {
                const FfiLayout& L = layouts[i];
                if (is_hfa(L)) {
                    int cnt = (int)L.fields.size();
                    bool memory = n_float + cnt > 8;
                    if (!memory) n_float += cnt;
                    for (int k = 0; k < cnt; k++) {
                        if (stage > 30)
                            return unsup("extern call with too many "
                                         "expanded struct arguments");
                        load_slot(1, arg_temp(48 + (int)i));
                        int off = L.fields[k].off;
                        if (L.fields[k].f32) {
                            // ldr w0, [x1, #off]
                            w(0xB9400000u | ((uint32_t)(off / 4) << 10) |
                              (1 << 5) | 0);
                        } else {
                            load_ptr_off(0, 1, off);
                        }
                        stage_x0(stage);
                        push_stage(vt_float(L.fields[k].f32), memory);
                    }
                } else if (L.size > 16) {
                    load_slot(0, arg_temp(48 + (int)i));
                    stage_x0(stage);
                    push_stage(vt_int(64), false);
                    n_int++;
                } else {
                    int words = (L.size + 7) / 8;
                    bool memory = n_int + words > 8;
                    if (!memory) n_int += words;
                    for (int k = 0; k < words; k++) {
                        if (stage > 30)
                            return unsup("extern call with too many "
                                         "expanded struct arguments");
                        load_slot(1, arg_temp(48 + (int)i));
                        load_ptr_off(0, 1, k * 8);
                        stage_x0(stage);
                        push_stage(vt_int(64), memory);
                    }
                }
            } else if (is_ref) {
                if (pt.kind == Kind::Str || pt.kind == Kind::Agg ||
                    pt.kind == Kind::Closure)
                    return unsup("extern pulse '" + ins.extra +
                                 "' taking a ref/mut_ref parameter of "
                                 "type '" + cfn.params[i].type_name +
                                 "' (no C ABI)");
                if (!stage_ref_arg(ins.operands[i], pt, stage))
                    return false;
                push_stage(vt_int(64), false);
                n_int++;
            } else if (pt.kind == Kind::Str) {
                if (!load_operand(ins.operands[i], pt)) return false;
                call_sym("xprt_str_cstr");
                stage_x0(stage);
                push_stage(vt_int(64), false);
                n_int++;
            } else {
                if (!load_operand(ins.operands[i], pt)) return false;
                if (pt.kind == Kind::Float) {
                    if (pt.f32) w(0x1E624000u); // fcvt s0, d0
                    stage_d0(stage);
                    push_stage(pt, false);
                    n_float++;
                } else {
                    stage_x0(stage);
                    push_stage(pt, false);
                    n_int++;
                }
            }
            if (stage > 31)
                return unsup("extern call with too many expanded "
                             "struct arguments");
        }
        if (ret_sret) load_slot(8, arg_temp(60)); // x8 = sret
        if (!call_staged(sym, arg_types, -1, force_stack)) return false;
        auto free_params = [&]() {
            for (size_t i = 0; i < csig.params.size(); i++)
                if (csig.params[i].kind == Kind::Agg) free_buf(48 + (int)i);
        };
        if (ret_agg) {
            if (!ret_sret) {
                if (is_hfa(ret_layout)) {
                    for (size_t k = 0; k < ret_layout.fields.size(); k++) {
                        load_slot(1, arg_temp(60));
                        int off = ret_layout.fields[k].off;
                        if (ret_layout.fields[k].f32) {
                            // str sK, [x1, #off]
                            w(0xBD000000u | ((uint32_t)(off / 4) << 10) |
                              (1 << 5) | (uint32_t)k);
                        } else {
                            // str dK, [x1, #off]
                            w(0xFD000000u | ((uint32_t)(off / 8) << 10) |
                              (1 << 5) | (uint32_t)k);
                        }
                    }
                } else {
                    int words = (ret_layout.size + 7) / 8;
                    for (int k = 0; k < words; k++) {
                        stage_x0(62 + k); // x0, then x1 via mov below
                        if (k == 0) mov_r(0, 1);
                    }
                    for (int k = 0; k < words; k++) {
                        load_slot(1, arg_temp(60));
                        load_slot(0, arg_temp(62 + k));
                        store_ptr_off(1, k * 8, 0);
                    }
                }
            }
            mov_imm64(0, 0);
            std::string adesc = agg_descriptor(cg.mod, csig.ret.name);
            std::string asym = e().intern_rodata(adesc, true);
            lea_sym(1, asym);
            call_sym("xprt_agg_clone");
            stage_x0(61);
            load_slot(0, arg_temp(60));
            stage_x0(0);
            std::string dsym = e().intern_rodata(ret_layout.desc, true);
            lea_sym(0, dsym);
            stage_x0(1);
            load_slot(0, arg_temp(61));
            stage_x0(2);
            if (!call_staged("xprt_ffi_unpack",
                             {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
            free_buf(60);
            free_params();
            if (ins.dest.empty()) {
                load_slot(0, arg_temp(61));
                // free the fresh block (agg descriptor)
                std::string fdesc = agg_descriptor(cg.mod, csig.ret.name);
                std::string fsym = e().intern_rodata(fdesc, true);
                lea_sym(1, fsym);
                call_sym("xprt_agg_free");
                return true;
            }
            load_slot(0, arg_temp(61));
            return store_dest(ins.dest, csig.ret, false, true);
        }
        VType rt = csig.ret;
        if (rt.kind == Kind::Str) call_sym("xprt_str_new");
        if (rt.kind == Kind::Float && rt.f32) w(0x1E22C000u); // fcvt d0, s0
        if (rt.kind == Kind::Float) stage_d0(62);
        else stage_x0(62);
        free_params();
        if (ins.dest.empty()) return true;
        if (rt.kind == Kind::Float) load_slot_d(0, arg_temp(62));
        else load_slot(0, arg_temp(62));
        if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
        if (rt.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
        if (rt.kind == Kind::Void) mov_imm64(0, 0);
        return store_dest(ins.dest, rt.known() ? rt : vt_int(64),
                          false, owned_kind(rt.kind));
    }

    bool FnGenArm::emit_call_instr(const IRInstr& ins) {
        const std::string& callee = ins.extra;
        if (callee == "$str_append_at" || callee == "$str_append_at_ptr")
            return emit_str_append_at(ins);
        if (callee.rfind("$coll", 0) == 0) return emit_coll(ins);
        if (callee.rfind("$tuple", 0) == 0)
            return unsup("tuple operation '" + callee + "'");
        if (callee == "$cast") {
            if (ins.operands.size() != 1) return unsup("cast with bad operands");
            VType target = type_from_name(ins.ty);
            if (!target.known() || target.kind == Kind::Unsupported)
                return unsup("cast to '" + ins.ty + "'");
            VType from = !ins.from_ty.empty() ? type_from_name(ins.from_ty)
                                              : operand_type(ins.operands[0]);
            if (!load_operand(ins.operands[0], from)) return false;
            if (!convert(from, target)) return false;
            return store_dest(ins.dest, target);
        }
        if (callee == "xp_to_string") {
            if (ins.operands.size() != 1) return unsup("f-string conversion with bad operands");
            VType t = operand_type(ins.operands[0]);
            if (!t.known()) return unsup("f-string interpolation of value '" +
                                         ins.operands[0] + "' whose type cannot be inferred");
            if (t.kind == Kind::Str) {
                if (!load_operand(ins.operands[0], t)) return false;
                return store_dest(ins.dest, t);
            }
            std::string sym; VType argt = t;
            switch (t.kind) {
                case Kind::Float: sym = "xprt_str_from_float"; break;
                case Kind::Bool: sym = "xprt_str_from_bool"; argt = vt_int(32); break;
                case Kind::Char: sym = "xprt_str_from_char"; argt = vt_int(32); break;
                case Kind::Int:
                    sym = (t.uns && t.width == 64) ? "xprt_str_from_uint"
                                                   : "xprt_str_from_int";
                    argt = vt_int(64); break;
                default: return unsup("f-string interpolation of " + type_desc(t));
            }
            if (!emit_call(sym, {{ins.operands[0], argt}})) return false;
            return store_dest(ins.dest, vt_simple(Kind::Str), false, true);
        }
        if (callee.rfind("xp_str_", 0) == 0) {
            std::string sym = "xprt_" + callee.substr(3);
            std::vector<std::pair<std::string, VType>> args;
            args.push_back({ins.operands[0], vt_simple(Kind::Str)});
            for (size_t i = 1; i < ins.operands.size(); i++)
                args.push_back({ins.operands[i], vt_int(64)});
            if (!emit_call(sym, args)) return false;
            VType rt = call_ret_type(ins);
            if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
            return store_dest(ins.dest, rt, false, rt.kind == Kind::Str);
        }
        if (callee == "iter_has_next") {
            if (ins.operands.size() != 2) return unsup("for-loop bound check with bad operands");
            IRInstr fake; fake.op = IROpcode::Lt; fake.dest = ins.dest;
            fake.operands = ins.operands; fake.extra = "<";
            return emit_compare(fake);
        }
        if (callee == "panic") {
            if (ins.operands.size() != 1) return unsup("panic with bad operands");
            if (!emit_call("xprt_panic", {{ins.operands[0], vt_simple(Kind::Str)}}))
                return false;
            w(0xD4200020u);
            if (!ins.dest.empty()) {
                mov_imm64(0, 0);
                VType t = operand_type(ins.dest);
                return store_dest(ins.dest, t.known() ? t : vt_int(64));
            }
            return true;
        }
        auto it = cg.fns.find(callee);
        if (it == cg.fns.end())
            return unsup("call to unknown pulse '" + callee + "'");
        const FnSig& csig = it->second;
        const IRFunction& cfn = *csig.fn;
        if (csig.ret.kind == Kind::Unsupported)
            return unsup("call to pulse '" + callee + "' returning '" + csig.ret.name + "'");
        if (ins.operands.size() != csig.params.size())
            return unsup("call to pulse '" + callee + "' with " +
                         std::to_string(ins.operands.size()) + " arguments but it takes " +
                         std::to_string(csig.params.size()));
        for (size_t i = 0; i < csig.params.size(); i++)
            if (csig.params[i].kind == Kind::Unsupported)
                return unsup("call to pulse '" + callee + "' whose parameter '" +
                             cfn.params[i].name + "' has type '" + csig.params[i].name + "'");
        std::string sym;
        bool extern_str_wrap = false;
        if (!cfn.blocks.empty()) {
            sym = mangle(callee);
        } else if (cfn.is_extern) {
            sym = callee;
            extern_str_wrap = true;
            if (csig.ret.kind == Kind::Closure)
                return unsup("extern pulse '" + callee +
                             "' returning a closure (no C ABI)");
            for (size_t i = 0; i < csig.params.size(); i++)
                if (csig.params[i].kind == Kind::Closure &&
                    !xphage::fntype::is_c_callback_type(csig.params[i].name))
                    return unsup("extern pulse '" + callee +
                                 "' taking a closure parameter of type '" +
                                 csig.params[i].name +
                                 "' (only pulse() -> int crosses, as a task box)");
        } else if (Codegen::is_libm_helper(callee)) {
            sym = callee;
        } else {
            return unsup("call to signature-only pulse '" + callee +
                         "' (no native implementation mapped)");
        }
        if (callee.rfind("xp_agg_box__", 0) == 0 ||
            callee.rfind("xp_agg_unbox__", 0) == 0 ||
            callee.rfind("xp_agg_box_free__", 0) == 0) {
            // EchoAgg<T> intrinsics (see x86 path).
            if (!load_operand(ins.operands[0],
                              callee.rfind("xp_agg_box__", 0) == 0
                                  ? csig.params[0] : vt_int(64)))
                return false;
            if (callee.rfind("xp_agg_box_free__", 0) == 0) {
                free_agg_x0(csig.params[1].name);
                mov_imm64(0, 0);
                if (!ins.dest.empty())
                    return store_dest(ins.dest, vt_int(64), false);
                return true;
            }
            std::string t = callee.rfind("xp_agg_unbox__", 0) == 0
                ? csig.ret.name : csig.params[0].name;
            if (!clone_agg_x0(t)) return false;
            if (!ins.dest.empty()) {
                if (callee.rfind("xp_agg_unbox__", 0) == 0)
                    return store_dest(ins.dest, csig.ret, false, true);
                return store_dest(ins.dest, vt_int(64), false);
            }
            return true;
        }
        if (cfn.is_extern) {
            bool any_agg = csig.ret.kind == Kind::Agg;
            for (auto& pt : csig.params)
                if (pt.kind == Kind::Agg) any_agg = true;
            if (any_agg)
                return emit_extern_struct_call(ins, csig, cfn, sym);
        }
        if ((int)ins.operands.size() > 24)
            return unsup("call with more than 24 arguments");
        std::vector<VType> arg_types;
        for (size_t i = 0; i < ins.operands.size(); i++) {
            VType pt = csig.params[i];
            bool is_ref = i < csig.param_ref.size() && csig.param_ref[i];
            if (is_ref && cfn.is_extern &&
                (pt.kind == Kind::Str || pt.kind == Kind::Agg ||
                 pt.kind == Kind::Closure))
                return unsup("extern pulse '" + callee +
                             "' taking a ref/mut_ref parameter of type '" +
                             cfn.params[i].type_name + "' (no C ABI)");
            if (is_ref) {
                if (!stage_ref_arg(ins.operands[i], pt, (int)i)) return false;
                arg_types.push_back(vt_int(64));
            } else if (extern_str_wrap && pt.kind == Kind::Str) {
                if (!load_operand(ins.operands[i], pt)) return false;
                // x0 already holds the XpStr*: call directly.
                // Staging it in arg_temp(0) first (the previous
                // shape) overwrote the already-staged first
                // argument, so an extern with two str parameters
                // (xprt_crypt_hash) received the second handle
                // where the first const char* belonged.
                call_sym("xprt_str_cstr"); // x0 = const char*
                stage_x0((int)i);
                arg_types.push_back(vt_int(64));
            } else {
                if (!load_operand(ins.operands[i], pt)) return false;
                if (pt.kind == Kind::Float) {
                    if (cfn.is_extern && pt.f32) w(0x1E624000u);
                    stage_d0((int)i);
                } else stage_x0((int)i);
                arg_types.push_back(pt);
            }
        }
        if (!call_staged(sym, arg_types)) return false;
        if (!ins.dest.empty()) {
            VType rt = csig.ret;
            if (extern_str_wrap && rt.kind == Kind::Str) {
                call_sym("xprt_str_new"); // x0 = const char* -> XpStr*
            }
            if (cfn.is_extern && rt.kind == Kind::Float && rt.f32)
                w(0x1E22C000u); // fcvt d0, s0
            if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
            if (rt.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
            if (rt.kind == Kind::Void) mov_imm64(0, 0);
            return store_dest(ins.dest, rt.known() ? rt : vt_int(64), false, owned_kind(rt.kind));
        }
        return true;
    }

} // namespace detail
} // namespace xphage::codegen_lysogen
