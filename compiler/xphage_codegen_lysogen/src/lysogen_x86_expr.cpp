// xphage_codegen_lysogen — x86_64 expression/instruction emission (split from lysogen_codegen.cpp, structural refactor 2026-12-22)
#include "lysogen_detail.hpp"

namespace xphage::codegen_lysogen {
namespace detail {

    // Field access. GEP dest is a field reference (slot holds
    // &field word); GEPAddr dest holds the field value itself
    // (aggregate method receiver / $collptr receiver).
    bool FnGen::emit_gep(const IRInstr& ins) {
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
        // rax = aggregate block; field address = rax + idx*8.
        // Null aggregate (never assigned): panic, never segfault.
        e().test_rr(0, 0);
        std::string l_ok = unique_label("gep_ok");
        e().jcc_label(5, l_ok);
        {
            std::string msg = e().intern_rodata(
                "field access on an empty aggregate value", true);
            e().lea_sym(7, msg);
            e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
            e().mov_rr(7, 0);
            e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
            e().bytes({0x0F, 0x0B});
        }
        e().label(l_ok);
        if (idx > 0) e().alu_imm(0, 0, idx * 8);   // add rax, idx*8
        // GEP and GEPAddr both yield a field reference natively:
        // reads dereference to the field value (aggregate method
        // / $collptr receivers get the aggregate pointer), and a
        // null-aggregate write-back in $coll handling can store
        // the created container into the real field.
        field_refs.insert(reg_name(ins.dest));
        // store the address directly (store_dest would write
        // through the field reference we are creating)
        std::string n = reg_name(ins.dest);
        if (!slot.count(n)) return unsup("field reference with no storage");
        e().store_slot(slot[n], 0);
        return true;
    }

    // probe/diverge on an enum: compare tag, extract payload
    // binding (copied: agg/str cloned, closure retained).
    bool FnGen::emit_enum_match(const IRInstr& ins) {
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
        stage_rax(0);                               // subject block
        e().test_rr(0, 0);
        std::string l_null = unique_label("enm_null");
        std::string l_done = unique_label("enm_done");
        e().jcc_label(4, l_null);                   // je: empty -> no match
        e().load_ptr(0, 0);                         // rax = tag
        e().alu_imm(7, 0, tag);                     // cmp rax, tag
        e().setcc(4, 0); e().movzx_byte(0);         // sete
        stage_rax(1);                               // match flag
        // Payload binding extraction, only on a tag match: the
        // payload word of a different variant has a different
        // type, so cloning it as this variant's payload would
        // dereference garbage (Result<Listener, MyErr> probing
        // Err first cloned the Listener block as an MyErr).
        std::string l_skip = unique_label("enm_skip");
        if (ins.operands.size() >= 3 && !ins.operands[1].empty()) {
            e().load_slot(0, arg_temp(1));
            e().test_rr(0, 0);
            e().jcc_label(4, l_skip);               // je: no match
            long idx = std::strtol(ins.operands[2].c_str(), nullptr, 10);
            VType pt = idx >= 0 && idx < (long)payload_types.size()
                ? type_from_name(payload_types[idx]) : vt_int(64);
            e().load_slot(0, arg_temp(0));
            e().load_ptr_off(0, 0, (int32_t)(8 * (1 + idx)));
            if (pt.kind == Kind::Float) e().movq_xmm_rax(0);
            else if (!copy_word_rax(pt)) return false;
            if (!store_dest(ins.operands[1], pt)) return false;
            e().label(l_skip);
        }
        e().load_slot(0, arg_temp(1));
        e().jmp_label(l_done);
        e().label(l_null);
        e().mov_imm32(0, 0);
        e().label(l_done);
        return store_dest(ins.dest, vt_simple(Kind::Bool));
    }

    // Closure value: a refcounted box {fn ptr, env ptr} plus a
    // refcounted env block holding the captures (both allocated
    // via xprt_env_alloc). Copies share the box (shared-box
    // capture semantics); captures are snapshot at creation and
    // retained into the env.
    bool FnGen::emit_make_closure(const IRInstr& ins) {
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
            if (ct.kind == Kind::Float) stage_xmm0((int)i);
            else {
                // Captures snapshot: aggregates are copied (a
                // fresh single-use temp moves instead).
                bool mv = ct.kind == Kind::Agg &&
                          move_eligible(ins.operands[i]);
                if (ct.kind == Kind::Agg && !mv &&
                    !clone_agg_rax(ct.name))
                    return false;
                stage_rax((int)i);
                if (mv) consume_move(ins.operands[i]);
            }
        }
        // Copy str/closure captures into the env (str snapshot:
        // the clone is stored back to the staging temp).
        for (size_t i = 0; i < caps.size(); i++) {
            VType ct = type_from_name(caps[i].second);
            if (!owned_kind(ct.kind)) continue;
            e().load_slot(0, arg_temp((int)i));
            copy_in_rax(ct.kind);
            e().store_slot(arg_temp((int)i), 0);
        }
        // env = xprt_env_alloc(8*ncaptures)
        e().mov_imm32(7, (int32_t)(8 * caps.size()));
        e().externs.insert("xprt_env_alloc");
        e().call_sym("xprt_env_alloc");                    // rax = env
        stage_rax(29);
        for (size_t i = 0; i < caps.size(); i++) {
            e().load_slot(1, arg_temp((int)i));            // rcx = capture
            e().load_slot(0, arg_temp(29));
            e().store_ptr_off(0, (int32_t)(8 * i), 1);
        }
        // box = xprt_env_alloc(16)  {fn, env}
        e().mov_imm32(7, 16);
        e().call_sym("xprt_env_alloc");                    // rax = box
        stage_rax(30);
        e().lea_sym(1, mangle(lifted));                    // rcx = fn ptr
        e().load_slot(0, arg_temp(30));
        e().store_ptr_off(0, 0, 1);                        // box[0] = fn
        e().load_slot(1, arg_temp(29));                    // rcx = env
        e().load_slot(0, arg_temp(30));
        e().store_ptr_off(0, 8, 1);                        // box[1] = env
        e().load_slot(0, arg_temp(30));                    // rax = box
        return store_dest(ins.dest, vt_closure(ft));
    }

    bool FnGen::emit_call_closure(const IRInstr& ins) {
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
        // callee box, empty guard, fn/env extraction
        if (!load_operand(ins.operands[0], vt_closure(ins.extra))) return false;
        stage_rax(29);                                     // box
        e().test_rr(0, 0);
        std::string l_ok = unique_label("clo_ok");
        e().jcc_label(5, l_ok);                            // jne ok
        {
            std::string msg = e().intern_rodata(
                "called an empty closure (it was never assigned a value)", true);
            e().lea_sym(7, msg);
            e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
            e().mov_rr(7, 0);
            e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
            e().bytes({0x0F, 0x0B});
        }
        e().label(l_ok);
        e().load_slot(0, arg_temp(29));
        e().load_ptr_off(1, 0, 8);                         // rcx = env
        e().store_slot(arg_temp(0), 1);
        e().load_ptr_off(1, 0, 0);                         // rcx = fn ptr
        e().store_slot(arg_temp(30), 1);
        for (size_t i = 0; i < ps.size(); i++) {
            VType vt = type_from_name(ps[i]);
            if (ps_ref[i]) {
                if (!stage_ref_arg(ins.operands[i + 1], vt, (int)i + 1))
                    return false;
                continue;
            }
            if (!load_operand(ins.operands[i + 1], vt)) return false;
            if (vt.kind == Kind::Float) stage_xmm0((int)i + 1);
            else stage_rax((int)i + 1);
        }
        if (!emit_call_staged("", arg_types, false, 30)) return false;
        if (!ins.dest.empty()) {
            if (rt.kind == Kind::Int) e().extend_rax(rt.width, rt.uns);
            if (rt.kind == Kind::Bool) e().alu_imm(4, 0, 1);
            if (rt.kind == Kind::Void) e().mov_imm32(0, 0);
            return store_dest(ins.dest, rt.known() ? rt : vt_int(64), false, owned_kind(rt.kind));
        }
        return true;
    }

    bool FnGen::emit_ret(const IRInstr& ins) {
        VType ret = sig.ret;
        if (ins.operands.empty() || ins.operands[0] == "void") {
            // Bare `return` in a value pulse returns the type's
            // default: 0, "", or a zeroed aggregate block. (The
            // aggregate/str cases used to return a null word,
            // which panicked as an empty aggregate at the caller.)
            if (ret.kind == Kind::Agg) {
                int words = agg_block_words(cg.mod, ret.name);
                e().mov_imm32(7, words * 8);
                e().externs.insert("xprt_env_alloc");
                e().call_sym("xprt_env_alloc");   // rax = zeroed block
                stage_rax(31);
                release_all_owned_slots();
                release_lit_temps();
                e().load_slot(0, arg_temp(31));
            } else if (ret.kind == Kind::Str) {
                std::string empty = e().intern_rodata("", true);
                e().lea_sym(7, empty);
                e().externs.insert("xprt_str_new");
                e().call_sym("xprt_str_new");
                stage_rax(31);
                release_all_owned_slots();
                release_lit_temps();
                e().load_slot(0, arg_temp(31));
            } else {
                release_all_owned_slots();
                release_lit_temps();
                if (fn.name == "main" || ret.kind == Kind::Int ||
                    ret.kind == Kind::Bool || ret.kind == Kind::Char)
                    e().mov_imm32(0, 0);
                if (ret.kind == Kind::Float) {
                    e().mov_imm32(0, 0);
                    stage_rax(31);
                    e().movsd_load_slot(0, arg_temp(31));
                }
            }
            emit_epilogue();
            return true;
        }
        VType want = ret.known() && ret.kind != Kind::Void ? ret : operand_type(ins.operands[0]);
        if (fn.name == "main") want = vt_int(32);
        if (!load_operand(ins.operands[0], want)) return false;
        if (want.kind == Kind::Float) {
            stage_xmm0(31);
            release_all_owned_slots();
            e().movsd_load_slot(0, arg_temp(31));
        } else {
            // The returned str/closure carries one owned word to
            // the caller (str cloned, closure retained) before
            // frame slots release.
            if (owned_kind(want.kind)) copy_in_rax(want.kind);
            bool mv = want.kind == Kind::Agg &&
                      move_eligible(ins.operands[0]);
            if (want.kind == Kind::Agg && !mv &&
                !clone_agg_rax(want.name))
                return false;
            stage_rax(31);
            if (mv) consume_move(ins.operands[0]);
            release_all_owned_slots();
            release_lit_temps();
            e().load_slot(0, arg_temp(31));
        }
        emit_epilogue();
        return true;
    }

    bool FnGen::emit_beam(const IRInstr& ins) {
        if (ins.operands.size() != 1) return unsup("beam with bad operands");
        VType t = operand_type(ins.operands[0]);
        if (t.kind == Kind::Unsupported) return unsup("beam of " + t.name);
        if (!t.known()) return unsup("beam of value '" + ins.operands[0] +
                                     "' whose type cannot be inferred");
        std::string sym;
        VType argt = t;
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
        return emit_call(sym, {{ins.operands[0], argt}}, false);
    }

    // dst += src in place; a literal src appends from rodata
    // (xprt_str_append_cstr) with no temporary XpStr allocation.
    bool FnGen::emit_str_append_store(const std::string& src,
                               const std::string& dst) {
        Literal lit = parse_literal(src);
        if (lit.is_literal && lit.type.kind == Kind::Str &&
            lit.s.find('\0') == std::string::npos) {
            if (!load_operand(dst, vt_simple(Kind::Str))) return false;
            stage_rax(0);
            std::string sym = e().intern_rodata(lit.s, true);
            e().lea_sym(0, sym);
            stage_rax(1);
            e().mov_imm64(0, (uint64_t)lit.s.size());
            stage_rax(2);
            if (!call_runtime("xprt_str_append_cstr",
                              {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
            return store_dest(dst, vt_simple(Kind::Str), true);
        }
        if (!load_operand(src, vt_simple(Kind::Str))) return false;
        stage_rax(1);
        if (!load_operand(dst, vt_simple(Kind::Str))) return false;
        stage_rax(0);
        if (!call_runtime("xprt_str_append_assign",
                          {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
            return false;
        return store_dest(dst, vt_simple(Kind::Str), true);
    }

    bool FnGen::emit_store(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("store with bad operands");
        const std::string& src = ins.operands[0];
        const std::string& dst = ins.operands[1];
        VType dt = operand_type(dst);
        if (dt.kind == Kind::Unsupported) return unsup("store to " + dt.name);
        std::string op = ins.extra;
        if (op == "str_append") {
            // s += rhs / s = s + rhs (ir_lower): append in place
            // on the slot's own buffer (amortized growth); the
            // slot keeps owning the same word, stored plainly.
            return emit_str_append_store(src, dst);
        }
        bool compound = op == "+=" || op == "-=" || op == "*=" || op == "/=" ||
                        op == "%=" || op == "&=" || op == "|=" || op == "^=" ||
                        op == "<<=" || op == ">>=";
        if (!compound) {
            // plain store; extra is "=" or the variable/field name
            if (!dt.known()) dt = operand_type(src);
            if (!dt.known()) return unsup("store to '" + dst + "' of unknown type");
            // `self = value`: dst is the receiver place. The
            // caller's block keeps its identity and takes a deep
            // copy of the value; writing the receiver's own slot
            // instead silently left the caller unchanged.
            if (dst == "%self" && dt.kind == Kind::Agg) {
                if (!load_operand(src, dt)) return false;
                stage_rax(0);
                if (!load_operand(dst, dt)) return false;
                stage_rax(1);
                e().load_slot(7, arg_temp(1));       // rdi = dst block
                e().load_slot(6, arg_temp(0));       // rsi = src
                std::string rsym = e().intern_rodata(
                    agg_descriptor(cg.mod, dt.name), true);
                e().lea_sym(2, rsym);                // rdx = desc
                e().externs.insert("xprt_agg_assign");
                e().call_sym("xprt_agg_assign");
                return true;
            }
            // destination may be a pointer register (AddrOf result)
            VType dst_reg_type = is_reg(dst) ? operand_type(dst) : VType{};
            (void)dst_reg_type;
            if (!load_operand(src, dt)) return false;
            // Assignment copies aggregates (value semantics):
            // q = p then q.x = 9 leaves p unchanged. A fresh
            // single-use temp moves instead of cloning (Phase 5
            // move elision): it has no other observer.
            bool mv = dt.kind == Kind::Agg && move_eligible(src);
            // Store into storage outside the capsule (outer
            // slot/global, or a field whose object may be
            // outer): the copy allocates on the heap.
            bool heap_copy = !mv &&
                (slot_outside_capsule(reg_name(dst)) ||
                 (!capsule_slots_.empty() &&
                  field_refs.count(reg_name(dst))));
            if (heap_copy) heap_push_rax();
            if (dt.kind == Kind::Agg && !mv && !clone_agg_rax(dt.name))
                return false;
            if (!store_dest(dst, dt)) return false;
            if (heap_copy) heap_pop_rax();
            if (mv) consume_move(src);
            return true;
        }
        // compound: dst = dst <op> src, computed in ins.ty if given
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

    bool FnGen::emit_arith(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("arithmetic with bad operands");
        std::string op = ins.extra;
        // bitwise/shift ops are encoded as Add with operator in extra
        bool bitwise = op == "&" || op == "|" || op == "^" || op == "<<" || op == ">>";
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        VType rt = operand_type(ins.dest);
        if (!ins.ty.empty()) rt = type_from_name(ins.ty);
        // string concatenation
        if (ins.op == IROpcode::Add && op == "+" &&
            (a.kind == Kind::Str || b.kind == Kind::Str || rt.kind == Kind::Str)) {
            if (!load_operand(ins.operands[0], vt_simple(Kind::Str))) return false;
            stage_rax(0);
            if (!load_operand(ins.operands[1], vt_simple(Kind::Str))) return false;
            stage_rax(1);
            if (!call_runtime("xprt_str_concat", {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
                return false;
            return store_dest(ins.dest, vt_simple(Kind::Str), false, true);
        }
        bool is_float = !bitwise &&
            (a.kind == Kind::Float || b.kind == Kind::Float || rt.kind == Kind::Float);
        if (is_float) {
            VType ft = rt.kind == Kind::Float ? rt : vt_float(a.f32 || b.f32);
            if (ins.op == IROpcode::Mod) {
                // fmod via libm (transpiler rejects float % in C++;
                // native defines it as fmod — noted limitation)
                if (!load_operand(ins.operands[0], ft)) return false;
                stage_xmm0(0);
                if (!load_operand(ins.operands[1], ft)) return false;
                stage_xmm0(1);
                if (!call_runtime("fmod", {vt_float(), vt_float()})) return false;
                if (ft.f32) { e().cvtsd2ss_xmm0(); e().cvtss2sd_xmm0(); }
                return store_dest(ins.dest, ft);
            }
            if (!load_operand(ins.operands[0], ft)) return false;
            stage_xmm0(0);
            if (!load_operand(ins.operands[1], ft)) return false;
            e().movsd_rr(1, 0);                    // xmm1 = rhs
            e().movsd_load_slot(0, arg_temp(0));   // xmm0 = lhs
            uint8_t opc = ins.op == IROpcode::Add ? 0x58
                        : ins.op == IROpcode::Sub ? 0x5C
                        : ins.op == IROpcode::Mul ? 0x59 : 0x5E;
            e().sse_rr(opc, 0, 1);
            if (ft.f32) { e().cvtsd2ss_xmm0(); e().cvtss2sd_xmm0(); }
            return store_dest(ins.dest, ft);
        }
        // integer path
        VType it = rt.kind == Kind::Int ? rt
                 : a.kind == Kind::Int ? a
                 : b.kind == Kind::Int ? b : vt_int(64);
        if (rt.kind == Kind::Char) it = vt_int(64);
        {
            // Immediate rhs: one instruction, no staging round
            // trip. Div/mod by a constant use magic multiplication
            // (signed 64-bit; 0 and -1 keep the hardware path so
            // the panic contract is unchanged).
            Literal rb = parse_literal(ins.operands[1]);
            bool imm = rb.is_literal && rb.type.kind == Kind::Int;
            VType store_t0 = rt.known() ? rt : it;
            if (imm && (ins.op == IROpcode::Div || ins.op == IROpcode::Mod) &&
                it.width == 64 && !it.uns && rb.i != 0 && rb.i != 1 &&
                rb.i != -1) {
                if (!load_operand(ins.operands[0], it)) return false;
                e().mov_rr(6, 0);                  // rsi = n
                DivMagic mg = div_magic_for(rb.i);
                e().mov_imm64(1, (uint64_t)mg.m);  // rcx = M
                e().imul_r(1);                     // rdx:rax = n*M
                e().mov_rr(0, 2);                  // rax = mulhi
                if (rb.i > 0 && mg.m < 0) e().alu_rr(0, 0, 6);
                if (rb.i < 0 && mg.m > 0) e().alu_rr(5, 0, 6);
                if (mg.s > 0) e().shift_imm(7, 0, mg.s); // sar
                e().mov_rr(1, 0);
                e().shift_imm(5, 1, 63);           // sign correction
                e().alu_rr(0, 0, 1);               // q
                if (ins.op == IROpcode::Mod) {
                    e().mov_rr(1, 0);              // rcx = q
                    if (rb.i >= INT32_MIN && rb.i <= INT32_MAX)
                        e().imul_imm(1, 1, (int32_t)rb.i);
                    else {
                        e().mov_imm64(2, (uint64_t)rb.i);
                        e().imul_rr(1, 2);
                    }
                    e().mov_rr(0, 6);              // rax = n
                    e().alu_rr(5, 0, 1);           // r = n - q*d
                }
                return store_dest(ins.dest, store_t0);
            }
            if (imm && rb.i >= INT32_MIN && rb.i <= INT32_MAX &&
                (ins.op == IROpcode::Add || ins.op == IROpcode::Sub ||
                 ins.op == IROpcode::Mul || bitwise)) {
                if (!load_operand(ins.operands[0], it)) return false;
                int32_t v = (int32_t)rb.i;
                if (bitwise) {
                    if (op == "&") e().alu_imm(4, 0, v);
                    else if (op == "|") e().alu_imm(1, 0, v);
                    else if (op == "^") e().alu_imm(6, 0, v);
                    else {
                        int cnt = (int)(rb.i & (it.width < 64
                                                    ? it.width - 1 : 63));
                        e().shift_imm(op == "<<" ? 4
                                      : (it.uns ? 5 : 7), 0, cnt);
                    }
                } else if (ins.op == IROpcode::Add) e().alu_imm(0, 0, v);
                else if (ins.op == IROpcode::Sub) e().alu_imm(5, 0, v);
                else e().imul_imm(0, 0, v);
                if (store_t0.kind == Kind::Int)
                    e().extend_rax(store_t0.width, store_t0.uns);
                return store_dest(ins.dest, store_t0);
            }
        }
        if (!load_operand(ins.operands[0], it)) return false;
        stage_rax(0);
        if (!load_operand(ins.operands[1], it)) return false;
        e().mov_rr(1, 0);                          // rcx = rhs
        e().load_slot(0, arg_temp(0));             // rax = lhs
        if (bitwise) {
            if (op == "&") e().alu_rr(4, 0, 1);
            else if (op == "|") e().alu_rr(1, 0, 1);
            else if (op == "^") e().alu_rr(6, 0, 1);
            else if (op == "<<" || op == ">>") {
                // sized shifts mask the count to the type width
                if (it.width < 64) e().alu_imm(4, 1, it.width - 1); // and rcx, width-1
                e().shift_cl(op == "<<" ? 4 : (it.uns ? 5 : 7), 0);
            }
        } else if (ins.op == IROpcode::Add) e().alu_rr(0, 0, 1);
        else if (ins.op == IROpcode::Sub) e().alu_rr(5, 0, 1);
        else if (ins.op == IROpcode::Mul) {
            if (it.uns && it.width == 64) { e().rex(true,0,1); e().b(0xF7); e().b(0xE1); } // mul rcx
            else e().imul_rr(0, 1);
        } else if (ins.op == IROpcode::Div || ins.op == IROpcode::Mod) {
            // Division by zero: language panics (exit 101) rather than SIGFPE.
            // INT_MIN / -1 also panics instead of trapping.
            std::string l_ok = unique_label("div_ok");
            std::string l_panic = unique_label("div_zero");
            std::string l_overflow = unique_label("div_overflow");
            e().test_rr(1, 1);
            e().jcc_label(4, l_panic);             // je
            if (!it.uns) {
                std::string l_notmin = unique_label("div_notmin");
                e().alu_imm(7, 1, -1);             // cmp rcx,-1 (flags only; rcx unchanged? cmp is fine)
                e().jcc_label(5, l_notmin);        // jne
                // rhs == -1: check lhs == INT64_MIN (width-aware below via extend)
                e().mov_rr(2, 0);
                uint64_t minv = it.width == 64 ? 0x8000000000000000ULL
                              : (uint64_t)(-(1LL << (it.width - 1)));
                e().mov_imm64(0, minv);
                e().alu_rr(7, 2, 0);               // cmp rdx, rax(min)
                e().mov_rr(0, 2);                  // restore lhs
                e().jcc_label(4, l_overflow);      // je -> overflow panic
                e().label(l_notmin);
            }
            e().jmp_label(l_ok);
            e().label(l_panic);
            {
                std::string msg = e().intern_rodata("division by zero", true);
                e().lea_sym(7, msg);
                e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
                e().mov_rr(7, 0);
                e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
                e().bytes({0x0F, 0x0B});
            }
            e().label(l_overflow);
            {
                std::string msg = e().intern_rodata("division overflow", true);
                e().lea_sym(7, msg);
                e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
                e().mov_rr(7, 0);
                e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
                e().bytes({0x0F, 0x0B});
            }
            e().label(l_ok);
            if (it.uns) { e().mov_imm32(2, 0); e().div_r(1); }  // xor edx; div rcx
            else { e().cqo(); e().idiv_r(1); }
            if (ins.op == IROpcode::Mod) e().mov_rr(0, 2);      // remainder in rdx
        }
        VType store_t = rt.known() ? rt : it;
        if (store_t.kind == Kind::Int) e().extend_rax(store_t.width, store_t.uns);
        return store_dest(ins.dest, store_t);
    }

    bool FnGen::emit_compare(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("comparison with bad operands");
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        if (a.kind == Kind::Agg || b.kind == Kind::Agg) {
            VType at = a.kind == Kind::Agg ? a : b;
            if (!load_operand(ins.operands[0], at)) return false;
            stage_rax(0);
            if (!load_operand(ins.operands[1], at)) return false;
            stage_rax(1);
            e().load_slot(7, arg_temp(0));           // rdi = lhs
            e().load_slot(6, arg_temp(1));           // rsi = rhs
            std::string rsym = e().intern_rodata(
                agg_descriptor(cg.mod, at.name), true);
            e().lea_sym(2, rsym);                    // rdx = desc
            bool eq_op = ins.op == IROpcode::Eq || ins.op == IROpcode::Ne;
            std::string sym = eq_op ? "xprt_agg_eq" : "xprt_agg_cmp";
            e().externs.insert(sym);
            e().call_sym(sym);
            e().extend_rax(32, false);
            if (eq_op) {
                if (ins.op == IROpcode::Ne) e().alu_imm(6, 0, 1);
            } else {
                e().alu_imm(7, 0, 0); // cmp rax,0
                int cc = ins.op == IROpcode::Lt ? 12 : ins.op == IROpcode::Le ? 14
                       : ins.op == IROpcode::Gt ? 15 : 13;
                e().setcc(cc, 0); e().movzx_byte(0);
            }
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        // string comparison via xprt_str_cmp
        if (a.kind == Kind::Str || b.kind == Kind::Str) {
            // probe patterns carry the literal unquoted (diverge "b" -> operand b)
            auto norm = [](const std::string& o) {
                if (!o.empty() && o[0] != '%' && !parse_literal(o).is_literal)
                    return std::string("std::string(\"") + o + "\")";
                return o;
            };
            std::string lhs = norm(ins.operands[0]);
            std::string rhs = norm(ins.operands[1]);
            if (!load_operand(lhs, vt_simple(Kind::Str))) return false;
            stage_rax(0);
            if (!load_operand(rhs, vt_simple(Kind::Str))) return false;
            stage_rax(1);
            if (!call_runtime("xprt_str_cmp", {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
                return false;
            e().extend_rax(32, false); // int return: sign-extend eax
            e().alu_imm(7, 0, 0); // cmp rax,0
            int cc = ins.op == IROpcode::Eq ? 4 : ins.op == IROpcode::Ne ? 5
                   : ins.op == IROpcode::Lt ? 12 : ins.op == IROpcode::Le ? 14
                   : ins.op == IROpcode::Gt ? 15 : 13;
            e().setcc(cc, 0); e().movzx_byte(0);
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        bool is_float = a.kind == Kind::Float || b.kind == Kind::Float;
        if (is_float) {
            VType ft = vt_float(a.f32 || b.f32);
            if (!load_operand(ins.operands[0], ft)) return false;
            stage_xmm0(0);
            if (!load_operand(ins.operands[1], ft)) return false;
            e().movsd_rr(1, 0);
            e().movsd_load_slot(0, arg_temp(0));
            e().comisd(0, 1); // flags like unsigned compare; NaN sets PF+CF+ZF
            // Eq: sete AND not PF; Ne: setne OR PF; ordered: ja/jb family
            // (CF/ZF from comisd: a<b CF=1; a>b CF=0,ZF=0; equal ZF=1; NaN ZF=PF=CF=1)
            if (ins.op == IROpcode::Eq) {
                e().setcc(4, 0); e().movzx_byte(0);       // sete
                e().setcc(11, 1);                          // setnp cl
                e().bytes({0x0F, 0xB6, 0xC9});             // movzx ecx, cl
                e().alu_rr(4, 0, 1);                       // and
            } else if (ins.op == IROpcode::Ne) {
                e().setcc(5, 0); e().movzx_byte(0);       // setne
                e().setcc(10, 1);                          // setp cl
                e().bytes({0x0F, 0xB6, 0xC9});
                e().alu_rr(1, 0, 1);                       // or
            } else {
                int cc = ins.op == IROpcode::Lt ? 2   // jb
                       : ins.op == IROpcode::Le ? 6   // jbe (but NaN: CF=ZF=1 -> true; fix below)
                       : ins.op == IROpcode::Gt ? 7   // ja
                       : 3;                            // jae (NaN -> true; fix below)
                e().setcc(cc, 0); e().movzx_byte(0);
                if (ins.op == IROpcode::Lt || ins.op == IROpcode::Le || ins.op == IROpcode::Ge) {
                    e().setcc(11, 1);                      // setnp cl
                    e().bytes({0x0F, 0xB6, 0xC9});
                    e().alu_rr(4, 0, 1);
                }
            }
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        VType it = a.kind == Kind::Int ? a : b.kind == Kind::Int ? b : vt_int(64);
        if (!load_operand(ins.operands[0], it)) return false;
        stage_rax(0);
        if (!load_operand(ins.operands[1], it)) return false;
        e().mov_rr(1, 0);
        e().load_slot(0, arg_temp(0));
        e().alu_rr(7, 0, 1); // cmp rax, rcx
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
        e().setcc(cc, 0); e().movzx_byte(0);
        return store_dest(ins.dest, vt_simple(Kind::Bool));
    }

    // Vec/Map/Set method ($coll:/$collptr:) via xprt containers.
    // Elements/values are copied in (agg clone, str/closure
    // retain); a null receiver (uninitialised aggregate field,
    // which other backends default-construct) is created empty
    // and written back to the receiver slot/field.
    bool FnGen::emit_coll(const IRInstr& ins) {
        std::string method = ins.extra.substr(ins.extra.find(':') + 1);
        if (ins.operands.empty()) return unsup("collection method with no receiver");
        VType rt = operand_type(ins.operands[0]);
        if (rt.kind != Kind::Agg)
            return unsup("collection method '" + method + "' on " + type_desc(rt));
        AggLayout L = agg_layout(cg.mod, rt.name);
        if (L.kind != "Vec" && L.kind != "Map" && L.kind != "Set")
            return unsup("collection method '" + method + "' on '" + rt.name + "'");
        // argument types by method shape
        std::vector<VType> arg_types;
        auto elem_t = [&] { return L.args.empty() ? vt_int(64)
                                                  : type_from_name(L.args[0]); };
        auto val_t = [&] { return L.args.size() < 2 ? vt_int(64)
                                                    : type_from_name(L.args[1]); };
        bool copy_arg2 = false; // element/value copied into container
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
        // receiver, null-ensured
        if (!load_operand(ins.operands[0], rt)) return false;
        e().test_rr(0, 0);
        std::string l_ok = unique_label("coll_ok");
        std::string l_ready = unique_label("coll_ready");
        e().jcc_label(5, l_ok);
        if (!clone_agg_rax(rt.name)) return false;   // empty shape
        stage_rax(20);
        if (is_reg(ins.operands[0])) {
            e().load_slot(0, arg_temp(20));
            if (!store_dest(ins.operands[0], rt)) return false;
        }
        e().jmp_label(l_ready);
        e().label(l_ok);
        stage_rax(20);
        e().label(l_ready);
        // stage arguments into temps 21..
        for (size_t i = 0; i < arg_types.size(); i++) {
            VType at = arg_types[i];
            if (!load_operand(ins.operands[i + 1], at)) return false;
            if (at.kind == Kind::Float) stage_xmm0(21 + (int)i);
            else {
                // Copied into the container: push/add element,
                // set value AND (for Map) set key — a str/agg key
                // stored without retain/clone was freed with the
                // first map copy while a keys() vec still aliased
                // it (double release). Lookup keys (get/has/
                // remove/get_or) are not stored, so not copied.
                bool is_value = copy_arg2 &&
                    ((method == "push" || method == "add") ||
                     (method == "set" && (i == 1 || L.kind == "Map")) ||
                     (method == "get_or" && i == 1));
                bool mv = is_value && at.kind == Kind::Agg &&
                          move_eligible(ins.operands[i + 1]);
                bool heap_copy = is_value && !mv &&
                    slot_outside_capsule(
                        reg_name(ins.operands[0]));
                if (heap_copy) heap_push_rax();
                if (is_value && !mv && !copy_word_rax(at)) return false;
                if (heap_copy) heap_pop_rax();
                stage_rax(21 + (int)i);
                if (mv) consume_move(ins.operands[i + 1]);
            }
        }
        if (L.kind == "Vec" &&
            (method == "push" || method == "get" || method == "at" ||
             method == "get_unchecked" || method == "at_unchecked" ||
             method == "len" || method == "size" || method == "is_empty")) {
            // Inline Vec hot paths (the runtime call per element
            // dominated vec_push): push stores directly when
            // len < cap and falls back to xprt_vec_push to grow;
            // get bounds-checks inline with the shared panic.
            VType dest_t2 = call_ret_type(ins);
            if (method == "len" || method == "size" ||
                method == "is_empty") {
                e().load_slot(0, arg_temp(20));
                e().load_ptr_off(0, 0, 8);       // len
                if (method == "is_empty") {
                    e().test_rr(0, 0); e().setcc(4, 0); e().movzx_byte(0);
                }
            } else if (method == "get" || method == "at" ||
                       method == "get_unchecked" ||
                       method == "at_unchecked") {
                // get_unchecked: the middle-end proof pass
                // (Lysogen Phase 5) proved 0 <= idx < len here,
                // so the compare/branch/panic are eliminated.
                bool unchecked = method == "get_unchecked" ||
                                 method == "at_unchecked";
                std::string l_panic = unique_label("vec_get_oob");
                std::string l_done = unique_label("vec_get_done");
                e().load_slot(1, arg_temp(20));  // rcx = vec
                e().load_slot(2, arg_temp(21));  // rdx = idx
                if (!unchecked) {
                    e().load_ptr_off(0, 1, 8);   // rax = len
                    e().alu_rr(7, 2, 0);         // cmp rdx, rax
                    e().jcc_label(3, l_panic);   // jae (catches < 0)
                }
                e().load_ptr_off(0, 1, 0);       // rax = data
                e().load_indexed(0, 0, 2);       // rax = data[idx]
                if (!unchecked) {
                    e().jmp_label(l_done);
                    e().label(l_panic);
                    emit_panic_msg("Vec.get: index out of range");
                    e().label(l_done);
                }
            } else { // push
                std::string l_slow = unique_label("vec_push_slow");
                std::string l_done = unique_label("vec_push_done");
                e().load_slot(1, arg_temp(20));  // rcx = vec
                e().load_ptr_off(0, 1, 8);       // rax = len
                e().load_ptr_off(2, 1, 16);      // rdx = cap
                e().alu_rr(7, 0, 2);             // cmp rax, rdx
                e().jcc_label(3, l_slow);        // jae: grow
                e().load_ptr_off(6, 1, 0);       // rsi = data
                e().load_slot(7, arg_temp(21));  // rdi = value
                e().store_indexed(6, 0, 7);      // data[len] = value
                e().alu_imm(0, 0, 1);            // len++
                e().store_ptr_off(1, 8, 0);
                e().jmp_label(l_done);
                e().label(l_slow);
                e().load_slot(0, arg_temp(20)); stage_rax(0);
                e().load_slot(0, arg_temp(21)); stage_rax(1);
                if (!call_runtime("xprt_vec_push",
                                  {vt_int(64), vt_int(64)}))
                    return false;
                e().label(l_done);
                e().mov_imm32(0, 0);
            }
            if (!ins.dest.empty()) {
                VType st = dest_t2.known() ? dest_t2 : vt_int(64);
                if (st.kind == Kind::Float) e().movq_xmm_rax(0);
                return store_dest(ins.dest, st);
            }
            return true;
        }
        // move receiver+args to call staging temps 0..
        e().load_slot(0, arg_temp(20)); stage_rax(0);
        for (size_t i = 0; i < arg_types.size(); i++) {
            e().load_slot(0, arg_temp(21 + (int)i));
            stage_rax(1 + (int)i);
        }
        std::vector<VType> call_types(arg_types.size() + 1, vt_int(64));
        VType dest_t = call_ret_type(ins);
        std::string sym;
        bool void_result = false;
        bool returns_arg = false; // set returns the stored value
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
                // index = 0 / len-1, then vec_get (bounds panic
                // on empty, matching get's contract)
                if (!call_runtime("xprt_vec_len", {vt_int(64)})) return false;
                if (method == "last") e().alu_imm(5, 0, 1); // sub rax,1
                else e().mov_imm32(0, 0);
                stage_rax(1);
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
        } else { // Set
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
        // Displaced-element freeing: set/clear/remove/add-duplicate
        // free the word the container stops owning, per descriptor
        // (xprt *_free variants), instead of leaking it.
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
                e().lea_sym(0, rsym);
                stage_rax((int)call_types.size());
                call_types.push_back(vt_int(64));
            }
        }
        if (!call_runtime(sym, call_types)) return false;
        if (method == "is_empty") {
            e().test_rr(0, 0); e().setcc(4, 0); e().movzx_byte(0);
        }
        if (dest_t.kind == Kind::Bool && method != "is_empty") {
            e().extend_rax(32, false);
            e().test_rr(0, 0); e().setcc(5, 0); e().movzx_byte(0);
        }
        if (returns_arg) e().load_slot(0, arg_temp(2));
        if (void_result) e().mov_imm32(0, 0);
        if (!ins.dest.empty()) {
            VType st = dest_t.known() ? dest_t : vt_int(64);
            if (st.kind == Kind::Float) e().movq_xmm_rax(0);
            return store_dest(ins.dest, st);
        }
        return true;
    }

    // Stage the address of a ref/mut_ref argument into arg
    // temp `i` (the callee dereferences it). Addressable
    // operands (slot, field reference, global, capture, ref
    // parameter) pass their real address so mutation reaches
    // the caller; a temporary value is materialised in arg
    // temp 32+i and its address passed.
    bool FnGen::stage_ref_arg(const std::string& o, VType pt, int i) {
        if (is_reg(o)) {
            std::string n = reg_name(o);
            auto cap_it = captures_.find(n);
            if (cap_it != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                e().load_slot(0, slot[env_param_]);
                if (cap_it->second.first) e().alu_imm(0, 0, cap_it->second.first);
                stage_rax(i);
                return true;
            }
            if (field_refs.count(n) && slot.count(n)) {
                e().load_slot(0, slot[n]); // already an address
                stage_rax(i);
                return true;
            }
            auto git = cg.globals.find(n);
            if (git != cg.globals.end() && !slot.count(n)) {
                e().lea_sym(0, git->second.sym);
                stage_rax(i);
                return true;
            }
            if (slot.count(n)) {
                e().lea_slot(0, slot[n]);
                stage_rax(i);
                return true;
            }
            return unsup("ref/mut_ref argument '" + o + "' with no storage");
        }
        if (!load_operand(o, pt)) return false;
        if (pt.kind == Kind::Float) stage_xmm0(32 + i);
        else stage_rax(32 + i);
        e().lea_slot(0, arg_temp(32 + i));
        stage_rax(i);
        return true;
    }

    // v[i] += rhs / v[i] = v[i] + rhs (ir_lower $str_append_at):
    // append in place on the element word. The receiver is a
    // Vec<str> value or a field reference to one (the _ptr form);
    // both load/store through the same paths as emit_coll.
    bool FnGen::emit_str_append_at(const IRInstr& ins) {
        if (ins.operands.size() != 3)
            return unsup("string append-at with bad operands");
        VType rt = operand_type(ins.operands[0]);
        if (rt.kind != Kind::Agg)
            return unsup("string append-at on " + type_desc(rt));
        if (!load_operand(ins.operands[0], rt)) return false;
        e().test_rr(0, 0);
        std::string l_ok = unique_label("append_at_ok");
        std::string l_ready = unique_label("append_at_ready");
        e().jcc_label(5, l_ok);
        if (!clone_agg_rax(rt.name)) return false;   // empty shape
        stage_rax(20);
        if (is_reg(ins.operands[0])) {
            e().load_slot(0, arg_temp(20));
            if (!store_dest(ins.operands[0], rt)) return false;
        }
        e().jmp_label(l_ready);
        e().label(l_ok);
        stage_rax(20);
        e().label(l_ready);
        if (!load_operand(ins.operands[1], vt_int(64))) return false;
        stage_rax(21);
        if (!load_operand(ins.operands[2], vt_simple(Kind::Str)))
            return false;
        stage_rax(22);
        // bounds check (Vec.set contract: this is an assignment)
        std::string l_panic = unique_label("append_at_oob");
        std::string l_in = unique_label("append_at_in");
        e().load_slot(1, arg_temp(20));  // rcx = vec
        e().load_slot(2, arg_temp(21));  // rdx = idx
        e().load_ptr_off(0, 1, 8);       // rax = len
        e().alu_rr(7, 2, 0);
        e().jcc_label(3, l_panic);
        e().jmp_label(l_in);
        e().label(l_panic);
        emit_panic_msg("Vec.set: index out of range");
        e().label(l_in);
        e().load_slot(1, arg_temp(20));
        e().load_slot(2, arg_temp(21));
        e().load_ptr_off(0, 1, 0);       // data
        e().load_indexed(0, 0, 2);       // element word
        stage_rax(0);
        e().load_slot(0, arg_temp(22)); stage_rax(1);
        if (!call_runtime("xprt_str_append_assign",
                          {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
            return false;
        // store the (possibly reallocated) word back to the element
        stage_rax(23);
        e().load_slot(1, arg_temp(20));
        e().load_slot(2, arg_temp(21));
        e().load_ptr_off(6, 1, 0);       // rsi = data
        e().load_slot(7, arg_temp(23));  // rdi = word
        e().store_indexed(6, 2, 7);
        e().load_slot(0, arg_temp(23));
        if (!ins.dest.empty())
            return store_dest(ins.dest, vt_simple(Kind::Str));
        return true;
    }

    // Extern call with a forge parameter and/or return
    // (struct-by-value FFI, SysV AMD64 classification): marshal
    // each forge into a C-layout buffer (xprt_ffi_pack), pass its
    // eightbytes in integer/SSE registers when they fit (the
    // whole struct goes on the stack when MEMORY class or when
    // registers run out, per SysV), sret pointer first for a
    // MEMORY return, then unpack the returned eightbytes into a
    // fresh forge block. Buffer pointers live in arg temps
    // 48.. (params), 60 (return buffer), 61 (return block).
    bool FnGen::emit_extern_struct_call(const IRInstr& ins, const FnSig& csig,
                                 const IRFunction& cfn,
                                 const std::string& sym) {
        auto classes_of = [](const FfiLayout& L) {
            std::vector<int> cls; // 0 INTEGER, 1 SSE
            int words = (L.size + 7) / 8;
            for (int w = 0; w < words; w++) {
                bool any = false, all_float = true;
                for (auto& f : L.fields) {
                    if (f.off / 8 != w) continue;
                    any = true;
                    if (!f.is_float) all_float = false;
                }
                cls.push_back(any && all_float ? 1 : 0);
            }
            return cls;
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
            e().mov_imm32(7, (size + 7) / 8 * 8);
            e().externs.insert("xprt_env_alloc");
            e().call_sym("xprt_env_alloc");
            stage_rax(temp);
        };
        auto free_buf = [&](int temp) {
            e().load_slot(7, arg_temp(temp));
            e().externs.insert("xprt_env_release");
            e().call_sym("xprt_env_release");
        };
        // Marshal struct arguments; allocate the return buffer.
        for (size_t i = 0; i < csig.params.size(); i++) {
            if (csig.params[i].kind != Kind::Agg) continue;
            alloc_buf(layouts[i].size, 48 + (int)i);
            if (!load_operand(ins.operands[i], csig.params[i]))
                return false;
            stage_rax(0);
            std::string dsym = e().intern_rodata(layouts[i].desc, true);
            e().lea_sym(0, dsym);
            stage_rax(1);
            e().load_slot(0, arg_temp(48 + (int)i));
            stage_rax(2);
            if (!call_runtime("xprt_ffi_pack",
                              {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
        }
        bool ret_memory = ret_agg && ret_layout.size > 16;
        if (ret_agg) alloc_buf(ret_layout.size, 60);
        // Stage the expanded argument list.
        std::vector<VType> arg_types;
        std::vector<bool> force_stack;
        int stage = 0;
        int n_int = 0, n_float = 0;
        auto push_stage = [&](VType t, bool force) {
            arg_types.push_back(t);
            force_stack.push_back(force);
            stage++;
        };
        if (ret_memory) {
            e().load_slot(0, arg_temp(60));
            stage_rax(stage);
            push_stage(vt_int(64), false);
            n_int++;
        }
        for (size_t i = 0; i < csig.params.size(); i++) {
            VType pt = csig.params[i];
            bool is_ref = i < csig.param_ref.size() && csig.param_ref[i];
            if (pt.kind == Kind::Agg && !is_ref) {
                auto cls = classes_of(layouts[i]);
                int need_int = 0, need_float = 0;
                for (int c : cls) (c ? need_float : need_int)++;
                bool memory = layouts[i].size > 16 ||
                              n_int + need_int > 6 ||
                              n_float + need_float > 8;
                if (!memory) { n_int += need_int; n_float += need_float; }
                for (size_t w = 0; w < cls.size(); w++) {
                    if (stage > 30)
                        return unsup("extern call with too many "
                                     "expanded struct arguments");
                    e().load_slot(0, arg_temp(48 + (int)i));
                    e().load_ptr_off(0, 0, (int32_t)(w * 8));
                    if (cls[w] == 1 && !memory) {
                        e().movq_xmm_rax(0);
                        stage_xmm0(stage);
                        push_stage(vt_float(), false);
                    } else {
                        stage_rax(stage);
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
                e().mov_rr(7, 0);
                e().externs.insert("xprt_str_cstr");
                e().call_sym("xprt_str_cstr");
                stage_rax(stage);
                push_stage(vt_int(64), false);
                n_int++;
            } else {
                if (!load_operand(ins.operands[i], pt)) return false;
                if (pt.kind == Kind::Float) {
                    if (pt.f32) e().cvtsd2ss_xmm0();
                    stage_xmm0(stage);
                    push_stage(pt, false);
                    n_float++;
                } else {
                    stage_rax(stage);
                    push_stage(pt, false);
                    n_int++;
                }
            }
            if (stage > 31)
                return unsup("extern call with too many expanded "
                             "struct arguments");
        }
        if (!emit_call_staged(sym, arg_types, true, -1, force_stack))
            return false;
        auto free_params = [&]() {
            for (size_t i = 0; i < csig.params.size(); i++)
                if (csig.params[i].kind == Kind::Agg) free_buf(48 + (int)i);
        };
        if (ret_agg) {
            if (!ret_memory) {
                auto cls = classes_of(ret_layout);
                // Return registers are assigned per class: INTEGER
                // eightbytes in rax then rdx, SSE eightbytes in
                // xmm0 then xmm1 (a lone SSE second eightbyte is
                // in xmm0, not xmm1). Save rax/xmm0 first: capturing
                // one eightbyte must not clobber the other.
                stage_rax(62);
                e().movq_rax_xmm(0);
                stage_rax(63);
                int int_idx = 0, sse_idx = 0;
                for (size_t w = 0; w < cls.size(); w++) {
                    if (cls[w] == 1) {
                        if (sse_idx == 0) e().load_slot(0, arg_temp(63));
                        else { e().movsd_rr(0, 1); e().movq_rax_xmm(0); }
                        sse_idx++;
                    } else {
                        if (int_idx == 0) e().load_slot(0, arg_temp(62));
                        else e().mov_rr(0, 2); // rdx
                        int_idx++;
                    }
                    stage_rax(62 + 2); // temp 64: value to store
                    e().load_slot(1, arg_temp(60));
                    e().load_slot(0, arg_temp(64));
                    e().store_ptr_off(1, (int32_t)(w * 8), 0);
                }
            }
            // Fresh empty forge block, unpack into it.
            e().mov_imm32(7, 0);
            std::string adesc = agg_descriptor(cg.mod, csig.ret.name);
            std::string asym = e().intern_rodata(adesc, true);
            e().lea_sym(6, asym);
            e().externs.insert("xprt_agg_clone");
            e().call_sym("xprt_agg_clone");
            stage_rax(61);
            e().load_slot(0, arg_temp(60));
            stage_rax(0);
            std::string dsym = e().intern_rodata(ret_layout.desc, true);
            e().lea_sym(0, dsym);
            stage_rax(1);
            e().load_slot(0, arg_temp(61));
            stage_rax(2);
            if (!call_runtime("xprt_ffi_unpack",
                              {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
            free_buf(60);
            free_params();
            if (ins.dest.empty()) {
                e().load_slot(0, arg_temp(61));
                free_agg_rax(csig.ret.name);
                return true;
            }
            e().load_slot(0, arg_temp(61));
            return store_dest(ins.dest, csig.ret, false, true);
        }
        // Scalar/void/str return: preserve it across buffer frees.
        VType rt = csig.ret;
        if (rt.kind == Kind::Str) {
            stage_rax(0);
            if (!call_runtime("xprt_str_new", {vt_int(64)})) return false;
        }
        if (rt.kind == Kind::Float && rt.f32) e().cvtss2sd_xmm0();
        if (rt.kind == Kind::Float) stage_xmm0(62);
        else stage_rax(62);
        free_params();
        if (ins.dest.empty()) return true;
        if (rt.kind == Kind::Float) e().movsd_load_slot(0, arg_temp(62));
        else e().load_slot(0, arg_temp(62));
        if (rt.kind == Kind::Int) e().extend_rax(rt.width, rt.uns);
        if (rt.kind == Kind::Bool) { e().alu_imm(4, 0, 1); }
        if (rt.kind == Kind::Void) e().mov_imm32(0, 0);
        return store_dest(ins.dest, rt.known() ? rt : vt_int(64),
                          false, owned_kind(rt.kind));
    }

    bool FnGen::emit_call_instr(const IRInstr& ins) {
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
            // load as source type, then convert (saturating float->int,
            // wrapping int->int, exact int->float)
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
                    sym = (t.uns && t.width == 64) ? "xprt_str_from_uint" : "xprt_str_from_int";
                    argt = vt_int(64); break;
                default: return unsup("f-string interpolation of " + type_desc(t));
            }
            if (!emit_call(sym, {{ins.operands[0], argt}}, false)) return false;
            return store_dest(ins.dest, vt_simple(Kind::Str), false, true);
        }
        if (callee.rfind("xp_str_", 0) == 0) {
            // str primitives lowered to xp_str_* helpers; xprt has
            // the identical operations (same bounds-panic contract).
            std::string sym = "xprt_" + callee.substr(3);
            std::vector<std::pair<std::string, VType>> args;
            args.push_back({ins.operands[0], vt_simple(Kind::Str)});
            for (size_t i = 1; i < ins.operands.size(); i++)
                args.push_back({ins.operands[i], vt_int(64)});
            if (!emit_call(sym, args, false)) return false;
            VType rt = call_ret_type(ins);
            if (rt.kind == Kind::Int) e().extend_rax(rt.width, rt.uns);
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
            if (!emit_call("xprt_panic", {{ins.operands[0], vt_simple(Kind::Str)}}, false))
                return false;
            e().bytes({0x0F, 0x0B});
            if (!ins.dest.empty()) {
                e().mov_imm32(0, 0);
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
            sym = callee; // real C symbol
            extern_str_wrap = true;
            // A `pulse() -> int` parameter crosses as the closure
            // box pointer native closures already are; any other
            // closure shape has no C ABI (same rule as LLVM/XIL).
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
        // Struct-by-value extern call: SysV classification path.
        if (callee.rfind("xp_agg_box__", 0) == 0 ||
            callee.rfind("xp_agg_unbox__", 0) == 0 ||
            callee.rfind("xp_agg_box_free__", 0) == 0) {
            // EchoAgg<T> intrinsics: the aggregate already is a
            // heap block word here, so box/unbox are descriptor
            // deep clones and the handle is the block pointer.
            if (!load_operand(ins.operands[0],
                              callee.rfind("xp_agg_box__", 0) == 0
                                  ? csig.params[0] : vt_int(64)))
                return false;
            if (callee.rfind("xp_agg_box_free__", 0) == 0) {
                free_agg_rax(csig.params[1].name);
                e().mov_imm64(0, 0);
                if (!ins.dest.empty())
                    return store_dest(ins.dest, vt_int(64), false);
                return true;
            }
            std::string t = callee.rfind("xp_agg_unbox__", 0) == 0
                ? csig.ret.name : csig.params[0].name;
            if (!clone_agg_rax(t)) return false;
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
        // stage arguments (extern str params pass const char*)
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
                e().mov_rr(7, 0); // rdi = XpStr*
                e().externs.insert("xprt_str_cstr");
                e().call_sym("xprt_str_cstr"); // rax = const char*
                stage_rax((int)i);
                arg_types.push_back(vt_int(64));
            } else {
                if (!load_operand(ins.operands[i], pt)) return false;
                if (pt.kind == Kind::Float) {
                    // Extern f32 crosses as single-precision bits
                    // in xmm; the native word holds a double.
                    if (cfn.is_extern && pt.f32) e().cvtsd2ss_xmm0();
                    stage_xmm0((int)i);
                } else stage_rax((int)i);
                arg_types.push_back(pt);
            }
        }
        if (!emit_call_staged(sym, arg_types, cfn.is_extern)) return false;
        if (!ins.dest.empty()) {
            VType rt = csig.ret;
            if (extern_str_wrap && rt.kind == Kind::Str) {
                stage_rax(0);
                if (!call_runtime("xprt_str_new", {vt_int(64)})) return false;
            }
            if (cfn.is_extern && rt.kind == Kind::Float && rt.f32)
                e().cvtss2sd_xmm0();
            if (rt.kind == Kind::Int) e().extend_rax(rt.width, rt.uns);
            if (rt.kind == Kind::Bool) { e().alu_imm(4, 0, 1); }
            if (rt.kind == Kind::Void) e().mov_imm32(0, 0);
            return store_dest(ins.dest, rt.known() ? rt : vt_int(64), false, owned_kind(rt.kind));
        }
        return true;
    }

} // namespace detail
} // namespace xphage::codegen_lysogen
