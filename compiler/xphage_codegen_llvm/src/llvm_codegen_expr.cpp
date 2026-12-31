// xphage_codegen_llvm — ASTCodegen methods (split from llvm_backend.cpp, structural refactor 2026-12-22)
#include "llvm_detail.hpp"

#ifdef ENABLE_LLVM

    // The body of a clone function: produce the independent copy of
    // the argument value. Recursive clones go through
    // deep_clone_value (a call), so this expansion is always finite.
    Value* ASTCodegen::emit_clone_body(Value* v, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt) || bt == "str" || bt == "string")
            return deep_clone_value(v, bt);
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            bool any = false;
            for (auto& et : elems) if (type_needs_deep_clone(et)) { any = true; break; }
            if (!any) return v;
            Type* sty = xp_type(bt);
            Value* tmp = entry_alloca(sty, "tuple_dclone");
            B.CreateStore(coerce_value(v, sty), tmp);
            for (size_t i = 0; i < elems.size(); i++) {
                if (!type_needs_deep_clone(elems[i])) continue;
                Value* gep = B.CreateStructGEP(sty, tmp, (unsigned)i);
                Value* fv = B.CreateLoad(sty->getStructElementType((unsigned)i), gep);
                B.CreateStore(coerce_value(deep_clone_value(fv, elems[i]),
                                           sty->getStructElementType((unsigned)i)), gep);
            }
            return B.CreateLoad(sty, tmp);
        }
        if (std::string e = vec_elem_type(bt); !e.empty()) {
            Value* c = B.CreateCall(xprt("xprt_vec_clone", opaque_ptr(), {opaque_ptr()}),
                                    {v}, "vec_dclone");
            if (type_needs_deep_clone(e)) {
                Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {c});
                emit_index_loop(len, [&](Value* i) {
                    Value* raw = B.CreateCall(
                        xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {c, i});
                    Value* ev = deep_clone_value(load_element_raw(raw, e), e);
                    B.CreateCall(xprt("xprt_vec_set_word", B.getVoidTy(), {opaque_ptr(), B.getInt64Ty(), B.getInt64Ty()}),
                                 {c, i, store_element_raw(ev, e)});
                });
            }
            return c;
        }
        if (auto kv = map_kv_type(bt); !kv.first.empty()) {
            if (!type_needs_deep_clone(kv.first) &&
                !type_needs_deep_clone(kv.second))
                return B.CreateCall(xprt("xprt_hmap_clone", opaque_ptr(), {opaque_ptr()}),
                                    {v}, "map_dclone");
            // Rebuild into a fresh map with deep-cloned keys AND
            // values. xprt_hmap_clone shallow-copies key slots, so
            // a cloned map shared its keys with the source: neither
            // could destroy them (the Map key leak), and destroying
            // both would double-free. A rebuilt map uniquely owns
            // every key and value, exactly like the Set rebuild.
            Value* nm = spawn_map_handle(kv);
            Value* keys = B.CreateCall(xprt("xprt_hmap_keys", opaque_ptr(), {opaque_ptr()}), {v});
            Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {keys});
            const std::string kt = kv.first;
            const std::string vt = kv.second;
            emit_index_loop(len, [&](Value* i) {
                Value* kraw = B.CreateCall(
                    xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {keys, i});
                Value* ks = kraw;
                Value* vs = B.CreateCall(
                    xprt("xprt_hmap_get", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {v, ks});
                Value* dk = deep_clone_value(load_element_raw(ks, kt), kt);
                Value* dv = deep_clone_value(load_element_raw(vs, vt), vt);
                B.CreateCall(xprt("xprt_hmap_set", B.getVoidTy(),
                                  {opaque_ptr(), B.getInt64Ty(), B.getInt64Ty()}),
                             {nm, store_element_raw(dk, kt),
                              store_element_raw(dv, vt)});
            });
            B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {keys});
            return nm;
        }
        if (std::string se = set_elem_type(bt); !se.empty()) {
            if (!type_needs_deep_clone(se))
                return B.CreateCall(xprt("xprt_hset_clone", opaque_ptr(), {opaque_ptr()}),
                                    {v}, "set_dclone");
            // Elements that themselves contain handles cannot be
            // replaced in place inside a hash set; rebuild into a
            // fresh set whose elements are deep clones.
            Value* elems = B.CreateCall(xprt("xprt_hset_to_vec", opaque_ptr(), {opaque_ptr()}), {v});
            Value* ns = spawn_set_handle(se);
            Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {elems});
            emit_index_loop(len, [&](Value* i) {
                Value* raw = B.CreateCall(
                    xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {elems, i});
                Value* ev = deep_clone_value(load_element_raw(raw, se), se);
                B.CreateCall(xprt("xprt_hset_add", B.getInt32Ty(), {opaque_ptr(), B.getInt64Ty()}),
                             {ns, store_element_raw(ev, se)});
            });
            B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {elems});
            return ns;
        }
        if (auto fit = forge_field_types.find(bt);
            fit != forge_field_types.end() && forge_types.count(bt)) {
            bool any = false;
            for (auto& ft : fit->second) if (type_needs_deep_clone(ft)) { any = true; break; }
            if (!any) return v;
            StructType* sty = forge_types.at(bt);
            Value* tmp = entry_alloca(sty, "forge_dclone");
            B.CreateStore(coerce_value(v, sty), tmp);
            for (size_t i = 0; i < fit->second.size(); i++) {
                if (!type_needs_deep_clone(fit->second[i])) continue;
                Value* gep = B.CreateStructGEP(sty, tmp, (unsigned)i);
                Value* fv = B.CreateLoad(sty->getElementType(i), gep);
                B.CreateStore(coerce_value(deep_clone_value(fv, fit->second[i]),
                                           sty->getElementType(i)), gep);
            }
            return B.CreateLoad(sty, tmp);
        }
        {
            auto dit = enum_decls.find(bt);
            if (dit != enum_decls.end() && !enum_types.count(bt)) gen_enum(*dit->second);
            auto eit = enum_types.find(bt);
            if (eit != enum_types.end()) {
                const EnumInfo& ei = eit->second;
                bool any = false;
                for (auto& var : ei.variants) {
                    for (auto& ft : var.field_types)
                        if (type_needs_deep_clone(ft)) { any = true; break; }
                    if (any) break;
                }
                if (!any) return v;
                Value* tmp = entry_alloca(ei.type, "enum_dclone");
                B.CreateStore(coerce_value(v, ei.type), tmp);
                Value* payload = B.CreateStructGEP(ei.type, tmp, 1);
                Type* arr_ty = ei.type->getElementType(1);
                Value* tag = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ei.type, tmp, 0));
                Function* fn = B.GetInsertBlock()->getParent();
                BasicBlock* merge = BasicBlock::Create(ctx, "dclone_merge", fn);
                SwitchInst* sw = B.CreateSwitch(tag, merge, (unsigned)ei.variants.size());
                for (auto& var : ei.variants) {
                    bool var_any = false;
                    for (auto& ft : var.field_types)
                        if (type_needs_deep_clone(ft)) { var_any = true; break; }
                    if (!var_any) continue;
                    BasicBlock* bb = BasicBlock::Create(ctx, "dclone_var", fn);
                    sw->addCase(B.getInt32(var.tag), bb);
                    B.SetInsertPoint(bb);
                    for (size_t j = 0; j < var.field_types.size(); j++) {
                        if (!type_needs_deep_clone(var.field_types[j])) continue;
                        Value* fv = load_field(payload, arr_ty, var.field_off[j], var.field_types[j]);
                        Value* cv = deep_clone_value(fv, var.field_types[j]);
                        store_field(payload, arr_ty, var.field_off[j], var.field_types[j], cv);
                    }
                    B.CreateBr(merge);
                }
                B.SetInsertPoint(merge);
                return B.CreateLoad(ei.type, tmp);
            }
        }
        return v;
    }

    // ── Deterministic destruction (Stage 5) ───────────────────
    // Mirror of deep_clone_value: destroy_value releases exactly
    // what a deep clone retained/allocated. Per-type functions for
    // the same recursion reason as clone functions (Json).
    bool ASTCodegen::type_needs_destroy(const std::string& t) {
        return type_needs_deep_clone(t);
    }

    void ASTCodegen::destroy_value(Value* v, const std::string& src) {
        std::string bt = base_type_name(src);
        if (!type_needs_destroy(bt)) return;
        if (v->getType()->isPointerTy() && !is_container_src(bt) &&
            bt != "str" && bt != "string")
            v = coerce_value(v, xp_type(bt));
        B.CreateCall(destroy_fn_for(bt), {v});
    }

    // Destroy a container element in stored-slot form, freeing its
    // heap box when composite. Only for slots the container being
    // mutated/destroyed uniquely owns (never clone-body shallow
    // slots, which still alias the source container's boxes).
    void ASTCodegen::destroy_element_slot(Value* slot, const std::string& src) {
        std::string bt = base_type_name(src);
        if (!type_needs_destroy(bt)) return;
        destroy_value(load_element_raw(slot, bt), bt);
        if (is_composite_src(bt))
            B.CreateCall(xprt("free", B.getVoidTy(), {opaque_ptr()}),
                         {slot});
    }

    // Find the stored slot in a keys/elements snapshot equal to a
    // lookup slot. Map/Set remove must destroy the STORED key/
    // element (uniquely owned by the container), which the
    // runtime remove API does not hand back; the snapshot borrows
    // the slots, so recording the matching slot word and
    // destroying it after the remove is the ownership transfer.
    // Returns {found, slot}.
    std::pair<Value*, Value*> ASTCodegen::find_stored_slot(Value* snap, Value* lookup_slot,
                                               const std::string& src) {
        std::string bt = base_type_name(src);
        Value* found_slot = entry_alloca(B.getInt64Ty(), "stored_slot");
        Value* found_flag = entry_alloca(B.getInt1Ty(), "stored_found");
        B.CreateStore(B.getInt64(0), found_slot);
        B.CreateStore(B.getInt1(false), found_flag);
        Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {snap});
        emit_index_loop(len, [&](Value* i) {
            Value* raw = B.CreateCall(
                xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {snap, i});
            Value* slot = raw;
            Value* eq;
            if (bt == "str" || bt == "string") {
                Value* rc = B.CreateCall(
                    xprt("xprt_str_cmp", B.getInt32Ty(), {xpstr_ptr_ty(), xpstr_ptr_ty()}),
                    {B.CreateIntToPtr(slot, xpstr_ptr_ty()),
                     B.CreateIntToPtr(lookup_slot, xpstr_ptr_ty())});
                eq = B.CreateICmpEQ(rc, B.getInt32(0));
            } else if (is_composite_src(bt)) {
                Value* rc = B.CreateCall(
                    xprt("xprt_key_cmp", B.getInt32Ty(),
                         {opaque_ptr(), opaque_ptr(), opaque_ptr()}),
                    {slot,
                     B.CreateIntToPtr(lookup_slot, opaque_ptr()),
                     make_cstr(key_descriptor(bt))});
                eq = B.CreateICmpEQ(rc, B.getInt32(0));
            } else {
                eq = B.CreateICmpEQ(slot, lookup_slot);
            }
            Function* curf = B.GetInsertBlock()->getParent();
            BasicBlock* hit_bb = BasicBlock::Create(ctx, "stored_hit", curf);
            BasicBlock* next_bb = BasicBlock::Create(ctx, "stored_next", curf);
            B.CreateCondBr(eq, hit_bb, next_bb);
            B.SetInsertPoint(hit_bb);
            B.CreateStore(slot, found_slot);
            B.CreateStore(B.getInt1(true), found_flag);
            B.CreateBr(next_bb);
            B.SetInsertPoint(next_bb);
        });
        return {B.CreateLoad(B.getInt1Ty(), found_flag),
                B.CreateLoad(B.getInt64Ty(), found_slot)};
    }

    // Destroy a recorded stored slot if it was found.
    void ASTCodegen::destroy_found_slot(std::pair<Value*, Value*> found,
                            const std::string& src) {
        if (!type_needs_destroy(src)) return;
        Function* curf = B.GetInsertBlock()->getParent();
        BasicBlock* del_bb = BasicBlock::Create(ctx, "stored_destroy", curf);
        BasicBlock* done_bb = BasicBlock::Create(ctx, "stored_done", curf);
        B.CreateCondBr(found.first, del_bb, done_bb);
        B.SetInsertPoint(del_bb);
        destroy_element_slot(found.second, src);
        B.CreateBr(done_bb);
        B.SetInsertPoint(done_bb);
    }

    Function* ASTCodegen::destroy_fn_for(const std::string& src) {
        std::string bt = base_type_name(src);
        auto it = destroy_fns_.find(bt);
        if (it != destroy_fns_.end()) return it->second;
        Type* ty = xp_type(bt);
        auto* ft = FunctionType::get(B.getVoidTy(), {ty}, false);
        Function* fn = Function::Create(ft, Function::InternalLinkage,
                                        "__xpdestroy_" + sanitize_id(bt), &M);
        destroy_fns_[bt] = fn;
        auto saved_ip = B.saveIP();
        BasicBlock* entry = BasicBlock::Create(ctx, "entry", fn);
        B.SetInsertPoint(entry);
        emit_destroy_body(fn->getArg(0), bt);
        if (!xp_has_terminator(B.GetInsertBlock())) B.CreateRetVoid();
        // No verifyFunction here (see gen_pulse).
        B.restoreIP(saved_ip);
        return fn;
    }

    void ASTCodegen::emit_destroy_body(Value* v, const std::string& src) {
        std::string bt = base_type_name(src);
        if (bt == "str" || bt == "string") {
            B.CreateCall(xprt("xprt_str_release", B.getVoidTy(), {xpstr_ptr_ty()}), {v});
            return;
        }
        if (is_fn_src(bt)) {
            Value* cv = coerce_value(v, closure_ty());
            B.CreateCall(xprt("xprt_env_release", B.getVoidTy(), {opaque_ptr()}),
                         {B.CreateExtractValue(cv, {1})});
            return;
        }
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            Type* sty = xp_type(bt);
            Value* tmp = entry_alloca(sty, "tuple_destroy");
            B.CreateStore(coerce_value(v, sty), tmp);
            for (size_t i = 0; i < elems.size(); i++) {
                if (!type_needs_destroy(elems[i])) continue;
                Value* gep = B.CreateStructGEP(sty, tmp, (unsigned)i);
                destroy_value(B.CreateLoad(sty->getStructElementType((unsigned)i), gep), elems[i]);
            }
            return;
        }
        // Container handles may be null (declared, never assigned).
        auto guard_null = [&](const std::function<void()>& body) {
            Function* fn = B.GetInsertBlock()->getParent();
            BasicBlock* live = BasicBlock::Create(ctx, "destroy_live", fn);
            BasicBlock* done = BasicBlock::Create(ctx, "destroy_done", fn);
            Value* is_null = B.CreateICmpEQ(v, Constant::getNullValue(opaque_ptr()));
            B.CreateCondBr(is_null, done, live);
            B.SetInsertPoint(live);
            body();
            if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(done);
            B.SetInsertPoint(done);
        };
        if (std::string e = vec_elem_type(bt); !e.empty()) {
            guard_null([&] {
                if (type_needs_destroy(e)) {
                    Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {v});
                    emit_index_loop(len, [&](Value* i) {
                        Value* raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {v, i});
                        destroy_element_slot(raw, e);
                    });
                }
                B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {v});
            });
            return;
        }
        if (auto kv = map_kv_type(bt); !kv.first.empty()) {
            guard_null([&] {
                // Keys and values are uniquely owned (clone
                // rebuilds deep-cloning both), so destroy both.
                // Snapshots borrow the slots; the map is dying, so
                // destroying through them is the ownership transfer.
                if (type_needs_destroy(kv.first)) {
                    Value* keys = B.CreateCall(xprt("xprt_hmap_keys", opaque_ptr(), {opaque_ptr()}), {v});
                    Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {keys});
                    const std::string kt = kv.first;
                    emit_index_loop(len, [&](Value* i) {
                        Value* raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {keys, i});
                        destroy_element_slot(raw, kt);
                    });
                    B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {keys});
                }
                if (type_needs_destroy(kv.second)) {
                    Value* vals = B.CreateCall(xprt("xprt_hmap_values", opaque_ptr(), {opaque_ptr()}), {v});
                    Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {vals});
                    const std::string vt = kv.second;
                    emit_index_loop(len, [&](Value* i) {
                        Value* raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {vals, i});
                        destroy_element_slot(raw, vt);
                    });
                    B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {vals});
                }
                B.CreateCall(xprt("xprt_hmap_free", B.getVoidTy(), {opaque_ptr()}), {v});
            });
            return;
        }
        if (std::string se = set_elem_type(bt); !se.empty()) {
            guard_null([&] {
                if (type_needs_destroy(se)) {
                    Value* elems = B.CreateCall(xprt("xprt_hset_to_vec", opaque_ptr(), {opaque_ptr()}), {v});
                    Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {elems});
                    emit_index_loop(len, [&](Value* i) {
                        Value* raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {elems, i});
                        destroy_element_slot(raw, se);
                    });
                    B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {elems});
                }
                B.CreateCall(xprt("xprt_hset_free", B.getVoidTy(), {opaque_ptr()}), {v});
            });
            return;
        }
        if (auto fit = forge_field_types.find(bt);
            fit != forge_field_types.end() && forge_types.count(bt)) {
            StructType* sty = forge_types.at(bt);
            Value* tmp = entry_alloca(sty, "forge_destroy");
            B.CreateStore(coerce_value(v, sty), tmp);
            for (size_t i = 0; i < fit->second.size(); i++) {
                if (!type_needs_destroy(fit->second[i])) continue;
                Value* gep = B.CreateStructGEP(sty, tmp, (unsigned)i);
                destroy_value(B.CreateLoad(sty->getElementType(i), gep), fit->second[i]);
            }
            return;
        }
        {
            auto dit = enum_decls.find(bt);
            if (dit != enum_decls.end() && !enum_types.count(bt)) gen_enum(*dit->second);
            auto eit = enum_types.find(bt);
            if (eit != enum_types.end()) {
                const EnumInfo& ei = eit->second;
                Value* tmp = entry_alloca(ei.type, "enum_destroy");
                B.CreateStore(coerce_value(v, ei.type), tmp);
                Value* payload = B.CreateStructGEP(ei.type, tmp, 1);
                Type* arr_ty = ei.type->getElementType(1);
                Value* tag = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ei.type, tmp, 0));
                Function* fn = B.GetInsertBlock()->getParent();
                BasicBlock* merge = BasicBlock::Create(ctx, "destroy_merge", fn);
                SwitchInst* sw = B.CreateSwitch(tag, merge, (unsigned)ei.variants.size());
                for (auto& var : ei.variants) {
                    bool var_any = false;
                    for (auto& ft : var.field_types)
                        if (type_needs_destroy(ft)) { var_any = true; break; }
                    if (!var_any) continue;
                    BasicBlock* bb = BasicBlock::Create(ctx, "destroy_var", fn);
                    sw->addCase(B.getInt32(var.tag), bb);
                    B.SetInsertPoint(bb);
                    for (size_t j = 0; j < var.field_types.size(); j++) {
                        if (!type_needs_destroy(var.field_types[j])) continue;
                        destroy_value(load_field(payload, arr_ty, var.field_off[j],
                                                 var.field_types[j]),
                                      var.field_types[j]);
                    }
                    B.CreateBr(merge);
                }
                B.SetInsertPoint(merge);
                return;
            }
        }
    }

    // ── Structural equality (== / !=) ─────────────────────────
    // The C++ backends compare forge/enum/Vec/Map/Set values by
    // content; this backend used to throw on any struct operand
    // (enum/forge == crashed or errored) and silently compared
    // container HANDLES by address. Per-type eq functions, like
    // clone/destroy, so recursive types (Json) terminate codegen.
    // Borrowed element loads only: eq never clones or destroys.
    Value* ASTCodegen::eq_value(Value* a, Value* b, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt))
            throw std::runtime_error("operator `==` on a closure value is not "
                                     "supported (sema XP2064) in the LLVM backend");
        Type* ty = xp_type(bt);
        return B.CreateCall(eq_fn_for(bt),
                            {coerce_value(a, ty), coerce_value(b, ty)}, "veq");
    }

    Function* ASTCodegen::eq_fn_for(const std::string& src) {
        std::string bt = base_type_name(src);
        auto it = eq_fns_.find(bt);
        if (it != eq_fns_.end()) return it->second;
        Type* ty = xp_type(bt);
        auto* ft = FunctionType::get(B.getInt1Ty(), {ty, ty}, false);
        Function* fn = Function::Create(ft, Function::InternalLinkage,
                                        "__xpeq_" + sanitize_id(bt), &M);
        eq_fns_[bt] = fn;
        auto saved_ip = B.saveIP();
        BasicBlock* entry = BasicBlock::Create(ctx, "entry", fn);
        B.SetInsertPoint(entry);
        Value* res = emit_eq_body(fn->getArg(0), fn->getArg(1), bt);
        B.CreateRet(res);
        // No verifyFunction here (see gen_pulse).
        B.restoreIP(saved_ip);
        return fn;
    }

    Value* ASTCodegen::emit_eq_body(Value* a, Value* b, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt))
            throw std::runtime_error("operator `==` on a closure value is not "
                                     "supported (sema XP2064) in the LLVM backend");
        if (bt == "str" || bt == "string") {
            Value* rc = B.CreateCall(xprt("xprt_str_eq", B.getInt32Ty(),
                                          {xpstr_ptr_ty(), xpstr_ptr_ty()}), {a, b});
            return B.CreateICmpNE(rc, B.getInt32(0));
        }
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            Value* r = B.getInt1(true);
            for (size_t i = 0; i < elems.size(); i++)
                r = B.CreateAnd(r, eq_value(B.CreateExtractValue(a, {(unsigned)i}),
                                            B.CreateExtractValue(b, {(unsigned)i}),
                                            elems[i]));
            return r;
        }
        if (std::string e = vec_elem_type(bt); !e.empty()) {
            Value* la = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {a});
            Value* lb = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {b});
            Value* res = entry_alloca(B.getInt1Ty(), "eq_res");
            B.CreateStore(B.CreateICmpEQ(la, lb), res);
            // Only walk elements when lengths match (else b.get panics).
            Value* n = B.CreateSelect(B.CreateICmpEQ(la, lb), la, B.getInt64(0));
            emit_index_loop(n, [&](Value* i) {
                Value* ra = B.CreateCall(xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {a, i});
                Value* rb = B.CreateCall(xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {b, i});
                Value* ev = eq_value(load_element_raw(ra, e),
                                     load_element_raw(rb, e), e);
                B.CreateStore(B.CreateAnd(B.CreateLoad(B.getInt1Ty(), res), ev), res);
            });
            return B.CreateLoad(B.getInt1Ty(), res);
        }
        if (auto kv = map_kv_type(bt); !kv.first.empty()) {
            Value* la = B.CreateCall(xprt("xprt_hmap_len", B.getInt64Ty(), {opaque_ptr()}), {a});
            Value* lb = B.CreateCall(xprt("xprt_hmap_len", B.getInt64Ty(), {opaque_ptr()}), {b});
            Value* res = entry_alloca(B.getInt1Ty(), "eq_res");
            B.CreateStore(B.CreateICmpEQ(la, lb), res);
            Value* keys = B.CreateCall(xprt("xprt_hmap_keys", opaque_ptr(), {opaque_ptr()}), {a});
            Value* n = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {keys});
            const std::string vt = kv.second;
            emit_index_loop(n, [&](Value* i) {
                Value* kraw = B.CreateCall(xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {keys, i});
                Value* ks = kraw;
                Value* has = B.CreateCall(xprt("xprt_hmap_has", B.getInt32Ty(),
                                               {opaque_ptr(), B.getInt64Ty()}), {b, ks});
                Function* fn = B.GetInsertBlock()->getParent();
                BasicBlock* cmp_bb = BasicBlock::Create(ctx, "eq_map_cmp", fn);
                BasicBlock* merge = BasicBlock::Create(ctx, "eq_map_merge", fn);
                B.CreateCondBr(B.CreateICmpNE(has, B.getInt32(0)), cmp_bb, merge);
                // Missing key: result false (stored on the merge path
                // only when has==0; use a select on the loaded value).
                B.SetInsertPoint(cmp_bb);
                Value* va = B.CreateCall(xprt("xprt_hmap_get", B.getInt64Ty(),
                                              {opaque_ptr(), B.getInt64Ty()}), {a, ks});
                Value* vb = B.CreateCall(xprt("xprt_hmap_get", B.getInt64Ty(),
                                              {opaque_ptr(), B.getInt64Ty()}), {b, ks});
                Value* ev = eq_value(load_element_raw(va, vt), load_element_raw(vb, vt), vt);
                B.CreateStore(B.CreateAnd(B.CreateLoad(B.getInt1Ty(), res), ev), res);
                B.CreateBr(merge);
                B.SetInsertPoint(merge);
                B.CreateStore(B.CreateAnd(B.CreateLoad(B.getInt1Ty(), res),
                                          B.CreateICmpNE(has, B.getInt32(0))), res);
            });
            B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {keys});
            return B.CreateLoad(B.getInt1Ty(), res);
        }
        if (std::string se = set_elem_type(bt); !se.empty()) {
            Value* la = B.CreateCall(xprt("xprt_hset_len", B.getInt64Ty(), {opaque_ptr()}), {a});
            Value* lb = B.CreateCall(xprt("xprt_hset_len", B.getInt64Ty(), {opaque_ptr()}), {b});
            Value* res = entry_alloca(B.getInt1Ty(), "eq_res");
            B.CreateStore(B.CreateICmpEQ(la, lb), res);
            Value* elems = B.CreateCall(xprt("xprt_hset_to_vec", opaque_ptr(), {opaque_ptr()}), {a});
            Value* n = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {elems});
            emit_index_loop(n, [&](Value* i) {
                Value* raw = B.CreateCall(xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {elems, i});
                Value* has = B.CreateCall(xprt("xprt_hset_has", B.getInt32Ty(),
                                               {opaque_ptr(), B.getInt64Ty()}),
                                          {b, raw});
                B.CreateStore(B.CreateAnd(B.CreateLoad(B.getInt1Ty(), res),
                                          B.CreateICmpNE(has, B.getInt32(0))), res);
            });
            B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {elems});
            return B.CreateLoad(B.getInt1Ty(), res);
        }
        if (auto fit = forge_field_types.find(bt);
            fit != forge_field_types.end() && forge_types.count(bt)) {
            Value* r = B.getInt1(true);
            for (size_t i = 0; i < fit->second.size(); i++)
                r = B.CreateAnd(r, eq_value(B.CreateExtractValue(a, {(unsigned)i}),
                                            B.CreateExtractValue(b, {(unsigned)i}),
                                            fit->second[i]));
            return r;
        }
        {
            auto dit = enum_decls.find(bt);
            if (dit != enum_decls.end() && !enum_types.count(bt)) gen_enum(*dit->second);
            auto eit = enum_types.find(bt);
            if (eit != enum_types.end()) {
                const EnumInfo& ei = eit->second;
                Value* ta = entry_alloca(ei.type, "eq_a");
                Value* tb = entry_alloca(ei.type, "eq_b");
                B.CreateStore(coerce_value(a, ei.type), ta);
                B.CreateStore(coerce_value(b, ei.type), tb);
                Value* tag_a = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ei.type, ta, 0));
                Value* tag_b = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ei.type, tb, 0));
                Value* res = entry_alloca(B.getInt1Ty(), "eq_res");
                B.CreateStore(B.CreateICmpEQ(tag_a, tag_b), res);
                Function* fn = B.GetInsertBlock()->getParent();
                BasicBlock* merge = BasicBlock::Create(ctx, "eq_merge", fn);
                // Only the ACTIVE variant's payload may be read: the
                // other variants' words are uninitialised/zero and a
                // str field there is not a valid XpStr*.
                SwitchInst* sw = B.CreateSwitch(tag_a, merge, (unsigned)ei.variants.size());
                Type* arr_ty = ei.type->getElementType(1);
                for (auto& var : ei.variants) {
                    if (var.field_types.empty()) continue;
                    BasicBlock* bb = BasicBlock::Create(ctx, "eq_var", fn);
                    sw->addCase(B.getInt32(var.tag), bb);
                    B.SetInsertPoint(bb);
                    Value* pa = B.CreateStructGEP(ei.type, ta, 1);
                    Value* pb = B.CreateStructGEP(ei.type, tb, 1);
                    Value* r = B.CreateLoad(B.getInt1Ty(), res);
                    for (size_t j = 0; j < var.field_types.size(); j++)
                        r = B.CreateAnd(r, eq_value(
                            load_field(pa, arr_ty, var.field_off[j], var.field_types[j]),
                            load_field(pb, arr_ty, var.field_off[j], var.field_types[j]),
                            var.field_types[j]));
                    B.CreateStore(r, res);
                    B.CreateBr(merge);
                }
                B.SetInsertPoint(merge);
                return B.CreateLoad(B.getInt1Ty(), res);
            }
        }
        // Scalars: float (NaN != NaN, as on the C++ backends), int,
        // bool, char, sized numerics.
        if (a->getType()->isFloatingPointTy()) return B.CreateFCmpOEQ(a, b);
        if (a->getType()->isIntegerTy()) return B.CreateICmpEQ(a, b);
        throw std::runtime_error("operator `==` on a value of type '" + bt +
                                 "' is not supported by the LLVM backend");
    }

    // Register a slot as owned by the current frame (idempotent by
    // slot pointer). A newly registered slot is null-initialised so
    // release-old / function-exit destroy is safe on paths where
    // the declaration never executed.
    bool ASTCodegen::ensure_owned(Value* slot, Type* ty, const std::string& src) {
        if (!owned_active_ || !slot || !ty) return false;
        std::string bt = base_type_name(src);
        if (!type_needs_destroy(bt)) return false;
        for (auto& o : cur_owned_) if (o.slot == slot) return true;
        cur_owned_.push_back({slot, ty, bt});
        // Null-initialise in the ENTRY block, not at the declaration
        // site: a declaration inside a loop re-executes its store
        // every iteration, and nulling there would lose the
        // previous iteration's value before release-old destroys it.
        if (auto* ai = dyn_cast<AllocaInst>(slot)) {
            // Immediately after the alloca itself (owned slots are
            // entry-block allocas, so this runs once at frame entry
            // and dominates every use).
            auto saved = B.saveIP();
            B.SetInsertPoint(ai->getParent(), std::next(ai->getIterator()));
            B.CreateStore(Constant::getNullValue(ty), slot);
            B.restoreIP(saved);
        } else {
            B.CreateStore(Constant::getNullValue(ty), slot);
        }
        return true;
    }

    bool ASTCodegen::is_owned_slot(Value* slot) {
        for (auto& o : cur_owned_) if (o.slot == slot) return true;
        return false;
    }

    // Destroy the value currently in an owned slot and null it.
    void ASTCodegen::release_owned_slot(Value* slot) {
        for (auto& o : cur_owned_) {
            if (o.slot != slot) continue;
            destroy_value(B.CreateLoad(o.ty, o.slot), o.src);
            B.CreateStore(Constant::getNullValue(o.ty), o.slot);
            return;
        }
    }

    // Destroy every owned slot (reverse declaration order), before
    // a return. Slots stay registered; a later path in the same
    // frame would see nulls, which destroy safely.
    void ASTCodegen::emit_owned_releases() {
        for (int i = (int)cur_owned_.size() - 1; i >= 0; i--) {
            auto o = cur_owned_[i];
            destroy_value(B.CreateLoad(o.ty, o.slot), o.src);
            B.CreateStore(Constant::getNullValue(o.ty), o.slot);
        }
    }

    // Declared source type of fn's parameter `idx` ("" if unknown).
    std::string ASTCodegen::param_src_of(Function* fn, size_t idx) {
        if (!fn) return "";
        auto it = fn_param_src_.find(fn->getName().str());
        if (it == fn_param_src_.end() || idx >= it->second.size()) return "";
        return it->second[idx];
    }

    // True when an `own` argument is a place rooted at a slot this
    // frame owns (a local/parameter binding, or a field chain rooted
    // at one): sema's move tracking guarantees the place is not read
    // again before reinitialisation, so the value can truly move —
    // the callee destroys it and transfer_own_arg nulls the place.
    bool ASTCodegen::own_arg_is_frame_move(const ASTNode* arg_node) {
        const ASTNode* root = arg_node;
        while (root && root->kind == NodeKind::MemberExpr &&
               !root->children.empty() && root->children[0])
            root = root->children[0].get();
        if (!root || (root->kind != NodeKind::Identifier &&
                      root->kind != NodeKind::PathExpr))
            return false;
        Value* slot = lookup(root->value);
        return slot && is_owned_slot(slot);
    }

    // An `own` argument that is NOT a frame-owned place must be
    // cloned before the call, matching the other backends' copy
    // semantics for `own` parameters. The reachable cases are a
    // closure capture (`take(xs)` / `take(h.items)` inside a lambda:
    // the env snapshot persists across calls and its destructor
    // destroys it, so handing the callee the snapshot's own handle
    // double-frees and poisons later calls), a live global, and a
    // field of a fresh temporary (`take(make().items)`: statement-end
    // temp destruction destroys the temporary). Borrowed roots
    // (`ref`/`mut_ref`/`self`) are rejected by sema (XP3006) before
    // codegen, so cloning them here is unreachable but harmless.
    // Fresh values and frame-owned places move as-is.
    Value* ASTCodegen::maybe_clone_own_arg(const ASTNode* arg_node,
                               const std::string& param_src, Value* v) {
        if (!arg_node || !v) return v;
        if (param_src.compare(0, 4, "own ") != 0) return v;
        if (arg_node->kind != NodeKind::Identifier &&
            arg_node->kind != NodeKind::MemberExpr)
            return v;
        if (is_fresh_value_expr(*arg_node)) return v;
        if (own_arg_is_frame_move(arg_node)) return v;
        std::string bt = base_type_name(param_src);
        if (!type_needs_destroy(bt)) return v;
        return deep_clone_value(coerce_value(v, xp_type(bt)), bt);
    }

    // An `own` argument transfers ownership to the callee: null the
    // caller's slot after the call so this frame does not also
    // destroy the value the callee now owns.
    void ASTCodegen::transfer_own_arg(const ASTNode* arg_node, const std::string& param_src) {
        // A fresh temporary moved into `own` is owned by the
        // callee now; the caller's statement must not destroy it.
        if (param_src.compare(0, 4, "own ") == 0)
            mark_temp_transferred_node(arg_node);
        if (!arg_node) return;
        if (param_src.compare(0, 4, "own ") != 0) return;
        if (arg_node->kind == NodeKind::Identifier) {
            Value* slot = lookup(arg_node->value);
            if (!slot || !is_owned_slot(slot)) return;
            for (auto& o : cur_owned_)
                if (o.slot == slot) B.CreateStore(Constant::getNullValue(o.ty), o.slot);
            return;
        }
        // Partial move: `take(h.items)` hands the field's handle to
        // the callee, which destroys it, but the parent forge is
        // still owned here and its destroy walks every field — so
        // the moved-from field must be nulled in place (destroy is
        // null-guarded), exactly as a whole-variable move nulls its
        // slot above. Without this the field buffer is freed twice
        // (once by the callee's own parameter, once by the parent's
        // destroy). Only a frame-owned root truly moves: a capture /
        // global / temporary field was cloned by maybe_clone_own_arg
        // before the call, so its place must be left intact.
        // gen_place emits no re-evaluation of the argument, so
        // resolving the place again after the call is side-effect
        // free. A later `h.items = ...` reinitialises the place.
        if (arg_node->kind == NodeKind::MemberExpr &&
            own_arg_is_frame_move(arg_node)) {
            Place p = gen_place(*arg_node);
            if (p.addr && p.ty)
                B.CreateStore(Constant::getNullValue(p.ty), p.addr);
        }
    }

    void ASTCodegen::transfer_own_args(Function* fn,
                           const std::vector<const ASTNode*>& arg_nodes,
                           size_t param_offset) {
        if (!fn) return;
        auto it = fn_param_src_.find(fn->getName().str());
        if (it == fn_param_src_.end()) return;
        for (size_t i = 0; i < arg_nodes.size(); i++) {
            size_t pi = i + param_offset;
            if (pi < it->second.size()) transfer_own_arg(arg_nodes[i], it->second[pi]);
        }
    }

    // True when an initializer expression already yields a fresh /
    // uniquely-owned value (call result clone, spawn, lambda,
    // literal), so binding it needs no extra deep clone retain.
    bool ASTCodegen::is_fresh_value_expr(const ASTNode& e) {
        // Call results already carry one owned reference (return
        // sites clone/retain), spawn/tuple fields are cloned at
        // construction. A string literal / f-string / concat is a
        // fresh XpStr allocation this expression uniquely owns:
        // str clone is a DEEP COPY (xprt_str_clone), so cloning a
        // literal into an owned slot leaked the original. A lambda
        // env starts at refcount 0 and is retained by clone, so it
        // is not fresh. Runtime intrinsics (xp_str_slice and
        // friends, extern "C" str returns) hand back a refcount-0
        // XpStr whose clone is likewise a copy — not fresh here
        // because their other callers expect the clone.
        if (e.kind == NodeKind::SpawnExpr || e.kind == NodeKind::TupleExpr ||
            e.kind == NodeKind::StringLit || e.kind == NodeKind::FStringLit)
            return true;
        if (e.kind == NodeKind::BinaryOp && e.value == "+" &&
            static_src_of(e) == "str")
            return true;
        // Enum construction (Enum.Variant / Realm::Enum::Variant):
        // payload fields were cloned at construction, the value
        // itself is fresh.
        if (e.kind == NodeKind::MemberExpr && !e.children.empty() &&
            e.children[0] &&
            (e.children[0]->kind == NodeKind::Identifier ||
             e.children[0]->kind == NodeKind::PathExpr) &&
            enum_types.count(resolve_type_name(e.children[0]->value)) &&
            !lookup(e.children[0]->value))
            return true;
        if (e.kind == NodeKind::PathExpr) {
            size_t cc = e.value.rfind("::");
            if (cc != std::string::npos &&
                enum_types.count(e.value.substr(0, cc)))
                return true;
            return false;
        }
        if (e.kind != NodeKind::CallExpr) return false;
        if (!e.children.empty() && e.children[0] &&
            e.children[0]->kind == NodeKind::Identifier) {
            const std::string& cn = e.children[0]->value;
            if (cn.compare(0, 7, "xp_str_") == 0 ||
                cn.compare(0, 5, "xprt_") == 0) return false;
            auto sh = extern_shapes.find(cn);
            if (sh != extern_shapes.end() && sh->second.str_ret) return false;
        }
        return true;
    }

    // A runtime snapshot Vec (Map.keys/values, Set.to_vec) holds
    // BORROWED element slots owned by the source container. Clone
    // it so the result is a uniquely-owned Vec whose elements are
    // retained/boxed copies, then free the snapshot handle.
    Value* ASTCodegen::owned_snapshot(Value* snap, const std::string& elem_src) {
        Value* out = deep_clone_value(snap, "Vec<" + elem_src + ">");
        B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {snap});
        return out;
    }

    // Type name with ownership qualifiers removed ("mut_ref IoError" ->
    // "IoError"): qualifiers change passing, not layout.
    std::string ASTCodegen::base_type_name(const std::string& t) {
        std::string s = t;
        for (;;) {
            if (s.compare(0, 8, "mut_ref ") == 0)     s = s.substr(8);
            else if (s.compare(0, 4, "ref ") == 0)    s = s.substr(4);
            else if (s.compare(0, 4, "own ") == 0)    s = s.substr(4);
            else break;
        }
        return s;
    }

    // Width, in 8-byte words, that a value of source type `t` occupies when
    // stored INLINE in an enum payload. Scalars, pointers (str, Vec) and
    // widened bool/double are one word. A nested enum takes its full struct
    // (tag word + payload words). A forge takes the sum of its fields'
    // widths — it is flattened into the payload the same way, so a
    // Result<str, IoError> is a plain value with no hidden allocation,
    // exactly like the C++ backends' by-value variant payload. A forge
    // that contains itself by value has no finite width and is rejected
    // loudly (forge_sizing is the cycle guard), never mis-sized.
    unsigned ASTCodegen::field_words_of(const std::string& t) {
        std::string bt = base_type_name(t);
        if (is_fn_src(bt)) return 2;
        if (is_tuple_src(bt)) {
            unsigned w = 0;
            for (auto& et : tuple_elem_types(bt)) w += field_words_of(et);
            return std::max(1u, w);
        }
        auto eit = enum_types.find(bt);
        if (eit != enum_types.end()) return 1 + std::max(1u, eit->second.slots);
        // An enum reached only through a forge's field may not be sized
        // yet (gen_enum's own dependency step only covers direct enum
        // fields): size it on demand, as gen_enum does for its fields.
        auto dit = enum_decls.find(bt);
        if (dit != enum_decls.end()) {
            gen_enum(*dit->second);
            auto eit2 = enum_types.find(bt);
            if (eit2 != enum_types.end()) return 1 + std::max(1u, eit2->second.slots);
        }
        auto fit = forge_field_types.find(bt);
        if (fit != forge_field_types.end()) {
            if (!forge_sizing.insert(bt).second)
                throw std::runtime_error("forge '" + bt + "' contains itself by value "
                    "(directly or through another forge/enum); a recursive type needs an "
                    "indirect payload, which the LLVM backend does not support yet");
            unsigned w = 0;
            for (auto& ft : fit->second) w += field_words_of(ft);
            forge_sizing.erase(bt);
            return std::max(1u, w);
        }
        if (forge_types.count(bt))
            throw std::runtime_error("forge-typed enum payload '" + bt +
                                     "' has no recorded field layout (compiler bug)");
        return 1;
    }

    // Store `val` (as produced by gen_expr) into payload word offset `off`
    // of the payload array `payload`, of source type `src`.
    void ASTCodegen::store_field(Value* payload, Type* arr_ty, unsigned off,
                     const std::string& src, Value* val) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt)) {
            Value* cv = coerce_value(val, closure_ty());
            for (unsigned k = 0; k < 2; k++) {
                Value* word = B.CreatePtrToInt(B.CreateExtractValue(cv, {k}), B.getInt64Ty());
                Value* dst = B.CreateInBoundsGEP(arr_ty, payload,
                                                 {B.getInt32(0), B.getInt32(off + k)});
                B.CreateStore(word, dst);
            }
            return;
        }
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            Type* sty = xp_type(bt);
            Value* srcp = val;
            if (!val->getType()->isPointerTy()) {
                srcp = entry_alloca(sty, "tuple_tmp");
                B.CreateStore(coerce_value(val, sty), srcp);
            }
            unsigned foff = off;
            for (size_t i = 0; i < elems.size(); i++) {
                Value* fv = B.CreateLoad(sty->getStructElementType((unsigned)i),
                                         B.CreateStructGEP(sty, srcp, (unsigned)i));
                store_field(payload, arr_ty, foff, elems[i], fv);
                foff += field_words_of(elems[i]);
            }
            return;
        }
        auto fit = forge_field_types.find(bt);
        if (fit != forge_field_types.end() && forge_types.count(bt)) {
            // Forge payload: flatten the struct into consecutive payload
            // words, field by field (recursing for enum/forge fields).
            // gen_expr yields a pointer to the forge's alloca (spawn) or
            // the struct value (a variable load); normalise to a pointer.
            StructType* sty = forge_types.at(bt);
            Value* srcp = val;
            if (!val->getType()->isPointerTy()) {
                srcp = entry_alloca(sty, "forge_tmp");
                B.CreateStore(val, srcp);
            }
            unsigned foff = off;
            for (size_t i = 0; i < fit->second.size(); i++) {
                Value* fv = B.CreateLoad(sty->getElementType(i),
                                         B.CreateStructGEP(sty, srcp, (unsigned)i));
                store_field(payload, arr_ty, foff, fit->second[i], fv);
                foff += field_words_of(fit->second[i]);
            }
            return;
        }
        auto eit = enum_types.find(bt);
        if (eit != enum_types.end()) {
            // Nested enum: gen_expr yields a pointer to its alloca (or the
            // struct value). Copy its words into consecutive payload words.
            const EnumInfo& ie = eit->second;
            unsigned w = 1 + std::max(1u, ie.slots);
            Value* srcp = val;
            if (!val->getType()->isPointerTy()) {
                srcp = entry_alloca(ie.type, "nest_tmp");
                B.CreateStore(val, srcp);
            }
            for (unsigned k = 0; k < w; k++) {
                // word k of the inner struct: word 0 is the i32 tag (widened),
                // words 1.. are its payload array elements.
                Value* word;
                if (k == 0) {
                    Value* t = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ie.type, srcp, 0));
                    word = B.CreateZExt(t, B.getInt64Ty());
                } else {
                    Value* ip = B.CreateStructGEP(ie.type, srcp, 1);
                    Value* eg = B.CreateInBoundsGEP(ie.type->getElementType(1), ip,
                                                    {B.getInt32(0), B.getInt32(k - 1)});
                    word = B.CreateLoad(B.getInt64Ty(), eg);
                }
                Value* dst = B.CreateInBoundsGEP(arr_ty, payload, {B.getInt32(0), B.getInt32(off + k)});
                B.CreateStore(word, dst);
            }
            return;
        }
        Value* dst = B.CreateInBoundsGEP(arr_ty, payload, {B.getInt32(0), B.getInt32(off)});
        B.CreateStore(to_slot(val), dst);
    }

    // Inverse: read the field of source type `src` at payload word `off`.
    // A nested enum is rebuilt into a fresh alloca and returned as the
    // struct VALUE (so callers can store it like any other struct).
    Value* ASTCodegen::load_field(Value* payload, Type* arr_ty, unsigned off, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt)) {
            Value* out = Constant::getNullValue(closure_ty());
            for (unsigned k = 0; k < 2; k++) {
                Value* sp = B.CreateInBoundsGEP(arr_ty, payload,
                                                {B.getInt32(0), B.getInt32(off + k)});
                Value* word = B.CreateLoad(B.getInt64Ty(), sp);
                out = B.CreateInsertValue(out, B.CreateIntToPtr(word, opaque_ptr()), {k});
            }
            return out;
        }
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            Type* sty = xp_type(bt);
            Value* tmp = entry_alloca(sty, "tuple_val");
            B.CreateStore(Constant::getNullValue(sty), tmp);
            unsigned foff = off;
            for (size_t i = 0; i < elems.size(); i++) {
                Value* fv = load_field(payload, arr_ty, foff, elems[i]);
                B.CreateStore(coerce_value(fv, sty->getStructElementType((unsigned)i)),
                              B.CreateStructGEP(sty, tmp, (unsigned)i));
                foff += field_words_of(elems[i]);
            }
            return B.CreateLoad(sty, tmp);
        }
        auto fit = forge_field_types.find(bt);
        if (fit != forge_field_types.end() && forge_types.count(bt)) {
            // Forge payload: rebuild the struct into a fresh alloca and
            // return it as the struct VALUE, like the nested-enum path
            // below — so probe bindings, `?` and ordinary stores can treat
            // it like any other struct value.
            StructType* sty = forge_types.at(bt);
            Value* tmp = entry_alloca(sty, "forge_val");
            unsigned foff = off;
            for (size_t i = 0; i < fit->second.size(); i++) {
                Value* fv = load_field(payload, arr_ty, foff, fit->second[i]);
                B.CreateStore(fv, B.CreateStructGEP(sty, tmp, (unsigned)i));
                foff += field_words_of(fit->second[i]);
            }
            return B.CreateLoad(sty, tmp);
        }
        auto eit = enum_types.find(bt);
        if (eit != enum_types.end()) {
            const EnumInfo& ie = eit->second;
            unsigned w = 1 + std::max(1u, ie.slots);
            Value* tmp = entry_alloca(ie.type, "nest_val");
            for (unsigned k = 0; k < w; k++) {
                Value* sp = B.CreateInBoundsGEP(arr_ty, payload, {B.getInt32(0), B.getInt32(off + k)});
                Value* word = B.CreateLoad(B.getInt64Ty(), sp);
                if (k == 0) {
                    B.CreateStore(B.CreateTrunc(word, B.getInt32Ty()), B.CreateStructGEP(ie.type, tmp, 0));
                } else {
                    Value* ip = B.CreateStructGEP(ie.type, tmp, 1);
                    Value* eg = B.CreateInBoundsGEP(ie.type->getElementType(1), ip,
                                                    {B.getInt32(0), B.getInt32(k - 1)});
                    B.CreateStore(word, eg);
                }
            }
            return B.CreateLoad(ie.type, tmp);
        }
        Value* sp = B.CreateInBoundsGEP(arr_ty, payload, {B.getInt32(0), B.getInt32(off)});
        return from_slot(B.CreateLoad(B.getInt64Ty(), sp), src);
    }

    const ASTCodegen::EnumVariantInfo* ASTCodegen::find_variant(const EnumInfo& e, const std::string& vname) {
        for (auto& v : e.variants) if (v.name == vname) return &v;
        return nullptr;
    }

    // Build `Enum.Variant(args...)` (or the bare `Enum.Variant`) in a fresh
    // alloca and return a POINTER to it — the same convention SpawnExpr
    // uses, so ReturnStmt / AtomDecl / call-argument paths that already
    // "load through a pointer when a struct is expected" work unchanged.
    // Returns nullptr when `enum_name` is not a registered enum, so the
    // caller can fall through to ordinary call/member handling.
    Value* ASTCodegen::gen_enum_construct(const std::string& enum_name_in, const std::string& vname,
                              const std::vector<ASTNodePtr>& args) {
        // Bare enum name inside its realm resolves qualified.
        std::string enum_name = resolve_type_name(enum_name_in);
        auto eit = enum_types.find(enum_name);
        if (eit == enum_types.end()) return nullptr;
        const EnumInfo& e = eit->second;
        const EnumVariantInfo* v = find_variant(e, vname);
        if (!v) throw std::runtime_error("enum '" + enum_name + "' has no variant '" + vname + "'");
        if (args.size() != v->field_types.size())
            throw std::runtime_error("variant '" + enum_name + "." + vname + "' takes " +
                std::to_string(v->field_types.size()) + " argument(s), got " +
                std::to_string(args.size()));

        // Evaluate arguments BEFORE creating the alloca's stores so a
        // nested construction (Result.Ok(Option.Some(3))) has finished
        // building its own alloca first.
        std::vector<Value*> vals;
        for (size_t i = 0; i < args.size(); i++) {
            Value* av = gen_expr(*args[i]);
            if (!is_fresh_value_expr(*args[i]))
                av = deep_clone_value(av, v->field_types[i]);
            else
                mark_temp_transferred_node(args[i].get());
            vals.push_back(av);
        }

        Value* slot_mem = entry_alloca(e.type, enum_name + "_" + vname);
        // Zero the whole value first so unused payload words are
        // deterministic (matters for any future by-value equality/hash).
        B.CreateStore(Constant::getNullValue(e.type), slot_mem);
        B.CreateStore(B.getInt32(v->tag), B.CreateStructGEP(e.type, slot_mem, 0));
        Value* payload = B.CreateStructGEP(e.type, slot_mem, 1);
        Type* arr_ty = e.type->getElementType(1);
        for (size_t i = 0; i < vals.size(); i++) {
            store_field(payload, arr_ty, v->field_off[i], v->field_types[i], vals[i]);
        }
        return slot_mem;
    }

    // `a && b` / `a || b` with real short-circuit evaluation: the right
    // operand is lowered into its OWN block that only runs when the left one
    // does not already decide the result. Previously both operands were
    // evaluated up front and then and/or-ed, so `flag && risky()` ran
    // risky() (and its side effects, or a `?` early return) even when flag
    // was false.
    Value* ASTCodegen::gen_short_circuit(const ASTNode& n, bool is_and) {
        auto to_i1 = [&](Value* v) -> Value* {
            if (v->getType()->isIntegerTy(1)) return v;
            if (v->getType()->isDoubleTy())   return B.CreateFCmpUNE(v, ConstantFP::get(v->getType(), 0.0));
            return B.CreateICmpNE(v, Constant::getNullValue(v->getType()));
        };
        Value* L = to_i1(gen_expr(*n.children[0]));
        Function* fn = B.GetInsertBlock()->getParent();
        BasicBlock* lhs_bb = B.GetInsertBlock();
        BasicBlock* rhs_bb = BasicBlock::Create(ctx, is_and ? "and_rhs" : "or_rhs", fn);
        BasicBlock* end_bb = BasicBlock::Create(ctx, is_and ? "and_end" : "or_end", fn);
        if (is_and) B.CreateCondBr(L, rhs_bb, end_bb);
        else        B.CreateCondBr(L, end_bb, rhs_bb);
        B.SetInsertPoint(rhs_bb);
        push_temp_scope();
        Value* R = to_i1(gen_expr(*n.children[1]));
        pop_temp_scope();
        // The right operand can itself create blocks (a nested `&&`, or a
        // `?`), so the phi's incoming edge is the block we END in.
        BasicBlock* rhs_end = B.GetInsertBlock();
        B.CreateBr(end_bb);
        B.SetInsertPoint(end_bb);
        PHINode* phi = B.CreatePHI(B.getInt1Ty(), 2, is_and ? "and_res" : "or_res");
        phi->addIncoming(B.getInt1(is_and ? 0 : 1), lhs_bb);
        phi->addIncoming(R, rhs_end);
        return phi;
    }

    // ── `?` (error propagation) ───────────────────────────────
    // Shape of an enum for `?`: 1 = Result-like (Ok(T) + Err(E)),
    // 2 = Option-like (Some(T) + fieldless None), 0 = neither. Decided by
    // variant shape, not the enum's name — the same rule the analyzer and
    // the C++ backend use, so all three agree on what `?` accepts.
    int ASTCodegen::try_kind(const EnumInfo& e) {
        const EnumVariantInfo *ok = nullptr, *err = nullptr, *some = nullptr, *none = nullptr;
        for (auto& v : e.variants) {
            if (v.name == "Ok")   ok   = &v;
            if (v.name == "Err")  err  = &v;
            if (v.name == "Some") some = &v;
            if (v.name == "None") none = &v;
        }
        if (ok && err && ok->field_types.size() == 1 && err->field_types.size() == 1) return 1;
        if (some && none && some->field_types.size() == 1 && none->field_types.empty()) return 2;
        return 0;
    }

    // "enum.Result__int__str" (an LLVM struct type) -> "Result__int__str"; "" if not an enum.
    std::string ASTCodegen::enum_name_of_type(Type* t) {
        if (auto* st = dyn_cast_or_null<StructType>(t)) {
            if (st->hasName()) {
                llvm::StringRef sn = st->getName();
                if (sn.starts_with("enum.")) return sn.substr(5).str();
            }
        }
        return std::string();
    }

    // Source type string of what `expr?` evaluates to (the Ok/Some payload
    // type), or "" when it cannot be determined statically. Needed so
    // `atom x = f()?` gets a slot of the right type BEFORE the initializer
    // is lowered: an unannotated atom otherwise defaults to i64, which
    // would silently reinterpret a str pointer or an enum as an integer.
    std::string ASTCodegen::propagate_ok_type(const ASTNode& prop) {
        if (prop.children.empty() || !prop.children[0]) return std::string();
        const ASTNode& op = *prop.children[0];
        std::string ename;
        if (op.kind == NodeKind::CallExpr && !op.children.empty() && op.children[0] &&
            op.children[0]->kind == NodeKind::Identifier) {
            if (Function* callee = lookup_fn(op.children[0]->value))
                ename = enum_name_of_type(callee->getReturnType());
        } else if (op.kind == NodeKind::Identifier) {
            ename = enum_name_of_type(lookup_type(op.value));
        } else if (op.kind == NodeKind::PropagateExpr) {
            std::string inner = propagate_ok_type(op);
            if (enum_types.count(inner)) ename = inner;
        }
        auto eit = enum_types.find(ename);
        if (eit == enum_types.end()) return std::string();
        for (auto& v : eit->second.variants)
            if ((v.name == "Ok" || v.name == "Some") && v.field_types.size() == 1)
                return v.field_types[0];
        return std::string();
    }

    // `expr?`: evaluate expr (a Result-like or Option-like enum); if it is
    // the failure variant, RETURN the failure from the enclosing pulse right
    // away (rebuilt in that pulse's own return type, error payload carried
    // through unchanged); otherwise the value is the success payload.
    // Previously this fell through to gen_expr's default and yielded a
    // constant 0: `?` compiled, linked, ran, never propagated anything, and
    // handed back garbage for every success too.
    Value* ASTCodegen::gen_propagate(const ASTNode& n) {
        if (n.children.empty() || !n.children[0])
            throw std::runtime_error("`?` has no operand");
        Value* opv = gen_expr(*n.children[0]);
        if (!opv->getType()->isStructTy())
            throw std::runtime_error("`?` operand must be a call or a variable holding a Result/Option "
                                     "(got a value that is not an enum)");
        std::string oname = enum_name_of_type(opv->getType());
        auto oit = enum_types.find(oname);
        if (oit == enum_types.end())
            throw std::runtime_error("`?` operand is not a Result or Option (an enum with Ok/Err or Some/None)");
        const EnumInfo& oe = oit->second;

        Function* fn = B.GetInsertBlock()->getParent();
        std::string rname = enum_name_of_type(fn->getReturnType());
        auto rit = enum_types.find(rname);
        if (rit == enum_types.end())
            throw std::runtime_error("`?` used in `" + fn->getName().str() +
                                     "`, which does not return a Result or Option");
        const EnumInfo& re = rit->second;

        int ok_kind = try_kind(oe), rk = try_kind(re);
        if (ok_kind == 0)
            throw std::runtime_error("`?` operand type '" + oname + "' is not a Result or Option");
        if (rk == 0)
            throw std::runtime_error("`?` used in `" + fn->getName().str() + "`, whose return type '" +
                                     rname + "' is not a Result or Option");
        if (ok_kind != rk)
            throw std::runtime_error("`?` cannot convert between Result and Option: operand is '" + oname +
                                     "' but `" + fn->getName().str() + "` returns '" + rname + "'");

        const char* fail_name    = rk == 1 ? "Err" : "None";
        const char* success_name = rk == 1 ? "Ok"  : "Some";
        const EnumVariantInfo* o_fail = find_variant(oe, fail_name);
        const EnumVariantInfo* r_fail = find_variant(re, fail_name);
        const EnumVariantInfo* o_succ = find_variant(oe, success_name);
        if (rk == 1 && o_fail->field_types[0] != r_fail->field_types[0])
            throw std::runtime_error("`?` cannot convert the error type: operand's error type is '" +
                                     o_fail->field_types[0] + "' but `" + fn->getName().str() +
                                     "` returns error type '" + r_fail->field_types[0] + "'");

        // The operand's value in memory, so its tag and payload can be read.
        Value* slot = entry_alloca(oe.type, "q_operand");
        B.CreateStore(opv, slot);
        Value* tag = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(oe.type, slot, 0), "q_tag");
        Value* is_fail = B.CreateICmpEQ(tag, B.getInt32(o_fail->tag), "q_is_fail");
        BasicBlock* fail_bb = BasicBlock::Create(ctx, "q_fail", fn);
        BasicBlock* ok_bb   = BasicBlock::Create(ctx, "q_ok",   fn);
        B.CreateCondBr(is_fail, fail_bb, ok_bb);

        // Failure: build the failure value in the FUNCTION's return type and return it.
        B.SetInsertPoint(fail_bb);
        Value* rslot = entry_alloca(re.type, "q_ret");
        B.CreateStore(Constant::getNullValue(re.type), rslot);
        B.CreateStore(B.getInt32(r_fail->tag), B.CreateStructGEP(re.type, rslot, 0));
        if (rk == 1) {
            Value* op_payload  = B.CreateStructGEP(oe.type, slot, 1);
            Value* ret_payload = B.CreateStructGEP(re.type, rslot, 1);
            Value* err_val = load_field(op_payload, oe.type->getElementType(1),
                                        o_fail->field_off[0], o_fail->field_types[0]);
            // Clone/retain the error payload: it may live inside an
            // owned local that the releases below destroy.
            if (type_needs_deep_clone(o_fail->field_types[0]))
                err_val = deep_clone_value(err_val, o_fail->field_types[0]);
            store_field(ret_payload, re.type->getElementType(1),
                        r_fail->field_off[0], r_fail->field_types[0], err_val);
        }
        emit_finally_exits(fn, 0, 0);
        emit_copy_outs();   // a `mut_ref` forge param mutated before `?` must reach the caller
        emit_owned_releases();
        B.CreateRet(B.CreateLoad(re.type, rslot, "q_ret_val"));

        // Success: the payload is the value of the whole `?` expression.
        B.SetInsertPoint(ok_bb);
        Value* payload = B.CreateStructGEP(oe.type, slot, 1);
        return load_field(payload, oe.type->getElementType(1), o_succ->field_off[0], o_succ->field_types[0]);
    }

    // Make a C-string pointer for a literal
    Value* ASTCodegen::make_cstr(const std::string& s) {
        Constant* c = ConstantDataArray::getString(ctx, s, true);
        auto* gv = new GlobalVariable(M, c->getType(), true,
                    GlobalValue::PrivateLinkage, c, ".cstr");
        gv->setUnnamedAddr(GlobalValue::UnnamedAddr::Global);
        return B.CreateConstGEP2_32(c->getType(), gv, 0, 0);
    }

    // ── Statement codegen ─────────────────────────────────────
    void ASTCodegen::gen_stmt(const ASTNode& n, Function* fn) {
        push_temp_scope();
        gen_stmt_inner(n, fn);
        pop_temp_scope();
    }

    void ASTCodegen::gen_stmt_inner(const ASTNode& n, Function* fn) {
        if (!B.GetInsertBlock()) return;
        if (xp_has_terminator(B.GetInsertBlock())) {
            // After a return, skip (dead code)
            if (n.kind == NodeKind::ReturnStmt) return;
        }

        switch (n.kind) {
            // ── Variable declarations ──────────────────────────
            case NodeKind::AtomDecl:
            case NodeKind::ShadowDecl:
            case NodeKind::ConstDecl: {
                // xp_type("") defaults to i64 (see its own comment —
                // empty-string is checked before the forge_types
                // fallback, so it can never resolve to a struct type
                // on its own). For `atom r = spawn Result {...}` with
                // no explicit annotation (n.extra empty — the common
                // case; only `atom r: Result = ...` populates it),
                // that meant `r` was always allocated as a plain i64
                // regardless of what it was actually initialized
                // with — a real bug caught by running the golden
                // suite against real generated output: `store ptr
                // %Result_spawn, ptr %r` into an i64-typed alloca,
                // then reading that raw pointer bit-pattern back as
                // if it were a field value, explained the
                // garbage-looking large integers `f"val={r.val}"`
                // printed. Mirrors the identical fallback the AST/XIL
                // transpiler backends already use for this same
                // no-annotation case: when there's no explicit type
                // string, fall back to a SpawnExpr initializer's own
                // type before defaulting.
                std::string type_str = n.extra;
                if (type_str.empty() && !n.children.empty() && n.children[0]) {
                    // Direct enum construction: `atom c = Color.Green` (bare
                    // MemberExpr) or `atom o = Option__int.Some(1)` (a call
                    // whose callee is that MemberExpr).
                    {
                        const ASTNode* me = nullptr;
                        if (n.children[0]->kind == NodeKind::MemberExpr) me = n.children[0].get();
                        else if (n.children[0]->kind == NodeKind::CallExpr && !n.children[0]->children.empty() &&
                                 n.children[0]->children[0] &&
                                 n.children[0]->children[0]->kind == NodeKind::MemberExpr)
                            me = n.children[0]->children[0].get();
                        if (me && !me->children.empty() && me->children[0] &&
                            me->children[0]->kind == NodeKind::Identifier &&
                            enum_types.count(me->children[0]->value) && !lookup(me->children[0]->value))
                            type_str = me->children[0]->value;
                    }
                    if (!type_str.empty()) {
                        // resolved above; skip the forge/call inference below
                    } else if (n.children[0]->kind == NodeKind::SpawnExpr) {
                        type_str = n.children[0]->value;
                    } else if (n.children[0]->kind == NodeKind::CallExpr &&
                               !n.children[0]->children.empty() &&
                               n.children[0]->children[0] &&
                               n.children[0]->children[0]->kind == NodeKind::Identifier) {
                        // `shadow t1 = make_todo(...)` — no explicit
                        // annotation, and the initializer isn't a
                        // direct SpawnExpr but a call to a function
                        // that itself returns a struct. Without this,
                        // `t1` still fell back to a plain i64 alloca
                        // even after the SpawnExpr case above was
                        // fixed — a real bug caught by running the
                        // golden suite: the return-type verifier error
                        // was gone (function correctly returns
                        // %forge.TodoItem by value now), but the
                        // caller still declared `t1` as i64 and
                        // `store %forge.TodoItem %1, ptr %t1` into
                        // that i64 slot corrupted the stack, causing a
                        // segfault a few instructions later rather
                        // than a clean verifier error. Resolve the
                        // callee's real LLVM return type directly from
                        // the Module (functions are pre-declared
                        // before any body is generated, so this lookup
                        // always finds a real function here), then
                        // recover its forge name the same way the
                        // MemberExpr fix above does (StructType::
                        // getName()'s "forge." prefix), since
                        // forge_types/xp_type key by that name string,
                        // not by an LLVM Type* directly.
                        if (auto* callee = M.getFunction(n.children[0]->children[0]->value)) {
                            if (auto* st = dyn_cast<StructType>(callee->getReturnType())) {
                                llvm::StringRef sn = st->getName();
                                if (sn.starts_with("forge.")) type_str = sn.substr(6).str();
                                else if (sn.starts_with("enum.")) type_str = sn.substr(5).str();
                            }
                        }
                    } else if (Function* mf = method_callee_of(*n.children[0])) {
                        // `atom c = obj.method(...)`: the variable has the forge/
                        // enum type that METHOD returns, exactly as for a plain
                        // function call above. Without this `c` fell back to a
                        // bare i64 slot and a later `c.get()` could not be
                        // resolved as a method at all.
                        if (auto* st = dyn_cast<StructType>(mf->getReturnType())) {
                            llvm::StringRef sn = st->getName();
                            if (sn.starts_with("forge.")) type_str = sn.substr(6).str();
                            else if (sn.starts_with("enum.")) type_str = sn.substr(5).str();
                        }
                    }
                }
                // `atom x = f()?` — the slot type is the Ok/Some payload type.
                if (type_str.empty() && !n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::PropagateExpr) {
                    type_str = propagate_ok_type(*n.children[0]);
                }
                if (type_str.empty() && !n.children.empty() && n.children[0]) {
                    std::string ss = static_src_of(*n.children[0]);
                    if (needs_src(ss)) type_str = ss;
                }
                Type* ty = xp_type(type_str);
                // No annotation and no struct/enum recovered above: if the
                // initializer is a call, the callee's ACTUAL LLVM return
                // type is the variable's type. Without this, an
                // unannotated `atom s = f(...)` where f returns str /
                // float / bool fell back to the default i64 slot, the
                // returned value was stored into it, and `beam` then
                // printed a string POINTER as an integer (e.g.
                // s=94012137702048 instead of s=hello). The bug is not
                // generics-specific: a plain non-generic
                // `pulse f(x: str) -> str` hit it too. Struct/enum
                // returns are already handled through type_str above, so
                // only override when that produced nothing.
                if (type_str.empty() && !n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::CallExpr &&
                    !n.children[0]->children.empty() && n.children[0]->children[0] &&
                    n.children[0]->children[0]->kind == NodeKind::Identifier) {
                    if (Function* callee = lookup_fn(n.children[0]->children[0]->value)) {
                        Type* rt = callee->getReturnType();
                        if (rt && !rt->isVoidTy()) ty = rt;
                    }
                }
                // Same for a scalar/str/float returned by a METHOD call:
                // `atom s = obj.name()` must be a str slot, not the i64 default.
                if (type_str.empty() && !n.children.empty() && n.children[0]) {
                    if (Function* mf = method_callee_of(*n.children[0])) {
                        Type* rt = mf->getReturnType();
                        if (rt && !rt->isVoidTy()) ty = rt;
                    }
                }
                // An unannotated atom initialised by an expression that is
                // boolean by construction (`true`, `a > b`, `x && y`, `!x`)
                // is a bool. It fell back to the i64 default, so `beam`
                // printed 1/0 where the other backends print true/false.
                if (type_str.empty() && !n.children.empty() && n.children[0]) {
                    const ASTNode& ini = *n.children[0];
                    bool boolean = ini.kind == NodeKind::BoolLit;
                    if (ini.kind == NodeKind::BinaryOp) {
                        const std::string& bo = ini.value;
                        boolean = bo=="&&"||bo=="||"||bo=="and"||bo=="or"||bo=="=="||bo=="!="||
                                  bo=="<"||bo=="<="||bo==">"||bo==">=";
                    }
                    if (ini.kind == NodeKind::UnaryOp && (ini.value == "!" || ini.value == "not")) boolean = true;
                    if (boolean) ty = B.getInt1Ty();
                    // Likewise a string or float literal: `atom needle = "a"` was
                    // given the i64 default, so passing it to a pulse taking a
                    // str failed IR verification ("Call parameter type does not
                    // match function signature"), and a float literal was
                    // truncated through an integer slot.
                    if (ini.kind == NodeKind::StringLit || ini.kind == NodeKind::FStringLit)
                        ty = xp_type("str");
                    else if (ini.kind == NodeKind::FloatLit)
                        ty = B.getDoubleTy();
                }
                // Last resort before the i64 default: the initializer's own type.
                if (n.extra.empty() && type_str.empty() && ty->isIntegerTy(64) &&
                    !n.children.empty() && n.children[0]) {
                    if (Type* st = static_type_of(*n.children[0])) {
                        if (st != ty && !st->isVoidTy()) ty = st;
                    }
                }
                Value* alloca = entry_alloca(ty, n.value);
                std::string src;
                {
                    // Remember the SOURCE type where it carries information
                    // the LLVM type erases (Vec<T>'s element type).
                    src = n.extra;
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::SpawnExpr)
                        src = n.children[0]->value;
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::PropagateExpr)
                        src = propagate_ok_type(*n.children[0]);
                    // `atom parts = split(s, ",")`: the source type is the callee's
                    // declared return type. Without it a later `parts.get(i)` /
                    // `parts.len()` could not be recognised as a Vec method and
                    // failed ("method call ... not supported"), so every library
                    // function returning a Vec forced callers to annotate.
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::CallExpr &&
                        !n.children[0]->children.empty() && n.children[0]->children[0] &&
                        n.children[0]->children[0]->kind == NodeKind::Identifier) {
                        if (Function* cf = lookup_fn(n.children[0]->children[0]->value)) {
                            auto it = fn_ret_src_.find(cf->getName().str());
                            if (it != fn_ret_src_.end()) src = it->second;
                        }
                    }
                    // `atom m2 = m`: a plain variable copy keeps the
                    // source variable's container type.
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::Identifier)
                        src = lookup_src(n.children[0]->value);
                    // `atom ks = m.keys()`: a collection method call whose
                    // result is itself a container (a Vec snapshot of a
                    // Map/Set). Without this the binding had no source
                    // type and a later `ks.get(i)` was not recognised as
                    // a Vec method — the same failure the fn_ret_src_
                    // case above fixed for plain calls.
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::CallExpr &&
                        !n.children[0]->children.empty() && n.children[0]->children[0] &&
                        n.children[0]->children[0]->kind == NodeKind::MemberExpr &&
                        !n.children[0]->children[0]->children.empty() &&
                        n.children[0]->children[0]->children[0]) {
                        const ASTNode& mc = *n.children[0]->children[0];
                        src = coll_method_result_src(
                            static_src_of(*mc.children[0]), mc.value);
                    }
                    // `atom ps = bag.items`: a forge-field read keeps
                    // the field's declared container type, like the
                    // plain-variable copy above.
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::MemberExpr)
                        src = static_src_of(*n.children[0]);
                    if (src.empty() && !n.children.empty() && n.children[0])
                        src = static_src_of(*n.children[0]);
                }
                // Initializer BEFORE defining the new binding, so a
                // lambda capturing an outer same-name variable (or
                // `shadow n = n + 1`) reads the outer binding.
                Value* init = nullptr;
                if (!n.children.empty() && n.children[0])
                    init = gen_expr(*n.children[0]);
                def_var(n.value, alloca, ty);
                if (needs_src(src)) def_var_src(n.value, src);
                {
                    std::string bt = xphage::fntype::strip_qualifiers(
                        src.empty() ? type_str : src);
                    if (bt.empty() && ty == xpstr_ptr_ty()) bt = "str";
                    bool aliasing = n.extra.compare(0,4,"ref ")==0 ||
                                    n.extra.compare(0,8,"mut_ref ")==0;
                    if (!aliasing) ensure_owned(alloca, ty, bt);
                    if (init) {
                        init = coerce_value(init, ty);
                        bool fresh = !n.children.empty() && n.children[0] &&
                                     is_fresh_value_expr(*n.children[0]);
                        if (!aliasing && fresh)
                            mark_temp_transferred_node(n.children[0].get());
                        if (!aliasing && !fresh) init = deep_clone_value(init, bt);
                        if (!aliasing) release_owned_slot(alloca);
                        B.CreateStore(coerce_value(init, ty), alloca);
                    } else {
                        release_owned_slot(alloca);
                        B.CreateStore(Constant::getNullValue(ty), alloca);
                    }
                }
                break;
            }

            case NodeKind::TupleDestructure: {
                if (n.children.size() < 2) break;
                const ASTNode& ini = *n.children.back();
                std::string tsrc = static_src_of(ini);
                auto elems = tuple_elem_types(tsrc);
                Value* v = gen_expr(ini);
                Type* tty = static_type_of(ini);
                if (!tty) tty = v->getType();
                v = coerce_value(v, tty);
                for (size_t i = 0; i + 1 < n.children.size(); i++) {
                    std::string bname = n.children[i]->value;
                    std::string et = i < elems.size() ? elems[i] : "";
                    Type* ety = et.empty() ? B.getInt64Ty() : xp_type(et);
                    Value* ev = (tty->isStructTy() && i < tty->getStructNumElements())
                        ? B.CreateExtractValue(v, {(unsigned)i})
                        : (Value*)B.getInt64(0);
                    ev = deep_clone_value(coerce_value(ev, ety), et);
                    Value* slot = entry_alloca(ety, bname);
                    ensure_owned(slot, ety, et);
                    release_owned_slot(slot);
                    B.CreateStore(coerce_value(ev, ety), slot);
                    def_var(bname, slot, ety);
                    if (needs_src(et)) def_var_src(bname, et);
                }
                break;
            }

            case NodeKind::FluxDecl: {
                Type* ty = xp_type(n.extra);
                Value* alloca = entry_alloca(ty, n.value + "_flux");
                Value* init = nullptr;
                if (!n.children.empty() && n.children[0])
                    init = gen_expr(*n.children[0]);
                def_var(n.value, alloca, ty);
                if (needs_src(n.extra)) def_var_src(n.value, n.extra);
                if (init) B.CreateStore(coerce_value(
                    deep_clone_value(coerce_value(init, ty), n.extra), ty), alloca);
                else B.CreateStore(Constant::getNullValue(ty), alloca);
                break;
            }

            // ── beam ──────────────────────────────────────────
            case NodeKind::BeamStmt: {
                if (n.children.empty()) {
                    B.CreateCall(xprt("xprt_beam_newline",B.getVoidTy(),{}));
                    break;
                }
                if (is_fn_src(static_src_of(*n.children[0])))
                    throw std::runtime_error("beam of a closure is not supported "
                                             "(sema XP2067) in the LLVM backend");
                Value* v = gen_expr(*n.children[0]);
                if (v->getType()->isStructTy())
                    throw std::runtime_error("beam of a closure/composite value is not supported "
                                             "(sema XP2067) in the LLVM backend");
                if (attr_ty(*n.children[0]) == "char" && v->getType()->isIntegerTy(32)) {
                    B.CreateCall(xprt("xprt_beam_char", B.getVoidTy(), {B.getInt32Ty()}), {v});
                    break;
                }
                bool is_uns = false;
                v = widen_for_show(v, attr_ty(*n.children[0]), is_uns);
                Type*  t = v->getType();
                if (t == B.getInt64Ty() && is_uns)
                    B.CreateCall(xprt("xprt_beam_uint", B.getVoidTy(), {B.getInt64Ty()}), {v});
                else if (t == B.getInt64Ty())    B.CreateCall(xprt_beam_int(),   {v});
                else if (t == B.getDoubleTy()) B.CreateCall(xprt_beam_float(),{v});
                else if (t == B.getInt1Ty())   B.CreateCall(xprt_beam_bool(), {B.CreateZExt(v,B.getInt32Ty())});
                else B.CreateCall(xprt_beam_str(), {v}); // XpStr*
                break;
            }

            // ── bypass ────────────────────────────────────────
            case NodeKind::BypassStmt: {
                if (n.children.empty()) break;
                Value* v = gen_expr(*n.children[0]);
                FunctionCallee bp = xprt("xprt_bypass", B.getVoidTy(), {opaque_ptr()});
                // If v is XpStr*, get cstr first
                if (v->getType() == xpstr_ptr_ty()) {
                    FunctionCallee cstr_fn = xprt("xprt_str_cstr", opaque_ptr(),{xpstr_ptr_ty()});
                    v = B.CreateCall(cstr_fn, {v});
                }
                B.CreateCall(bp, {v});
                break;
            }

            // ── chronos ───────────────────────────────────────
            case NodeKind::ChronosStmt: {
                FunctionCallee cf = xprt("xprt_chronos", B.getVoidTy(), {B.getInt64Ty()});
                Value* ms = n.children.empty() ? B.getInt64(0) : gen_expr(*n.children[0]);
                if (!ms->getType()->isIntegerTy(64))
                    ms = B.CreateFPToSI(ms, B.getInt64Ty());
                B.CreateCall(cf, {ms});
                break;
            }

            // ── scan ─────────────────────────────────────────
            case NodeKind::ScanStmt: {
                Value* ptr = lookup(n.value);
                if (!ptr) break;
                Type*  ty  = lookup_type(n.value);
                Value* v;
                if (ty == B.getInt64Ty())
                    v = B.CreateCall(xprt("xprt_scan_int",B.getInt64Ty(),{}));
                else if (ty == B.getDoubleTy())
                    v = B.CreateCall(xprt("xprt_scan_float",B.getDoubleTy(),{}));
                else {
                    v = B.CreateCall(xprt("xprt_scan_str",xpstr_ptr_ty(),{}));
                    v = deep_clone_value(v, "str");  // fresh refcount-0 str
                }
                release_owned_slot(ptr);
                B.CreateStore(v, ptr);
                break;
            }

            // ── return ────────────────────────────────────────
            case NodeKind::ReturnStmt: {
                if (n.children.empty()) {
                    // Bare `return`: allowed everywhere, one meaning
                    // on every backend — main exits 0, a void pulse
                    // just returns, a value pulse returns the type's
                    // default. CreateRetVoid() unconditionally was
                    // wrong here: main returns i32 and a pulse with
                    // no declared return type returns i64 in this
                    // backend (xp_type("")), so `ret void` in either
                    // was a verifier error and the exit status was
                    // whatever garbage the caller read.
                    emit_finally_exits(fn, 0, 0);
                    emit_copy_outs();
                    emit_owned_releases();
                    Type* rt = fn->getReturnType();
                    if (rt->isVoidTy()) B.CreateRetVoid();
                    else B.CreateRet(Constant::getNullValue(rt));
                } else {
                    Value* v = gen_expr(*n.children[0]);
                    Type*  rt = fn->getReturnType();
                    // Same ptr-vs-struct-value mismatch as AtomDecl's
                    // own fix above, for the identical reason: a
                    // SpawnExpr's gen_expr returns a ptr (the address
                    // of a freshly-populated struct alloca), so
                    // `return spawn TodoItem {...}` from a function
                    // declared `-> TodoItem` produced a genuine LLVM
                    // verifier error ("Function return type does not
                    // match operand type of return inst! ret ptr
                    // %TodoItem_spawn") on every real struct-returning
                    // function — caught by running the golden suite
                    // against real generated output.
                    if (rt->isStructTy() && v->getType()->isPointerTy()) {
                        v = B.CreateLoad(rt, v);
                    } else if (v->getType() != rt) {
                        // Width conversions between numeric types.
                        // The case that matters most: `pulse main()
                        // -> int { return 7 }` — main's LLVM type is
                        // i32 (the C entry point) while an XPhage
                        // int expression is i64, so this emitted
                        // `ret i64 7` in an i32 function: a verifier
                        // error printed on every run, with the exit
                        // code correct only by ABI accident. The
                        // same applies to `-> i32`/`-> char` pulses
                        // returning an int expression, `-> float`
                        // returning an f32, and so on.
                        Type* vt = v->getType();
                        if (rt->isFloatingPointTy() && vt->isIntegerTy())
                            v = B.CreateSIToFP(v, rt);
                        else if (rt->isIntegerTy() && vt->isFloatingPointTy())
                            v = B.CreateFPToSI(v, rt);
                        else if (rt->isIntegerTy(1) && vt->isIntegerTy())
                            v = B.CreateICmpNE(v, ConstantInt::get(vt, 0));
                        else if (rt->isIntegerTy() && vt->isIntegerTy(1))
                            v = B.CreateZExt(v, rt);
                        else if (rt->isIntegerTy() && vt->isIntegerTy()) {
                            unsigned rw = rt->getIntegerBitWidth();
                            unsigned vw = vt->getIntegerBitWidth();
                            v = (vw > rw) ? B.CreateTrunc(v, rt)
                                          : B.CreateSExt(v, rt);
                        } else if (rt->isFloatingPointTy() &&
                                   vt->isFloatingPointTy()) {
                            v = (vt->getPrimitiveSizeInBits() >
                                 rt->getPrimitiveSizeInBits())
                                    ? B.CreateFPTrunc(v, rt)
                                    : B.CreateFPExt(v, rt);
                        }
                    }
                    {
                        auto rit = fn_ret_src_.find(fn->getName().str());
                        bool fresh = is_fresh_value_expr(*n.children[0]);
                        if (fresh)
                            mark_temp_transferred_node(n.children[0].get());
                        // Returning an owned local directly transfers
                        // it: null the slot so frame-exit releases
                        // destroy everything except the result.
                        bool transferred = false;
                        if (n.children[0]->kind == NodeKind::Identifier) {
                            Value* slot = lookup(n.children[0]->value);
                            if (slot && is_owned_slot(slot) &&
                                !self_forge_.count(n.children[0]->value)) {
                                for (auto& o : cur_owned_)
                                    if (o.slot == slot)
                                        B.CreateStore(Constant::getNullValue(o.ty), o.slot);
                                transferred = true;
                            }
                        }
                        if (!fresh && !transferred &&
                            rit != fn_ret_src_.end() && !rit->second.empty())
                            v = deep_clone_value(coerce_value(v, rt), rit->second);
                        v = coerce_value(v, rt);
                    }
                    // Finally copies run after the return value is
                    // computed and before copy-outs/releases, so a
                    // finally block mutating the returned variable
                    // cannot change the value, but its mutations
                    // of mut_ref parameters still reach the caller.
                    emit_finally_exits(fn, 0, 0);
                    emit_copy_outs();
                    emit_owned_releases();
                    B.CreateRet(v);
                }
                break;
            }

            case NodeKind::BreakStmt:
                if (!loop_stack.empty()) {
                    emit_finally_exits(fn, loop_stack.size(),
                                       loop_stack.back().capsule_depth);
                    B.CreateBr(loop_stack.back().end);
                }
                break;

            case NodeKind::ContinueStmt:
                if (!loop_stack.empty()) {
                    emit_finally_exits(fn, loop_stack.size(),
                                       loop_stack.back().capsule_depth);
                    B.CreateBr(loop_stack.back().cond);
                }
                break;

            // ── if / elif / else ──────────────────────────────
            case NodeKind::IfStmt: {
                if (n.children.size() < 2) break;
                gen_if(n, fn);
                break;
            }

            // ── while ─────────────────────────────────────────
            case NodeKind::WhileStmt: {
                if (n.children.size() < 2) break;
                gen_while(n, fn);
                break;
            }

            // ── for i in start..end ───────────────────────────
            case NodeKind::ForStmt: {
                if (n.children.size() < 2) break;
                gen_for(n, fn);
                break;
            }

            // ── probe / diverge ───────────────────────────────
            case NodeKind::ProbeStmt: {
                if (n.children.empty()) break;
                gen_probe(n, fn);
                break;
            }

            // ── emit ──────────────────────────────────────────
            case NodeKind::EmitStmt: {
                FunctionCallee emit_fn = xprt("xprt_emit", B.getVoidTy(),
                    {opaque_ptr(), opaque_ptr()});
                Value* ev  = make_cstr(n.value);
                Value* dat = make_cstr("");
                B.CreateCall(emit_fn, {ev, dat});
                break;
            }

            // ── absorb ────────────────────────────────────────
            case NodeKind::AbsorbStmt: {
                // Create a handler function for this absorb block
                std::string hname = "xp_absorb_" + sanitize_id(n.value) + "_" +
                                    std::to_string(reinterpret_cast<uintptr_t>(&n));
                FunctionType* hft = FunctionType::get(
                    B.getVoidTy(), {opaque_ptr(), opaque_ptr()}, false);
                Function* hfn = Function::Create(hft,
                    Function::InternalLinkage, hname, M);
                BasicBlock* hentry = BasicBlock::Create(ctx, "entry", hfn);
                // IRBuilder<> is non-copyable in real LLVM (its copy
                // constructor is explicitly deleted — caught the
                // moment this file was first compiled against real
                // LLVM headers, since the stub build this codebase
                // has always used until now never exercised this
                // path at all). saveIP()/restoreIP() are exactly what
                // this pattern is for: capture the outer builder's
                // insertion point, switch into the new handler
                // function, then restore it — no need to (and no way
                // to) copy the builder itself.
                IRBuilderBase::InsertPoint saved = B.saveIP();
                B.SetInsertPoint(hentry);
                auto saved_scopes = scopes;
                auto saved_self = self_forge_;
                auto saved_loops = loop_stack;
                int saved_capsule_depth = capsule_depth_;
                auto saved_capsule_owned = capsule_owned_;
                auto saved_finally = finally_stack_;
                capsule_depth_ = 0;
                capsule_owned_.clear();
                finally_stack_.clear();
                scopes = {saved_scopes.empty() ? Scope() : saved_scopes[0]};
                self_forge_.clear();
                loop_stack.clear();
                push_scope();
                // The handler is a separate function: the enclosing
                // pulse's by-reference copy-outs must not be emitted
                // for a `return` inside the handler body.
                std::vector<CopyOut> outer_copyouts = std::move(cur_copyouts_);
                cur_copyouts_.clear();
                auto outer_owned = cur_owned_;
                bool outer_owned_active = owned_active_;
                auto outer_temps = temp_scopes_;
                temp_scopes_.clear();
                cur_owned_.clear(); owned_active_ = true;
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], hfn);
                if (!xp_has_terminator(B.GetInsertBlock())) {
                    emit_owned_releases();
                    B.CreateRetVoid();
                }
                cur_owned_ = outer_owned;
                owned_active_ = outer_owned_active;
                temp_scopes_ = outer_temps;
                cur_copyouts_ = std::move(outer_copyouts);
                pop_scope();
                scopes = saved_scopes;
                self_forge_ = saved_self;
                loop_stack = saved_loops;
                capsule_depth_ = saved_capsule_depth;
                capsule_owned_ = saved_capsule_owned;
                finally_stack_ = saved_finally;
                B.restoreIP(saved); // restore builder

                // Register handler at startup
                FunctionCallee absorb_fn = xprt("xprt_absorb", B.getVoidTy(),
                    {opaque_ptr(), opaque_ptr()});
                Value* ev = make_cstr(n.value);
                B.CreateCall(absorb_fn, {ev, hfn});
                break;
            }

            // ── vortex (try/catch/finally) ────────────────────
            case NodeKind::VortexStmt: {
                const ASTNode* finally_block = nullptr;
                for (size_t i = 1; i < n.children.size(); i++) {
                    if (!n.children[i]) continue;
                    if (n.children[i]->kind == NodeKind::FinallyStmt) {
                        if (!n.children[i]->children.empty())
                            finally_block = n.children[i]->children[0].get();
                    } else {
                        throw std::runtime_error("vortex with a catch block is not supported "
                            "by the LLVM backend yet; use --backend=transpiler");
                    }
                }
                if (finally_block) {
                    FinallyCtx ctx;
                    ctx.block = finally_block;
                    ctx.loop_depth = loop_stack.size();
                    ctx.capsule_depth = capsule_depth_;
                    ctx.scopes = scopes;
                    finally_stack_.push_back(std::move(ctx));
                }
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], fn);
                if (finally_block) {
                    finally_stack_.pop_back();
                    // Fallthrough copy, unless the try block already
                    // terminated this path (return/break/continue
                    // inlined their own copy on the way out).
                    if (!xp_has_terminator(B.GetInsertBlock()))
                        gen_block(*finally_block, fn);
                }
                break;
            }

            // ── quantum (thread) ─────────────────────────────
            case NodeKind::QuantumStmt: {
                // Simplified: emit block inline (thread spawn needs xprt_thread_spawn)
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], fn);
                break;
            }

            // ── Expression statement ──────────────────────────
            case NodeKind::ExprStmt: {
                if (!n.children.empty() && n.children[0])
                    gen_expr(*n.children[0]);
                break;
            }

            case NodeKind::Block:
                gen_block(n, fn);
                break;

            case NodeKind::UnsafeBlock:
                // Transparent trust-boundary marker (Lysogen
                // Phase 4 zone analysis judges where it may
                // appear); codegen is the inner block, matching
                // transpiler/XIL/Lysogen.
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], fn);
                break;

            case NodeKind::CapsuleBlock: {
                B.CreateCall(xprt("xprt_capsule_enter", B.getVoidTy(), {}));
                capsule_depth_++;
                std::unordered_set<Value*> pre;
                for (auto& o : cur_owned_) pre.insert(o.slot);
                capsule_owned_.push_back(std::move(pre));
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], fn);
                capsule_depth_--;
                if (!xp_has_terminator(B.GetInsertBlock()))
                    emit_capsule_exit_one();
                else if (!capsule_owned_.empty())
                    capsule_owned_.pop_back();
                break;
            }

            default:
                throw std::runtime_error("statement kind " +
                    std::to_string((int)n.kind) +
                    " is not supported by the LLVM backend yet; use --backend=transpiler or --backend=xil");
        }
    }

    // ── Block codegen ─────────────────────────────────────────
    void ASTCodegen::gen_block(const ASTNode& blk, Function* fn) {
        push_scope();
        for (auto& child : blk.children) {
            if (!child) continue;
            if (xp_has_terminator(B.GetInsertBlock())) break;
            gen_stmt(*child, fn);
        }
        pop_scope();
    }

    // ── if / elif / else ─────────────────────────────────────
    void ASTCodegen::gen_if(const ASTNode& n, Function* fn) {
        BasicBlock* merge = BasicBlock::Create(ctx, "if_end", fn);

        // Pre-create "next" blocks for elif/else chains
        std::vector<BasicBlock*> elif_blocks;
        BasicBlock*              else_block = nullptr;
        for (size_t i = 2; i < n.children.size(); i++) {
            if (!n.children[i]) continue;
            if (n.children[i]->kind == NodeKind::ElifStmt) {
                elif_blocks.push_back(BasicBlock::Create(ctx,"elif",fn));
            } else if (n.children[i]->kind == NodeKind::ElseStmt) {
                else_block = BasicBlock::Create(ctx,"else",fn);
            }
        }

        // Determine final "else" landing
        // When the `if` condition is false control goes to the FIRST elif, if
        // there is one, and only otherwise to the else. This was the other way
        // round: an `if / elif / else` jumped straight to the else and never
        // evaluated any elif, so every chain that had both returned the else
        // branch's value for any input matching an elif (e.g. n == 1 gave 12 in
        // `if n == 0 {10} elif n == 1 {11} else {12}`). A chain with only elifs,
        // or only an else, was unaffected, which is how it went unnoticed.
        BasicBlock* first_next = merge;
        if (!elif_blocks.empty())    first_next = elif_blocks[0];
        else if (else_block)         first_next = else_block;

        // Emit if (condition temporaries die with the condition:
        // they do not dominate the merge block)
        push_temp_scope();
        Value* cond = gen_expr(*n.children[0]);
        if (!cond->getType()->isIntegerTy(1))
            cond = B.CreateICmpNE(cond, B.getInt64(0));
        pop_temp_scope();
        BasicBlock* then = BasicBlock::Create(ctx,"then",fn);
        B.CreateCondBr(cond, then, first_next);
        B.SetInsertPoint(then);
        gen_block(*n.children[1], fn);
        if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(merge);

        // Emit elif chains
        size_t ei = 0;
        BasicBlock* else_or_merge = else_block ? else_block : merge;
        for (size_t i = 2; i < n.children.size(); i++) {
            if (!n.children[i]) continue;
            if (n.children[i]->kind == NodeKind::ElifStmt) {
                BasicBlock* cur_elif = elif_blocks[ei];
                BasicBlock* nxt = (ei+1 < elif_blocks.size())
                                   ? elif_blocks[ei+1] : else_or_merge;
                B.SetInsertPoint(cur_elif);
                push_temp_scope();
                Value* ec = gen_expr(*n.children[i]->children[0]);
                if (!ec->getType()->isIntegerTy(1))
                    ec = B.CreateICmpNE(ec, B.getInt64(0));
                pop_temp_scope();
                BasicBlock* ethen = BasicBlock::Create(ctx,"elif_then",fn);
                B.CreateCondBr(ec, ethen, nxt);
                B.SetInsertPoint(ethen);
                gen_block(*n.children[i]->children[1], fn);
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(merge);
                ei++;
            } else if (n.children[i]->kind == NodeKind::ElseStmt && else_block) {
                B.SetInsertPoint(else_block);
                gen_block(*n.children[i]->children[0], fn);
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(merge);
            }
        }
        B.SetInsertPoint(merge);
    }

    // ── while ────────────────────────────────────────────────
    void ASTCodegen::gen_while(const ASTNode& n, Function* fn) {
        BasicBlock* cond_bb = BasicBlock::Create(ctx,"while_cond",fn);
        BasicBlock* body_bb = BasicBlock::Create(ctx,"while_body",fn);
        BasicBlock* end_bb  = BasicBlock::Create(ctx,"while_end",fn);

        loop_stack.push_back({cond_bb, end_bb, capsule_depth_});
        B.CreateBr(cond_bb);
        B.SetInsertPoint(cond_bb);
        push_temp_scope();
        Value* c = gen_expr(*n.children[0]);
        if (!c->getType()->isIntegerTy(1))
            c = B.CreateICmpNE(c, B.getInt64(0));
        pop_temp_scope();
        B.CreateCondBr(c, body_bb, end_bb);
        B.SetInsertPoint(body_bb);
        gen_block(*n.children[1], fn);
        if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(cond_bb);
        loop_stack.pop_back();
        B.SetInsertPoint(end_bb);
    }

    // ── for i in start..end ──────────────────────────────────
    void ASTCodegen::gen_for(const ASTNode& n, Function* fn) {
        if (n.children.size() < 2 || !n.children[0] || !n.children[1])
            throw std::runtime_error("malformed for statement in the LLVM backend");
        auto& iter_node = n.children[0];
        bool is_range = iter_node->kind == NodeKind::RangeExpr;
        BasicBlock* cond_bb = BasicBlock::Create(ctx,"for_cond",fn);
        BasicBlock* body_bb = BasicBlock::Create(ctx,"for_body",fn);
        BasicBlock* step_bb = BasicBlock::Create(ctx,"for_step",fn);
        BasicBlock* end_bb  = BasicBlock::Create(ctx,"for_end",fn);
        if (is_range) {
            auto vt = n.attrs.find("var_ty");
            const std::string vty = vt != n.attrs.end() ? vt->second : std::string();
            Type* LT = vty.empty() ? B.getInt64Ty() : xp_type(vty);
            const bool uns = xs_uint(vty);
            // Bounds evaluated before the loop variable is defined.
            Value* start = gen_expr(*iter_node->children[0]);
            Value* limit = gen_expr(*iter_node->children[1]);
            Value* loop_var = entry_alloca(LT, n.value);
            Value* lim_var = entry_alloca(LT, "for_lim");
            if (start->getType()->isFloatingPointTy()) start = B.CreateFPToSI(start, LT);
            if (limit->getType()->isFloatingPointTy()) limit = B.CreateFPToSI(limit, LT);
            start = fit_numeric(start, LT, !uns);
            limit = fit_numeric(limit, LT, !uns);
            B.CreateStore(start, loop_var);
            B.CreateStore(limit, lim_var);
            push_scope();
            def_var(n.value, loop_var, LT);
            loop_stack.push_back({step_bb, end_bb, capsule_depth_});
            B.CreateBr(cond_bb);
            B.SetInsertPoint(cond_bb);
            Value* cur = B.CreateLoad(LT, loop_var, "cur");
            Value* lim = B.CreateLoad(LT, lim_var, "lim");
            Value* c = uns ? B.CreateICmpULT(cur, lim) : B.CreateICmpSLT(cur, lim);
            B.CreateCondBr(c, body_bb, end_bb);
            B.SetInsertPoint(body_bb);
            gen_block(*n.children[1], fn);
            if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(step_bb);
            B.SetInsertPoint(step_bb);
            Value* next = B.CreateAdd(B.CreateLoad(LT, loop_var), ConstantInt::get(LT, 1));
            B.CreateStore(next, loop_var);
            B.CreateBr(cond_bb);
            loop_stack.pop_back();
            pop_scope();
        } else {
            // for x in Vec<T>: snapshot the Vec once, iterate by index.
            std::string isrc = static_src_of(*iter_node);
            std::string elem = vec_elem_type(isrc);
            if (elem.empty())
                throw std::runtime_error("`for " + n.value + " in <collection>` is only supported "
                    "over a Vec or a range `a..b` in the LLVM backend (iterable type '" +
                    isrc + "')");
            Value* handle = gen_expr(*iter_node);
            handle = deep_clone_value(handle, isrc);
            Value* snap = entry_alloca(opaque_ptr(), "for_snap");
            ensure_owned(snap, opaque_ptr(), isrc);
            release_owned_slot(snap);
            B.CreateStore(handle, snap);
            Value* idx_var = entry_alloca(B.getInt64Ty(), "for_idx");
            B.CreateStore(B.getInt64(0), idx_var);
            Type* ET = xp_type(elem);
            Value* loop_var = entry_alloca(ET, n.value);
            push_scope();
            def_var(n.value, loop_var, ET);
            if (needs_src(elem)) def_var_src(n.value, elem);
            loop_stack.push_back({step_bb, end_bb, capsule_depth_});
            B.CreateBr(cond_bb);
            B.SetInsertPoint(cond_bb);
            Value* idx = B.CreateLoad(B.getInt64Ty(), idx_var, "for_i");
            Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}),
                                      {B.CreateLoad(opaque_ptr(), snap)});
            B.CreateCondBr(B.CreateICmpSLT(idx, len), body_bb, end_bb);
            B.SetInsertPoint(body_bb);
            {
                Value* i2 = B.CreateLoad(B.getInt64Ty(), idx_var);
                Value* raw = B.CreateCall(
                    xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                    {B.CreateLoad(opaque_ptr(), snap), i2});
                Value* ev = load_element(raw, elem);
                ensure_owned(loop_var, ET, elem);
                release_owned_slot(loop_var);
                B.CreateStore(coerce_value(ev, ET), loop_var);
            }
            gen_block(*n.children[1], fn);
            if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(step_bb);
            B.SetInsertPoint(step_bb);
            Value* next = B.CreateAdd(B.CreateLoad(B.getInt64Ty(), idx_var), B.getInt64(1));
            B.CreateStore(next, idx_var);
            B.CreateBr(cond_bb);
            loop_stack.pop_back();
            pop_scope();
        }
        B.SetInsertPoint(end_bb);
    }

    // ── probe / diverge ──────────────────────────────────────
    void ASTCodegen::gen_probe(const ASTNode& n, Function* fn) {
        Value* subj = gen_expr(*n.children[0]);
        BasicBlock* end_bb = BasicBlock::Create(ctx,"probe_end",fn);

        // Enum subject: dispatch on the tag and destructure payload slots.
        // Detected by the subject's LLVM type being a registered
        // `enum.<Name>` struct (a plain identifier loads as the struct
        // value; a direct construction/call yields a pointer to it, which
        // is normalised to a stack slot below so slots can be GEP'd).
        {
            Type* st_ty = nullptr;
            Value* slot_ptr = nullptr;
            if (n.children[0]->kind == NodeKind::Identifier) {
                if (Value* vp = lookup(n.children[0]->value)) {
                    Type* vt = lookup_type(n.children[0]->value);
                    if (vt && vt->isStructTy()) { st_ty = vt; slot_ptr = vp; }
                }
            } else if (subj->getType()->isStructTy()) {
                st_ty = subj->getType();
                slot_ptr = entry_alloca(st_ty, "probe_subj");
                B.CreateStore(subj, slot_ptr);
            } else if (subj->getType()->isPointerTy()) {
                // Direct construction (`probe Shape.Circle(2)`)
                // yields a pointer to the fresh enum alloca; the
                // subject's static source type names the enum.
                std::string ssrc = base_type_name(static_src_of(*n.children[0]));
                auto eit = enum_types.find(ssrc);
                if (eit != enum_types.end()) {
                    st_ty = eit->second.type;
                    slot_ptr = subj;
                }
            }
            std::string ename;
            if (auto* sty = st_ty ? dyn_cast<StructType>(st_ty) : nullptr) {
                llvm::StringRef sn = sty->getName();
                if (sn.starts_with("enum.")) ename = sn.substr(5).str();
            }
            if (!ename.empty() && enum_types.count(ename)) {
                const EnumInfo& e = enum_types.at(ename);
                Value* tag = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(e.type, slot_ptr, 0), "tag");
                Type* arr_ty = e.type->getElementType(1);
                bool closed = false;

                for (size_t i = 1; i < n.children.size() && !closed; i++) {
                    auto& arm = n.children[i];
                    if (!arm || arm->kind != NodeKind::ProbeArm) continue;
                    BasicBlock* arm_bb  = BasicBlock::Create(ctx, "earm", fn);
                    BasicBlock* next_bb = BasicBlock::Create(ctx, "enext", fn);

                    const EnumVariantInfo* var = nullptr;
                    if (arm->value == "_") {
                        B.CreateBr(arm_bb);
                        closed = true;
                    } else {
                        // pattern is "<Enum>.<Variant>"; take the part after the dot
                        size_t dot = arm->value.find('.');
                        std::string vname = dot == std::string::npos ? arm->value : arm->value.substr(dot + 1);
                        var = find_variant(e, vname);
                        if (!var) throw std::runtime_error("pattern '" + arm->value +
                                        "' names no variant of enum '" + ename + "'");
                        Value* cond = B.CreateICmpEQ(tag, B.getInt32(var->tag));
                        B.CreateCondBr(cond, arm_bb, next_bb);
                    }
                    B.SetInsertPoint(arm_bb);
                    push_scope();
                    // Bind payload slots to the arm's named bindings.
                    auto bit = arm->attrs.find("bindings");
                    if (var && bit != arm->attrs.end() && !bit->second.empty()) {
                        size_t start = 0, idx = 0;
                        const std::string& joined = bit->second;
                        while (start <= joined.size()) {
                            size_t comma = joined.find(',', start);
                            std::string bname = joined.substr(
                                start, comma == std::string::npos ? std::string::npos : comma - start);
                            if (!bname.empty() && idx < var->field_types.size()) {
                                Value* payload = B.CreateStructGEP(e.type, slot_ptr, 1);
                                Value* val = load_field(payload, arr_ty, var->field_off[idx],
                                                        var->field_types[idx]);
                                Type*  vty = xp_type(var->field_types[idx]);
                                val = deep_clone_value(coerce_value(val, vty),
                                                       var->field_types[idx]);
                                Value* home = entry_alloca(vty, bname);
                                ensure_owned(home, vty, var->field_types[idx]);
                                release_owned_slot(home);
                                B.CreateStore(coerce_value(val, vty), home);
                                def_var(bname, home, vty);
                                if (needs_src(var->field_types[idx]))
                                    def_var_src(bname, var->field_types[idx]);
                            }
                            idx++;
                            if (comma == std::string::npos) break;
                            start = comma + 1;
                        }
                    }
                    if (!arm->children.empty() && arm->children[0]) {
                        // Single-expression arm (`diverge Some(v) -> show(v)`):
                        // the body is an expression node, not a statement;
                        // gen_stmt on it threw "statement kind 60".
                        // The arm body gets its OWN temp scope, popped
                        // here on the arm path: without it, temporaries
                        // created in the arm (e.g. a string-literal call
                        // argument) were recorded in the enclosing
                        // statement's temp scope and destroyed in the
                        // probe_end merge block, where the arm's SSA
                        // values do not dominate — on the not-taken path
                        // that destroyed a garbage pointer (the algo2
                        // golden segfault: `show_ints("astar_0_5", path)`
                        // in the untaken Some arm of a None result).
                        push_temp_scope();
                        if (arm->children[0]->kind == NodeKind::Block) gen_block(*arm->children[0], fn);
                        else gen_expr(*arm->children[0]);
                        pop_temp_scope();
                    }
                    pop_scope();
                    if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
                    B.SetInsertPoint(next_bb);
                }
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
                B.SetInsertPoint(end_bb);
                return;
            }
        }

        for (size_t i = 1; i < n.children.size(); i++) {
            auto& arm = n.children[i];
            if (!arm || arm->kind != NodeKind::ProbeArm) continue;

            BasicBlock* arm_bb  = BasicBlock::Create(ctx,"arm",fn);
            BasicBlock* next_bb = BasicBlock::Create(ctx,"next",fn);

            if (arm->value == "_") {
                // Wildcard — always taken
                B.CreateBr(arm_bb);
                B.SetInsertPoint(arm_bb);
                if (!arm->children.empty() && arm->children[0]) {
                    // Own temp scope per arm (see the enum path above).
                    push_temp_scope();
                    if (arm->children[0]->kind == NodeKind::Block) gen_block(*arm->children[0], fn);
                    else gen_expr(*arm->children[0]);
                    pop_temp_scope();
                }
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
                B.SetInsertPoint(next_bb);
                B.CreateBr(end_bb);
                break;
            } else {
                // Compare subject against pattern
                Value* cond;
                Type*  st = subj->getType();
                if (arm->value == "true" || arm->value == "false") {
                    // Bool pattern (`diverge true -> ...`): the subject
                    // is i1 (or a wider int holding 0/1).
                    int64_t pv = arm->value == "true" ? 1 : 0;
                    cond = st->isIntegerTy()
                        ? B.CreateICmpEQ(subj, ConstantInt::get(st, (uint64_t)pv))
                        : B.CreateICmpEQ(B.CreateICmpNE(subj, Constant::getNullValue(st)),
                                         B.getInt1(pv != 0));
                } else if (st->isFloatingPointTy()) {
                    cond = B.CreateFCmpOEQ(subj, ConstantFP::get(st, std::stod(arm->value)));
                } else if (st == B.getInt64Ty()) {
                    Value* pat = B.getInt64(std::stoll(arm->value));
                    cond = B.CreateICmpEQ(subj, pat);
                } else if (st == xpstr_ptr_ty()) {
                    Value* pat = make_cstr(arm->value);
                    cond = B.CreateCall(xprt_str_eq_cstr(), {subj, pat});
                } else if (st->isIntegerTy()) {
                    cond = B.CreateICmpEQ(subj,
                        ConstantInt::get(st, (uint64_t)std::stoll(arm->value)));
                } else {
                    throw std::runtime_error("probe pattern '" + arm->value +
                        "' cannot be compared with the subject type in the LLVM backend");
                }
                B.CreateCondBr(cond, arm_bb, next_bb);
                B.SetInsertPoint(arm_bb);
                if (!arm->children.empty() && arm->children[0]) {
                    // Own temp scope per arm (see the enum path above).
                    push_temp_scope();
                    if (arm->children[0]->kind == NodeKind::Block) gen_block(*arm->children[0], fn);
                    else gen_expr(*arm->children[0]);
                    pop_temp_scope();
                }
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
                B.SetInsertPoint(next_bb);
            }
        }
        if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
        B.SetInsertPoint(end_bb);
    }

    // ── Enum type declaration ─────────────────────────────────
    void ASTCodegen::gen_enum(const ASTNode& n) {
        if (enum_types.count(n.value)) return;          // already sized (as a dependency)
        if (enum_sizing.count(n.value))
            throw std::runtime_error("enum '" + n.value + "' contains itself by value "
                "(directly or through another enum); a recursive type needs an indirect "
                "payload, which the LLVM backend does not support yet");
        enum_sizing.insert(n.value);

        EnumInfo info;
        unsigned tag = 0;
        for (auto& v : n.children) {
            if (!v || v->kind != NodeKind::EnumVariant) continue;
            EnumVariantInfo vi;
            vi.name = v->value;
            vi.tag  = tag++;
            unsigned off = 0;
            for (auto& pt : v->children) {
                std::string ft = pt ? pt->extra : std::string();
                // A field whose type is another enum needs THAT enum sized
                // first, so its inline width is known.
                auto dit = enum_decls.find(ft);
                if (dit != enum_decls.end()) gen_enum(*dit->second);
                unsigned w = field_words_of(ft);
                vi.field_types.push_back(ft);
                vi.field_off.push_back(off);
                vi.field_words.push_back(w);
                off += w;
            }
            info.slots = std::max<unsigned>(info.slots, off);
            info.variants.push_back(std::move(vi));
        }
        std::vector<Type*> members = { B.getInt32Ty() };
        // Always at least one word so the struct has a stable, non-empty
        // shape even for fieldless enums.
        members.push_back(ArrayType::get(B.getInt64Ty(), std::max(1u, info.slots)));
        info.type = StructType::create(ctx, members, "enum." + n.value);
        enum_types[n.value] = std::move(info);
        enum_sizing.erase(n.value);
    }

    // ── Forge type declaration ────────────────────────────────
    void ASTCodegen::gen_forge(const ASTNode& n) {
        std::vector<Type*> field_types;
        std::vector<std::string> field_names;
        if (!forge_field_types.count(n.value)) {
            // Not seen by gen_module's pre-pass (e.g. declared inside a
            // realm): record the field source types here too, so an enum
            // payload naming this forge can still be sized and stored.
            std::vector<std::string> fts;
            for (auto& f : n.children)
                if (f && f->kind == NodeKind::FieldDecl)
                    fts.push_back(qualify_src(f->extra, realm_prefix_of(n.value)));
            forge_field_types[n.value] = std::move(fts);
        }
        for (auto& f : n.children) {
            if (!f || f->kind != NodeKind::FieldDecl) continue;
            field_types.push_back(xp_type(
                qualify_src(f->extra, realm_prefix_of(n.value))));
            field_names.push_back(f->value);
            if (!f->children.empty() && f->children[0])
                forge_defaults[n.value][f->value] = f->children[0].get();
        }
        // gen_module pre-creates every forge's named StructType (opaque)
        // before this pass, so a forge whose field names another forge
        // declared LATER in the source still resolves that field's type
        // through forge_types instead of xp_type's i64 default — which
        // silently laid the outer struct out with an 8-byte slot where
        // the whole inner struct belonged. Fill the placeholder's body
        // in here; a forge the pre-pass never saw (e.g. declared inside
        // a realm) is created complete in one step as before.
        StructType* st = nullptr;
        auto existing = forge_types.find(n.value);
        if (existing != forge_types.end() && existing->second->isOpaque()) {
            st = existing->second;
            st->setBody(field_types);
        } else if (existing == forge_types.end()) {
            st = StructType::create(ctx, field_types, "forge." + n.value);
            forge_types[n.value] = st;
        } else {
            st = existing->second; // already complete; nothing to redo
        }
        forge_fields[n.value] = field_names;
    }

#endif // ENABLE_LLVM
