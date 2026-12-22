// xphage_codegen_llvm — ASTCodegen methods (split from llvm_backend.cpp, structural refactor 2026-12-22)
#include "llvm_detail.hpp"

#ifdef ENABLE_LLVM

    bool ASTCodegen::ffi_layout_rec(const std::string& t_in, int base, FfiInfo& out,
                        int depth) {
        if (depth > 16) return false;
        std::string t = xphage::fntype::strip_qualifiers(t_in);
        std::string resolved = resolve_type_name(base_type_name(t));
        auto fit = forge_field_types.find(resolved);
        if (fit == forge_field_types.end() || fit->second.empty())
            return false;
        int off = 0, align = 1;
        for (auto& ft : fit->second) {
            std::string f = xphage::fntype::strip_qualifiers(ft);
            int fsize = 0, falign = 1;
            bool is_float = false, f32 = false;
            if (f == "i8" || f == "u8" || f == "byte" || f == "bool") {
                fsize = 1;
            } else if (f == "i16" || f == "u16") {
                fsize = 2; falign = 2;
            } else if (f == "i32" || f == "u32" || f == "char") {
                fsize = 4; falign = 4;
            } else if (f == "f32") {
                fsize = 4; falign = 4; is_float = true; f32 = true;
            } else if (f == "float" || f == "f64") {
                fsize = 8; falign = 8; is_float = true;
            } else if (f == "int" || f == "i64" || f == "u64" ||
                       f == "isize" || f == "usize" ||
                       (!f.empty() && f[0] == '*')) {
                fsize = 8; falign = 8;
            } else {
                FfiInfo sub;
                if (!ffi_layout_rec(f, 0, sub, depth + 1)) return false;
                // sub alignment = widest field alignment, capped 8
                int salign = 1;
                for (auto& sf : sub.fields)
                    salign = std::max(salign, std::min(sf.size, 8));
                fsize = sub.size; falign = salign;
                off = (off + falign - 1) / falign * falign;
                for (auto& sf : sub.fields)
                    out.fields.push_back(
                        {base + off + sf.off, sf.size, sf.is_float, sf.f32});
                if (falign > align) align = falign;
                off += fsize;
                continue;
            }
            off = (off + falign - 1) / falign * falign;
            out.fields.push_back({base + off, fsize, is_float, f32});
            if (falign > align) align = falign;
            off += fsize;
        }
        out.size = (off + align - 1) / align * align;
        out.ok = true;
        return true;
    }

    ASTCodegen::FfiInfo ASTCodegen::ffi_layout_of(const std::string& t) {
        FfiInfo out;
        ffi_layout_rec(t, 0, out, 0);
        return out;
    }

    bool ASTCodegen::is_forge_src(const std::string& t) {
        return forge_types.count(
                   resolve_type_name(base_type_name(
                       xphage::fntype::strip_qualifiers(t)))) > 0;
    }

    std::string ASTCodegen::target_triple_str() {
#if LLVM_VERSION_MAJOR >= 21
        return M.getTargetTriple().str();
#else
        return M.getTargetTriple();
#endif
    }

    // Coerced LLVM types for one struct param/return. Sets
    // by_pointer when the ABI passes a pointer to a copy
    // (byval param / sret return).
    std::vector<Type*> ASTCodegen::ffi_coerced(const FfiInfo& L, bool& by_pointer,
                                   const std::string& fname) {
        by_pointer = false;
        std::string triple = target_triple_str();
        bool windows = triple.find("windows") != std::string::npos ||
                       triple.find("mingw") != std::string::npos;
        bool aarch64 = triple.find("aarch64") != std::string::npos ||
                       triple.find("arm64") != std::string::npos;
        bool x86_64 = triple.find("x86_64") != std::string::npos;
        if (windows && x86_64) {
            if (L.size == 1 || L.size == 2 || L.size == 4 || L.size == 8)
                return {B.getInt64Ty()};
            by_pointer = true;
            return {opaque_ptr()};
        }
        if (aarch64) {
            // HFA: 1-4 fields, all the same float type.
            bool hfa = L.fields.size() >= 1 && L.fields.size() <= 4;
            for (auto& f : L.fields)
                if (!f.is_float || f.f32 != L.fields[0].f32) hfa = false;
            if (hfa) {
                Type* elem = L.fields[0].f32 ? (Type*)B.getFloatTy()
                                             : (Type*)B.getDoubleTy();
                return {ArrayType::get(elem, L.fields.size())};
            }
            if (L.size <= 8) return {B.getInt64Ty()};
            if (L.size <= 16)
                return {ArrayType::get(B.getInt64Ty(), 2)};
            by_pointer = true;
            return {opaque_ptr()};
        }
        if (x86_64) {
            if (L.size > 16) {
                by_pointer = true;
                return {opaque_ptr()};
            }
            std::vector<Type*> out;
            int words = (L.size + 7) / 8;
            for (int w = 0; w < words; w++) {
                bool any = false, all_float = true;
                for (auto& f : L.fields) {
                    if (f.off / 8 != w) continue;
                    any = true;
                    if (!f.is_float) all_float = false;
                }
                out.push_back(any && all_float ? (Type*)B.getDoubleTy()
                                               : (Type*)B.getInt64Ty());
            }
            return out;
        }
        throw std::runtime_error(
            "extern pulse `" + fname +
            "` passes a forge by value, which is not supported on "
            "target `" + triple + "` yet (x86_64 SysV, AArch64 and "
            "Windows x64 classification are implemented)");
    }

    Function* ASTCodegen::gen_extern(const ASTNode& n) {
        if (xphage::fntype::contains_fn_type(n.extra2))
            throw std::runtime_error("extern pulse `" + n.value +
                "` returns a closure: closures have no C ABI in the LLVM backend");
        for (auto& c : n.children)
            if (c && c->kind == NodeKind::FieldDecl &&
                xphage::fntype::contains_fn_type(c->extra) &&
                !xphage::fntype::is_c_callback_type(c->extra))
                throw std::runtime_error("extern pulse `" + n.value +
                    "` takes a closure parameter of type `" + c->extra +
                    "`: only `pulse() -> int` crosses an extern boundary "
                    "(as a task box) in the LLVM backend");
        if (Function* existing = M.getFunction(n.value)) return existing;
        ExternShape sh;
        {
            sh.str_ret = n.extra2 == "str";
            sh.ret_src = n.extra2;
            for (auto& c : n.children)
                if (c && c->kind == NodeKind::FieldDecl) {
                    sh.str_param.push_back(c->extra == "str");
                    sh.closure_param.push_back(
                        xphage::fntype::is_c_callback_type(c->extra));
                    sh.param_src.push_back(c->extra);
                }
            sh.struct_ffi = is_forge_src(n.extra2);
            for (auto& ps : sh.param_src)
                if (is_forge_src(ps)) sh.struct_ffi = true;
        }

        std::vector<Type*> param_types;
        Type* ret = nullptr;
        if (sh.struct_ffi) {
            // Struct-by-value: coerced types per target ABI.
            if (is_forge_src(n.extra2)) {
                FfiInfo L = ffi_layout_of(n.extra2);
                if (!L.ok)
                    throw std::runtime_error(
                        "extern pulse `" + n.value + "` returns forge `" +
                        n.extra2 + "` with no C ABI layout (XP2077)");
                sh.ret_coerced = ffi_coerced(L, sh.ret_by_pointer, n.value);
                if (sh.ret_by_pointer) {
                    param_types.push_back(opaque_ptr()); // sret
                    ret = B.getVoidTy();
                } else if (sh.ret_coerced.size() == 1) {
                    ret = sh.ret_coerced[0];
                } else {
                    ret = StructType::get(ctx, sh.ret_coerced);
                }
            } else {
                ret = xp_type(n.extra2);
            }
            for (auto& ps : sh.param_src) {
                if (is_forge_src(ps)) {
                    FfiInfo L = ffi_layout_of(ps);
                    if (!L.ok)
                        throw std::runtime_error(
                            "extern pulse `" + n.value +
                            "` takes forge `" + ps +
                            "` with no C ABI layout (XP2077)");
                    bool by_ptr = false;
                    auto coerced = ffi_coerced(L, by_ptr, n.value);
                    sh.param_coerced.push_back(coerced);
                    sh.param_by_pointer.push_back(by_ptr);
                    for (auto* t : coerced) param_types.push_back(t);
                } else {
                    sh.param_coerced.push_back({});
                    sh.param_by_pointer.push_back(false);
                    param_types.push_back(
                        xphage::fntype::is_c_callback_type(ps)
                            ? opaque_ptr() : xp_type(ps));
                }
            }
        } else {
            ret = xp_type(n.extra2);
            for (auto& c : n.children) {
                if (c && c->kind == NodeKind::FieldDecl) {
                    // A `pulse() -> int` parameter crosses as a task box
                    // pointer {fn, env}, built at the call site.
                    param_types.push_back(
                        xphage::fntype::is_c_callback_type(c->extra)
                            ? opaque_ptr() : xp_type(c->extra));
                }
            }
        }
        FunctionType* ft = FunctionType::get(ret, param_types, false);
        extern_shapes[n.value] = sh;
        Function* fn = Function::Create(ft, Function::ExternalLinkage, n.value, M);
        if (sh.struct_ffi) {
            unsigned idx = 0;
            if (sh.ret_by_pointer) {
                fn->addParamAttr(idx, Attribute::getWithStructRetType(
                    ctx, xp_type(n.extra2)));
                idx++;
            }
            for (size_t i = 0; i < sh.param_src.size(); i++) {
                if (is_forge_src(sh.param_src[i]) &&
                    sh.param_by_pointer[i]) {
                    fn->addParamAttr(idx, Attribute::getWithByValType(
                        ctx, xp_type(sh.param_src[i])));
                }
                idx += sh.param_coerced[i].empty()
                           ? 1 : (unsigned)sh.param_coerced[i].size();
            }
        }
        def_fn(n.value, fn);
        // Record the return source type like ordinary pulses: an
        // inferred binding (`atom p = malloc(16)`) needs to know it
        // holds a *mut void, or a later `p == q` is emitted as a
        // string content compare over foreign memory.
        if (!n.extra2.empty()) fn_ret_src_[n.value] = n.extra2;
        return fn;
    }

    // Call an extern pulse with forge param/return through the
    // coerced ABI types recorded in its ExternShape.
    Value* ASTCodegen::gen_extern_struct_call(Function* fn, const ExternShape& sh,
                                  const ASTNode& n) {
        std::vector<Value*> args;
        Value* sret_buf = nullptr;
        unsigned fn_idx = 0;
        if (sh.ret_by_pointer) {
            sret_buf = entry_alloca(xp_type(sh.ret_src), "ffi.sret");
            args.push_back(sret_buf);
            fn_idx++;
        }
        for (size_t i = 0; i < sh.param_src.size(); i++) {
            const ASTNode& anode = *n.children[i + 1];
            if (is_forge_src(sh.param_src[i])) {
                Type* sty = xp_type(sh.param_src[i]);
                Value* v = coerce_value(gen_expr(anode), sty);
                if (sh.param_by_pointer[i]) {
                    Value* tmp = entry_alloca(sty, "ffi.byval");
                    B.CreateStore(v, tmp);
                    args.push_back(tmp);
                    fn_idx++;
                } else {
                    // Stage the struct in a word buffer, load the
                    // coerced register values out of it.
                    Value* buf = entry_alloca(
                        ArrayType::get(B.getInt64Ty(), 2), "ffi.arg");
                    B.CreateStore(
                        ConstantAggregateZero::get(
                            ArrayType::get(B.getInt64Ty(), 2)), buf);
                    B.CreateStore(v, buf);
                    for (size_t w = 0; w < sh.param_coerced[i].size(); w++) {
                        Type* ct = sh.param_coerced[i][w];
                        if (ct->isArrayTy()) {
                            args.push_back(B.CreateLoad(ct, buf));
                        } else {
                            Value* gep = B.CreateGEP(
                                B.getInt64Ty(), buf,
                                {B.getInt64((int64_t)w)});
                            args.push_back(B.CreateLoad(ct, gep));
                        }
                        fn_idx++;
                    }
                }
                continue;
            }
            Value* arg = gen_expr(anode);
            if (i < sh.closure_param.size() && sh.closure_param[i]) {
                Value* cv = coerce_value(arg, closure_ty());
                Value* box = B.CreateCall(
                    xprt("xprt_env_alloc", opaque_ptr(), {B.getInt64Ty()}),
                    {B.getInt64(16)}, "task.box");
                B.CreateStore(B.CreateExtractValue(cv, {0}), box);
                Value* env_slot = B.CreateGEP(B.getInt8Ty(), box,
                                              {B.getInt64(8)});
                B.CreateStore(B.CreateExtractValue(cv, {1}), env_slot);
                B.CreateCall(xprt("xprt_env_retain", B.getVoidTy(),
                                  {opaque_ptr()}),
                             {B.CreateExtractValue(cv, {1})});
                args.push_back(box);
                fn_idx++;
                continue;
            }
            if (fn_idx < fn->arg_size())
                arg = coerce_value(
                    arg, fn->getFunctionType()->getParamType(fn_idx));
            if (i < sh.str_param.size() && sh.str_param[i] &&
                arg->getType()->isPointerTy())
                arg = B.CreateCall(
                    xprt("xprt_str_cstr", B.getPtrTy(), {xpstr_ptr_ty()}),
                    {arg});
            args.push_back(arg);
            fn_idx++;
        }
        CallInst* call = B.CreateCall(fn, args);
        {
            unsigned idx = 0;
            if (sh.ret_by_pointer) {
                call->addParamAttr(idx, Attribute::getWithStructRetType(
                    ctx, xp_type(sh.ret_src)));
                idx++;
            }
            for (size_t i = 0; i < sh.param_src.size(); i++) {
                if (is_forge_src(sh.param_src[i]) &&
                    sh.param_by_pointer[i])
                    call->addParamAttr(idx, Attribute::getWithByValType(
                        ctx, xp_type(sh.param_src[i])));
                idx += sh.param_coerced[i].empty()
                           ? 1 : (unsigned)sh.param_coerced[i].size();
            }
        }
        if (is_forge_src(sh.ret_src)) {
            Type* sty = xp_type(sh.ret_src);
            if (sh.ret_by_pointer) return B.CreateLoad(sty, sret_buf);
            Value* buf = entry_alloca(
                ArrayType::get(B.getInt64Ty(), 2), "ffi.ret");
            B.CreateStore(ConstantAggregateZero::get(
                              ArrayType::get(B.getInt64Ty(), 2)), buf);
            if (sh.ret_coerced.size() == 1) {
                B.CreateStore(call, buf);
            } else {
                for (size_t w = 0; w < sh.ret_coerced.size(); w++) {
                    Value* word = B.CreateExtractValue(call, {(unsigned)w});
                    Value* gep = B.CreateGEP(B.getInt64Ty(), buf,
                                             {B.getInt64((int64_t)w)});
                    B.CreateStore(word, gep);
                }
            }
            return B.CreateLoad(sty, buf);
        }
        if (fn->getReturnType()->isVoidTy()) return B.getInt64(0);
        if (sh.str_ret)
            return B.CreateCall(
                xprt("xprt_str_new", xpstr_ptr_ty(), {B.getPtrTy()}),
                {call});
        return call;
    }

    // ── Pulse (function) codegen ──────────────────────────────
    Function* ASTCodegen::gen_pulse(const ASTNode& n, const std::string& receiver) {
        std::string  name   = n.value.empty() ? "main" : n.value;
        struct CurFnGuard {
            std::string& m; std::string saved;
            CurFnGuard(std::string& mm, const std::string& v)
                : m(mm), saved(mm) { m = v; }
            ~CurFnGuard() { m = saved; }
        } cur_fn_guard(cur_fn_name_,
                       receiver.empty() ? name : receiver + "::" + name);
        std::string  ret_tn = n.extra2;
        bool is_main = (name == "main");

        // Collect params (FieldDecl children before body)
        std::vector<std::pair<std::string,std::string>> params;
        for (auto& c : n.children) {
            if (!c) continue;
            if (c->kind == NodeKind::FieldDecl) {
                params.push_back({c->value, c->extra});
            }
        }

        // Methods: the receiver is parameter 0, always a pointer to the
        // object — whether the method was written with an explicit `self`
        // parameter or, as in the language book, without one. Marked with a
        // sentinel type string and given the opaque pointer type below.
        static const std::string SELF_PTR = "\x01self_ptr";
        // Scope the receiver table to this function: nested generation (an
        // impl method emitted while another body is open) must neither see
        // nor clobber the caller's `self`.
        struct SelfGuard {
            std::unordered_map<std::string, std::string>& m;
            std::unordered_map<std::string, std::string> saved;
            explicit SelfGuard(std::unordered_map<std::string, std::string>& mm)
                : m(mm), saved(std::move(mm)) { m.clear(); }
            ~SelfGuard() { m = std::move(saved); }
        } self_guard(self_forge_);
        // Same scoping for this function's by-reference copy-outs.
        struct CopyOutGuard {
            std::vector<CopyOut>& m;
            std::vector<CopyOut> saved;
            explicit CopyOutGuard(std::vector<CopyOut>& mm)
                : m(mm), saved(std::move(mm)) { m.clear(); }
            ~CopyOutGuard() { m = std::move(saved); }
        } copyout_guard(cur_copyouts_);
        struct OwnedGuard {
            std::vector<OwnedSlot>& m;
            bool& active;
            std::vector<OwnedSlot> saved;
            bool saved_active;
            OwnedGuard(std::vector<OwnedSlot>& mm, bool& aa)
                : m(mm), active(aa), saved(std::move(mm)), saved_active(aa) {
                m.clear(); active = true;
            }
            ~OwnedGuard() { m = std::move(saved); active = saved_active; }
        } owned_guard(cur_owned_, owned_active_);
        if (!receiver.empty()) {
            for (size_t k = 0; k < params.size(); ) {
                if (params[k].first == "self") params.erase(params.begin() + k); else k++;
            }
            params.insert(params.begin(), {"self", SELF_PTR});
            self_forge_["self"] = receiver;
        }

        // Build LLVM function type. A by-reference forge parameter is a
        // `ptr` here, and Pass 2's forward declaration (gen_module) and
        // the impl-method declarations compute it the same way via
        // param_llvm_type — they must agree, or the bodiless
        // declaration below is not reused and LLVM creates a duplicate.
        Type* ret = is_main ? B.getInt32Ty() : xp_type(ret_tn);
        std::vector<Type*> param_types;
        for (auto& [pn,pt] : params)
            param_types.push_back(pt == SELF_PTR ? opaque_ptr() : param_llvm_type(pt));
        // Entry point: i32 @main(i32 argc, ptr argv) — see the
        // Pass 2 forward declaration in gen_module, which must
        // agree exactly. argc/argv are the C entry-point
        // parameters, not language-level ones (XPhage's main
        // declares none); the prologue below captures them into
        // the xprt runtime and the parameter-allocation loop
        // skips them (they have no entry in `params`).
        if (is_main) param_types = {B.getInt32Ty(), opaque_ptr()};
        {
            // `params` already carries the receiver as its first entry
            // (the SELF_PTR sentinel, which is not a by-ref forge), so
            // this vector aligns 1:1 with the LLVM parameter list.
            std::vector<std::string> ptypes;
            for (auto& [pn,pt] : params) ptypes.push_back(pt);
            record_byref(name, ptypes);
        }

        FunctionType* ft = FunctionType::get(ret, param_types, false);
        // Reuse the forward declaration Pass 2 already created for this
        // name instead of creating a SECOND Function. LLVM resolves a name
        // collision by renaming the newcomer (`main` -> `main.1`), which
        // left the clean symbol attached to an empty, bodiless
        // declaration while the real body lived under the suffixed name.
        // Calls between pulses hid this (they go through the tracked
        // Function*), but the linker resolves by NAME, so the C entry
        // point `main` bound to the empty declaration: every program
        // using an explicit `pulse main()` failed with "undefined
        // reference to `main'" on this backend. Only a matching, still
        // bodiless declaration is reused — a same-named function that
        // already has a body is a genuine duplicate and must stay
        // distinct rather than be silently merged.
        Function* fn = nullptr;
        const std::string symbol = pulse_symbol_name(name);
        if (Function* existing = M.getFunction(symbol)) {
            if (existing->empty() && existing->getFunctionType() == ft) fn = existing;
        }
        if (!fn) fn = Function::Create(ft, Function::ExternalLinkage, symbol, M);
        // Keyed by both names: Pass 2 records the XPhage name, and
        // one lookup goes through the Function's own (symbol) name.
        fn_ret_src_[name] = ret_tn;
        fn_ret_src_[fn->getName().str()] = ret_tn;

        // Name params
        size_t i = 0;
        for (auto& arg : fn->args()) {
            if (i < params.size()) {
                arg.setName(params[i].first);
                i++;
            }
        }
        def_fn(name, fn);

        // Find body block
        const ASTNode* body = nullptr;
        for (auto& c : n.children) {
            if (c && c->kind == NodeKind::Block) { body = c.get(); break; }
        }
        if (!body) {
            // Declaration-only (forward decl) — no body needed
            fn->setLinkage(Function::ExternalLinkage);
            return fn;
        }

        BasicBlock* entry = BasicBlock::Create(ctx, "entry", fn);
        B.SetInsertPoint(entry);
        push_scope();

        if (is_main && fn->arg_size() >= 2) {
            // Capture the process arguments into the xprt runtime
            // before any user code runs (os_argc/os_arg/os_args).
            B.CreateCall(
                xprt("xprt_args_init", B.getVoidTy(),
                     {B.getInt32Ty(), opaque_ptr()}),
                {fn->getArg(0), fn->getArg(1)});
        }

        if (is_main && !pending_flux_inits_.empty()) {
            for (auto& [g, init] : pending_flux_inits_) {
                push_temp_scope();
                Value* v = gen_expr(*init);
                Type* gt = g->getValueType();
                if (is_fresh_value_expr(*init)) mark_temp_transferred(v);
                B.CreateStore(coerce_value(v, gt), g);
                pop_temp_scope();
            }
            pending_flux_inits_.clear();
        }

        // Allocate and store each arg
        i = 0;
        for (auto& arg : fn->args()) {
            // Arguments beyond the declared XPhage parameters are
            // main's argc/argv (already captured by the prologue
            // above); they are not language-level variables.
            if (i >= params.size()) { i++; continue; }
            // By-reference forge parameter: the incoming value is a ptr
            // to the caller's struct. Copy IN into a local alloca so the
            // body reads/writes an ordinary local (every field access,
            // method receiver and nested call already works on locals),
            // and remember a `mut_ref` one for copy-OUT at each return.
            if (params[i].second != SELF_PTR) {
                bool is_mut = false;
                if (Type* sty = byref_forge_struct(params[i].second, &is_mut)) {
                    Value* local = B.CreateAlloca(sty, nullptr, params[i].first);
                    B.CreateStore(B.CreateLoad(sty, &arg, params[i].first + ".in"), local);
                    def_var(params[i].first, local, sty);
                    {
                        std::string bt = xphage::fntype::strip_qualifiers(params[i].second);
                        if (needs_src(bt)) def_var_src(params[i].first, bt);
                    }
                    if (is_mut) cur_copyouts_.push_back({&arg, local, sty});
                    i++;
                    continue;
                }
            }
            Type* aty = params[i].second == SELF_PTR ? opaque_ptr() : xp_type(params[i].second);
            Value* alloca = B.CreateAlloca(aty, nullptr, params[i].first);
            // A plain (unqualified) Vec<T> parameter has COPY semantics per
            // the language book: the callee gets its own array and cannot
            // affect the caller's. A Vec is an XpVec* handle here, so
            // storing the incoming pointer would let the callee mutate the
            // caller's data (observed: caller's len grew from 1 to 3). Clone
            // on entry. `ref` / `mut_ref` (and `own`) keep sharing the
            // handle, which is exactly their documented meaning.
            Value* incoming = &arg;
            {
                const std::string& pty = params[i].second;
                bool qualified = pty.compare(0, 4, "ref ") == 0 ||
                                 pty.compare(0, 8, "mut_ref ") == 0 ||
                                 pty.compare(0, 4, "own ") == 0;
                if (!qualified && type_needs_deep_clone(pty)) {
                    // Deep value copy (deep_clone_value): the runtime
                    // clone copies the slot array/table, and any
                    // element that itself contains a container is
                    // cloned recursively, so the callee's copy is as
                    // independent of the caller's data as the C++
                    // backends' by-value parameter copy — including
                    // for Vec<Vec<...>> and Map<K, Vec<...>>.
                    incoming = deep_clone_value(&arg, pty);
                }
            }
            {
                const std::string& pty = params[i].second;
                bool ref_like = pty.compare(0, 4, "ref ") == 0 ||
                                pty.compare(0, 8, "mut_ref ") == 0;
                if (!ref_like && pty != SELF_PTR)
                    ensure_owned(alloca, aty,
                                 xphage::fntype::strip_qualifiers(pty));
            }
            B.CreateStore(coerce_value(incoming, aty), alloca);
            def_var(params[i].first, alloca, aty);
            if (needs_src(params[i].second))
                def_var_src(params[i].first,
                            xphage::fntype::strip_qualifiers(params[i].second));
            i++;
        }

        gen_block(*body, fn);
        pop_scope();

        // Add implicit return if block didn't terminate. The null
        // value covers every return type (i32 main, i64 void pulse,
        // struct/ptr alike); the old per-type chain fell through to
        // CreateRetVoid() for struct/pointer returns, which is a
        // verifier error in a function returning a value.
        if (!xp_has_terminator(B.GetInsertBlock())) {
            emit_copy_outs();
            emit_owned_releases();
            if (ret->isVoidTy()) B.CreateRetVoid();
            else B.CreateRet(Constant::getNullValue(ret));
        }

        // No per-pulse verifyFunction here: it was diagnostic only
        // (errors printed, never fatal) and the module is verified
        // once before emission.
        return fn;
    }

    std::string ASTCodegen::sanitize_id(const std::string& s) {
        std::string r; for(char c:s) r += (isalnum(c)?c:'_'); return r;
    }

    // Flattens every `realm Name { members... }` block's members into
    // the top-level list, each with its declared name qualified as
    // "Name::member" — mirrors ir_lower.cpp's identical RealmDecl
    // handling (see its own extensive comment for the full rationale;
    // this is the same fix, ported to this backend's different
    // architecture). ir_lower.cpp folds this qualification into its
    // single-pass lower_top dispatch directly; this backend instead
    // makes three separate passes directly over the top-level Program
    // vector (forge types, then pulse forward-decls, then bodies), and
    // a realm's nested members are children of the RealmDecl node, not
    // top-level entries — so none of those three passes would ever
    // see them without this flattening happening first, ahead of all
    // three. A nested `realm` recurses naturally, since flattening a
    // nested RealmDecl's own children (after qualifying the nested
    // realm's members with the combined "Outer::Inner::member" prefix)
    // happens inline in the same recursive call, so the eventual
    // top-level list is already fully flat and needs no repeated
    // passes.
    void ASTCodegen::flatten_realms(const Program& in, Program& out,
                                const std::string& prefix) {
        for (auto& top : in) {
            if (!top) continue;
            if (top->kind == NodeKind::RealmDecl) {
                std::string inner_prefix = prefix.empty() ? top->value
                                          : prefix + "::" + top->value;
                flatten_realms(top->children, out, inner_prefix);
                continue;
            }
            if (top->kind == NodeKind::Block && !top->children.empty()) {
                bool all_extern = true;
                for (auto& c : top->children) if (!c || c->kind != NodeKind::ExternDecl) all_extern = false;
                if (all_extern) { for (auto& c : top->children) out.push_back(c); continue; }
            }
            if (prefix.empty()) {
                out.push_back(top);
                continue;
            }
            if (top->kind == NodeKind::ConstDecl || top->kind == NodeKind::AtomDecl ||
                top->kind == NodeKind::ShadowDecl ||
                top->kind == NodeKind::FluxDecl ||
                top->kind == NodeKind::GlobalDecl) {
                // Qualified declaration (Geo::LIMIT vs
                // Physics::LIMIT are distinct globals; unqualified
                // lowering aliased them by declaration order).
                // Bare references inside the realm resolve back
                // through resolve_var_name, qualified references
                // name the same global directly.
                auto qualified = std::make_shared<ASTNode>(*top);
                qualified->value = prefix + "::" + top->value;
                out.push_back(qualified);
                continue;
            }
            if (top->kind == NodeKind::ForgeDecl || top->kind == NodeKind::NexusDecl ||
                top->kind == NodeKind::EnumDecl ||
                top->kind == NodeKind::PulseDecl || top->kind == NodeKind::AsyncPulseDecl) {
                auto qualified = std::make_shared<ASTNode>(*top);
                qualified->value = prefix + "::" + top->value;
                out.push_back(qualified);
                continue;
            }
            if (top->kind == NodeKind::ImplDecl) {
                auto qualified = std::make_shared<ASTNode>(*top);
                if (top->extra.find("::") == std::string::npos)
                    qualified->extra = prefix + "::" + top->extra;
                out.push_back(qualified);
                continue;
            }
            // LinkStmt/UseDecl/other: no declaration to qualify.
            out.push_back(top);
        }
    }

    // ── Top-level module codegen ──────────────────────────────
    void ASTCodegen::gen_module(const Program& prog_in) {
        Program prog;
        flatten_realms(prog_in, prog);

        // The `str` primitives (the typer rewrites `s.len()`, `s.char_at(i)`, ... into
        // calls of `xp_str_*`): declared up front against the runtime, so every call
        // resolves like an ordinary function.
        {
            Type* sp  = xpstr_ptr_ty();
            Type* i64 = B.getInt64Ty();
            auto reg = [&](const char* xp, FunctionCallee c) {
                if (auto* f = dyn_cast<Function>(c.getCallee())) scopes[0].fns[xp] = f;
            };
            reg("xp_str_len",         xprt("xprt_str_len",         i64,            {sp}));
            reg("xp_str_byte_at",     xprt("xprt_str_byte_at",     B.getInt8Ty(),  {sp, i64}));
            reg("xp_str_char_at",     xprt("xprt_str_char_at",     B.getInt32Ty(), {sp, i64}));
            reg("xp_str_char_len_at", xprt("xprt_str_char_len_at", i64,            {sp, i64}));
            reg("xp_str_slice",       xprt("xprt_str_slice",       sp,             {sp, i64, i64}));
        }

        // Pre-pass: collect every `use Realm::member` alias, mirroring
        // ir_lower.cpp's identical collect_uses pre-pass (see its own
        // comment for the wildcard-`use Realm::*` caveat, which
        // applies here too — left unhandled deliberately rather than
        // guessed at).
        for (auto& top : prog) {
            if (!top || top->kind != NodeKind::UseDecl) continue;
            const std::string& path = top->value;
            bool is_wildcard = path.size() >= 3 && path.compare(path.size()-3, 3, "::*") == 0;
            if (is_wildcard) continue;
            size_t last = path.rfind("::");
            if (last == std::string::npos) continue;
            std::string bare = path.substr(last + 2);
            if (!bare.empty()) use_aliases[bare] = path;
        }

        // Pass 1a: enum types. Registered FIRST so a forge field or a
        // pulse signature can name one, and so an enum whose payload is
        // another enum resolves (gen_enum sizes a dependency on demand, so
        // declaration order between enums does not matter).
        for (auto& top : prog) {
            if (top && top->kind == NodeKind::EnumDecl) enum_decls[top->value] = top.get();
            if (top && top->kind == NodeKind::ForgeDecl) {
                forge_decls[top->value] = top.get();
                std::vector<std::string> fts;
                for (auto& f : top->children)
                    if (f && f->kind == NodeKind::FieldDecl)
                        fts.push_back(qualify_src(f->extra,
                                                  realm_prefix_of(top->value)));
                forge_field_types[top->value] = std::move(fts);
            }
        }
        for (auto& top : prog) {
            if (!top) continue;
            if (top->kind == NodeKind::EnumDecl) gen_enum(*top);
        }
        // Pass 1b: forge types (needed before function bodies reference them).
        // Pre-create every forge's named StructType first (opaque, no
        // body): gen_forge then fills bodies in via setBody, so by-value
        // fields referencing a forge declared later in the source resolve
        // to the real struct type regardless of declaration order — the
        // same order-independence the function forward declarations in
        // Pass 2 already provide for pulses.
        for (auto& top : prog) {
            if (!top) continue;
            if (top->kind == NodeKind::ForgeDecl && !top->value.empty() &&
                !forge_types.count(top->value))
                forge_types[top->value] = StructType::create(ctx, "forge." + top->value);
        }
        for (auto& top : prog) {
            if (!top) continue;
            if (top->kind == NodeKind::ForgeDecl) gen_forge(*top);
        }

        // Pass 2: forward-declare all pulses so mutual recursion works.
        // Extern declarations too: a realm pulse body (file-scope
        // `realm AeonCoreX::Capsid` main calling stdlib sqrt) is
        // generated in Pass 3 order, which the section split may
        // place before the extern block. gen_extern is idempotent.
        for (auto& top : prog) {
            if (!top) continue;
            if (top->kind == NodeKind::ExternDecl) gen_extern(*top);
            if (top->kind == NodeKind::PulseDecl ||
                top->kind == NodeKind::AsyncPulseDecl) {
                std::string nm = top->value.empty() ? "main" : top->value;
                cur_fn_name_ = nm;
                // Create forward decl. Parameter types MUST be computed
                // exactly as gen_pulse computes them (param_llvm_type),
                // or a by-reference forge parameter makes this
                // declaration's type differ from the body's and the
                // reuse check in gen_pulse fails, duplicating the function.
                std::vector<Type*> param_types;
                std::vector<std::string> ptypes;
                for (auto& c : top->children) {
                    if (c && c->kind == NodeKind::FieldDecl) {
                        param_types.push_back(param_llvm_type(c->extra));
                        ptypes.push_back(c->extra);
                    }
                }
                record_byref(nm, ptypes);
                bool is_main = (nm == "main");
                Type* ret = is_main ? B.getInt32Ty() : xp_type(top->extra2);
                // The entry point's real signature is
                // i32 @main(i32 argc, ptr argv) so its prologue can
                // capture the process arguments into the xprt
                // runtime (os_argc/os_arg/os_args). gen_pulse builds
                // the identical type, or its reuse check fails and
                // the body lands on a renamed duplicate.
                if (is_main) param_types = {B.getInt32Ty(), opaque_ptr()};
                FunctionType* ft = FunctionType::get(ret, param_types, false);
                // Symbol name may differ from the XPhage name (`abs`
                // -> xp_abs, see pulse_symbol_name); gen_pulse must
                // build the identical symbol or its reuse check
                // fails. The registry key stays the XPhage name.
                Function* fn = Function::Create(ft, Function::ExternalLinkage,
                                                pulse_symbol_name(nm), M);
                def_fn(nm, fn);
                // Record the declared return type NOW, not only when the
                // body is generated (gen_pulse): a caller generated
                // earlier (e.g. main, before a library helper's body)
                // binding `atom ks = map_keys_sorted(m)` needs the
                // callee's return source type ("Vec<str>") to recognise
                // later method calls on the binding. When it was only
                // recorded at body-generation time, such bindings got
                // no source type and every method call on them failed
                // as unsupported.
                if (!top->extra2.empty()) fn_ret_src_[nm] = top->extra2;
            }
            // impl methods: `Forge__method(ptr self, params...)`. Declared up
            // front like pulses, so a call may precede the impl block in the
            // file and methods may call one another.
            if (top->kind == NodeKind::ImplDecl && !top->extra.empty()) {
                for (auto& m : top->children) {
                    if (!m || m->value.empty() ||
                        (m->kind != NodeKind::MethodDecl && m->kind != NodeKind::PulseDecl &&
                         m->kind != NodeKind::AsyncPulseDecl)) continue;
                    std::string nm = top->extra + "__" + m->value;
                    std::vector<Type*> pts = { opaque_ptr() };
                    std::vector<std::string> ptypes;
                    for (auto& c : m->children)
                        if (c && c->kind == NodeKind::FieldDecl && c->value != "self") {
                            pts.push_back(param_llvm_type(c->extra));
                            ptypes.push_back(c->extra);
                        }
                    record_byref(nm, ptypes, /*self_first=*/true);
                    FunctionType* ft = FunctionType::get(xp_type(m->extra2), pts, false);
                    Function* fn = Function::Create(ft, Function::ExternalLinkage, nm, M);
                    def_fn(nm, fn);
                    if (!m->extra2.empty()) fn_ret_src_[nm] = m->extra2;
                }
            }
        }

        // Pass 3: emit all pulse bodies + impl methods + top-level stmts
        Function* implicit_main = nullptr;
        BasicBlock* implicit_entry = nullptr;
        bool has_explicit_main = false;

        // Check for explicit main pulse
        for (auto& top : prog) {
            if (!top) continue;
            if ((top->kind == NodeKind::PulseDecl || top->kind == NodeKind::AsyncPulseDecl)
                && (top->value == "main" || top->value.empty())) {
                has_explicit_main = true;
                break;
            }
        }

        // If no explicit main, create implicit one for top-level stmts
        if (!has_explicit_main) {
            // i32 @main(i32 argc, ptr argv), like the explicit-main
            // path: capture the process arguments into the xprt
            // runtime before the top-level statements are emitted
            // into this entry block (they append after this call).
            FunctionType* mft = FunctionType::get(B.getInt32Ty(),
                {B.getInt32Ty(), opaque_ptr()}, false);
            implicit_main = Function::Create(mft, Function::ExternalLinkage,
                                             pulse_symbol_name("main"), M);
            implicit_entry = BasicBlock::Create(ctx, "entry", implicit_main);
            B.SetInsertPoint(implicit_entry);
            def_fn("main", implicit_main);
            push_scope();
            owned_active_ = true;
            B.CreateCall(
                xprt("xprt_args_init", B.getVoidTy(),
                     {B.getInt32Ty(), opaque_ptr()}),
                {implicit_main->getArg(0), implicit_main->getArg(1)});
        }

        // `flux` is module-level mutable state, reachable from every function. With
        // an explicit `pulse main()` (no implicit main) the per-declaration case
        // below is skipped, so the global was never created: every read of the
        // variable fell through to a silent 0. Create all of them here instead,
        // zero-initialised, and queue their initialisers for main's prologue.
        // Under an implicit main they are pre-created too (initialisers
        // still store at the declaration point below, preserving
        // statement order): a pulse or closure generated before the
        // declaration must already resolve the live global, exactly
        // as declaration order does not matter on the other backends.
        {
            for (auto& top : prog) {
                if (!top || top->kind != NodeKind::FluxDecl) continue;
                Type* ty = xp_type(qualify_src(top->extra, realm_prefix_of(top->value)));
                auto* g = new GlobalVariable(M, ty, /*isConstant=*/false,
                    GlobalValue::InternalLinkage, Constant::getNullValue(ty),
                    "flux." + top->value);
                scopes[0].vars[top->value] = g;
                scopes[0].var_types[top->value] = ty;
                if (needs_src(qualify_src(top->extra, realm_prefix_of(top->value)))) scopes[0].var_src[top->value] =
                    qualify_src(top->extra, realm_prefix_of(top->value));
                precreated_globals_.insert(top->value);
                if (!implicit_main && !top->children.empty() && top->children[0])
                    pending_flux_inits_.push_back({g, top->children[0].get()});
            }
            // Top-level `const` / `atom` have the same problem `flux` had,
            // in two different shapes. `const`'s per-declaration case below
            // created the global but only stored its initialiser under an
            // implicit main, so with an explicit `pulse main()` every read
            // silently produced 0 (`const LIMIT: int = 100` printed 0).
            // `atom` had no top-level case at all, so a module-level
            // constant (the stdlib math module's `atom PI: float = ...`)
            // threw "has no storage". Create both kinds of globals here,
            // exactly like flux, and queue their initialisers for main's
            // prologue (pending_flux_inits_ is really "pending top-level
            // global initialisers"; the name is kept from the flux fix).
            // SCALAR types only: a forge/Vec-typed top-level atom (e.g.
            // `atom r = spawn Result { ... }` in an implicit-main program)
            // is a different, already-working path (gen_stmt's AtomDecl,
            // with its SpawnExpr type inference) and must not be
            // intercepted -- an i64 global there stored the spawn pointer
            // as an integer and reads produced address garbage.
            for (auto& top : prog) {
                if (!top || (top->kind != NodeKind::ConstDecl &&
                             top->kind != NodeKind::AtomDecl &&
                             top->kind != NodeKind::ShadowDecl)) continue;
                if (top->extra.empty()) continue;
                Type* ty = xp_type(qualify_src(top->extra, realm_prefix_of(top->value)));
                if (!ty->isIntegerTy() && !ty->isFloatingPointTy() &&
                    !ty->isPointerTy()) continue;
                auto* g = new GlobalVariable(M, ty, /*isConstant=*/false,
                    GlobalValue::InternalLinkage, Constant::getNullValue(ty),
                    (top->kind == NodeKind::ConstDecl ? "const."
                     : top->kind == NodeKind::ShadowDecl ? "shadow." : "atom.") + top->value);
                scopes[0].vars[top->value] = g;
                scopes[0].var_types[top->value] = ty;
                if (needs_src(qualify_src(top->extra, realm_prefix_of(top->value)))) scopes[0].var_src[top->value] =
                    qualify_src(top->extra, realm_prefix_of(top->value));
                precreated_globals_.insert(top->value);
                if (!implicit_main && !top->children.empty() && top->children[0])
                    pending_flux_inits_.push_back({g, top->children[0].get()});
            }
        }
        for (auto& top : prog) {
            if (!top) continue;
            switch (top->kind) {
                case NodeKind::ForgeDecl:
                case NodeKind::EnumDecl:
                case NodeKind::NexusDecl:
                case NodeKind::LinkStmt:
                    break; // already handled / metadata only

                case NodeKind::RealmDecl:
                    // Every RealmDecl (including nested ones) is fully
                    // consumed by flatten_realms above, before any of
                    // the three passes in this function ever run — a
                    // bare RealmDecl node can no longer reach this
                    // switch at all, since its members were already
                    // hoisted into `prog` under qualified names. Kept
                    // as a no-op case (rather than removed) only as a
                    // defensive fallback.
                    break;

                case NodeKind::UseDecl:
                    // `use Realm::member` import aliasing — NOT
                    // implemented yet (see "still open" in
                    // XIL_RESTORE_STATUS.md's Part -11 for the exact
                    // gap this leaves: an unqualified reference to a
                    // realm member after `use` still requires the
                    // qualified name to resolve; only the qualified-
                    // reference path itself — PathExpr/CallExpr,
                    // fixed above — actually works).
                    break;

                case NodeKind::ExternDecl:
                    gen_extern(*top);
                    break;

                case NodeKind::CapsuleBlock: {
                    if (implicit_main) gen_stmt(*top, implicit_main);
                    break;
                }

                case NodeKind::UnsafeBlock: {
                    // Transparent: lower the inner declarations/statements
                    // through this same top-level dispatch.
                    if (!top->children.empty() && top->children[0]) {
                        for (auto& inner : top->children[0]->children) {
                            if (!inner) continue;
                            if (inner->kind == NodeKind::ExternDecl) {
                                gen_extern(*inner);
                            } else if (implicit_main) {
                                gen_stmt(*inner, implicit_main);
                            }
                        }
                    }
                    break;
                }

                case NodeKind::GlobalDecl: {
                    if (!implicit_main) break;
                    // Global as local in implicit main
                    Type* ty = B.getInt64Ty();
                    Value* a  = B.CreateAlloca(ty, nullptr, top->value);
                    def_var(top->value, a, ty);
                    if (!top->children.empty() && top->children[0]) {
                        Value* v = gen_expr(*top->children[0]);
                        B.CreateStore(coerce_value(v, ty), a);
                    }
                    break;
                }

                case NodeKind::AtomDecl: {
                    // A top-level `atom` with a scalar declared type is a
                    // module-level constant (e.g. the stdlib math module's
                    // `atom PI: float = ...`). With an explicit main the
                    // pre-pass above already created the global and queued
                    // its initialiser. Under an implicit main, do exactly
                    // what ConstDecl below does: a real GlobalVariable in
                    // scopes[0], initialised at this point in the implicit
                    // body. Any other top-level atom (unannotated, or
                    // forge/Vec-typed like `atom r = spawn Result { ... }`)
                    // keeps the pre-existing route through gen_stmt, whose
                    // AtomDecl case has the SpawnExpr type inference these
                    // need; under an explicit main those still hit the
                    // "has no storage" hard error, as before.
                    Type* aty = top->extra.empty() ? nullptr : xp_type(qualify_src(top->extra, realm_prefix_of(top->value)));
                    bool scalar_const = aty && (aty->isIntegerTy() ||
                                                aty->isFloatingPointTy() ||
                                                aty->isPointerTy());
                    if (!scalar_const) {
                        if (implicit_main) gen_stmt(*top, implicit_main);
                        break;
                    }
                    if (!implicit_main) break;
                    // Reuse the pre-created global (a closure/pulse
                    // generated earlier may already alias it live);
                    // only the initialiser store happens here.
                    auto* g = precreated_globals_.count(top->value)
                        ? dyn_cast<GlobalVariable>(scopes[0].vars[top->value])
                        : nullptr;
                    if (!g) {
                        g = new GlobalVariable(M, aty, /*isConstant=*/false,
                            GlobalValue::InternalLinkage, Constant::getNullValue(aty),
                            "atom." + top->value);
                        scopes[0].vars[top->value] = g;
                        scopes[0].var_types[top->value] = aty;
                        if (needs_src(qualify_src(top->extra, realm_prefix_of(top->value)))) scopes[0].var_src[top->value] =
                        qualify_src(top->extra, realm_prefix_of(top->value));
                    }
                    if (!top->children.empty() && top->children[0]) {
                        Value* v = gen_expr(*top->children[0]);
                        B.CreateStore(coerce_value(deep_clone_value(
                            coerce_value(v, g->getValueType()), top->extra),
                            g->getValueType()), g);
                    }
                    break;
                }

                case NodeKind::ShadowDecl: {
                    Type* aty = top->extra.empty() ? nullptr : xp_type(qualify_src(top->extra, realm_prefix_of(top->value)));
                    bool scalar_global = aty && (aty->isIntegerTy() ||
                                                aty->isFloatingPointTy() ||
                                                aty->isPointerTy());
                    if (!scalar_global) {
                        if (implicit_main) gen_stmt(*top, implicit_main);
                        break;
                    }
                    if (!implicit_main) break; // pre-created above
                    auto* g = precreated_globals_.count(top->value)
                        ? dyn_cast<GlobalVariable>(scopes[0].vars[top->value])
                        : nullptr;
                    if (!g) {
                        g = new GlobalVariable(M, aty, /*isConstant=*/false,
                            GlobalValue::InternalLinkage, Constant::getNullValue(aty),
                            "shadow." + top->value);
                        scopes[0].vars[top->value] = g;
                        scopes[0].var_types[top->value] = aty;
                        if (needs_src(qualify_src(top->extra, realm_prefix_of(top->value)))) scopes[0].var_src[top->value] =
                        qualify_src(top->extra, realm_prefix_of(top->value));
                    }
                    if (!top->children.empty() && top->children[0]) {
                        Value* v = gen_expr(*top->children[0]);
                        B.CreateStore(coerce_value(v, aty), g);
                    }
                    break;
                }

                case NodeKind::ConstDecl: {
                    // With an explicit main, a scalar const's global was
                    // already created by the pre-pass above and its
                    // initialiser queued for main's prologue; creating a
                    // second one here (the old behaviour) registered a
                    // fresh zero-initialised global and the initialiser
                    // was never stored anywhere (reads silently gave 0).
                    // A non-scalar const keeps the old behaviour below.
                    if (!implicit_main && precreated_globals_.count(top->value)) break;
                    // A top-level `const` needs the exact same fix as
                    // `flux` just below, for a related but distinct
                    // reason: ordinary top-level consts (e.g. `const
                    // LIMIT: int = 100` in the golden order_independence
                    // test, which passes) happened to already work when
                    // routed through gen_stmt's local-scoped ConstDecl
                    // case, ONLY because every reference to them was
                    // also inside the same implicit-main body. A
                    // realm-scoped const (e.g. Geometry::PI, left
                    // unqualified by flatten_realms per its own
                    // documented reasoning — matching how it's
                    // referenced unqualified from other pulses in the
                    // same realm) breaks that assumption: it's declared
                    // here (as a top-level statement, hitting this
                    // switch) but read from Geometry::circle_area, a
                    // genuinely separate LLVM Function — so a plain
                    // CreateAlloca inside implicit_main was invisible
                    // there, and (worse than flux's old silent-zero
                    // symptom) each *reference* to PI inside
                    // circle_area apparently re-declared its own local
                    // via the SAME "not found → fall through to a
                    // fresh local" pattern, producing two conflicting
                    // `%PI` SSA definitions in one function — a real,
                    // caught-by-running LLVM verifier error
                    // ("Instruction does not dominate all uses!"),
                    // followed by a segfault once the module ran
                    // anyway despite the verifier's complaint. Same
                    // fix as FluxDecl below: a real GlobalVariable
                    // registered into scopes[0] rather than an alloca
                    // in whichever function happens to be emitting it.
                    // Applied unconditionally (not just for
                    // realm-originated consts) since a global is
                    // strictly more correct for a top-level const in
                    // every case, including the ones that already
                    // happened to work under the old local-alloca
                    // behavior purely by coincidence.
                    Type* ty = xp_type(qualify_src(top->extra, realm_prefix_of(top->value)));
                    auto* g = precreated_globals_.count(top->value)
                        ? dyn_cast<GlobalVariable>(scopes[0].vars[top->value])
                        : nullptr;
                    if (!g) {
                        g = new GlobalVariable(M, ty, /*isConstant=*/false,
                            GlobalValue::InternalLinkage, Constant::getNullValue(ty),
                            "const." + top->value);
                        scopes[0].vars[top->value] = g;
                        scopes[0].var_types[top->value] = ty;
                        if (needs_src(qualify_src(top->extra, realm_prefix_of(top->value)))) scopes[0].var_src[top->value] =
                            qualify_src(top->extra, realm_prefix_of(top->value));
                    }
                    if (!top->children.empty() && top->children[0] && implicit_main) {
                        Value* v = gen_expr(*top->children[0]);
                        B.CreateStore(coerce_value(deep_clone_value(
                            coerce_value(v, g->getValueType()), top->extra),
                            g->getValueType()), g);
                    }
                    break;
                }

                case NodeKind::FluxDecl: {
                    // With an explicit `pulse main()` there is no implicit main to hold the
                    // initialiser; the global itself was already created by the pre-pass
                    // below and is initialised in main's prologue (see gen_pulse).
                    if (!implicit_main) break;
                    // `flux` is XPhage's mutable global state, meant
                    // to be visible from anywhere — including an
                    // `absorb "event" { ... }` handler, which is its
                    // own separate LLVM Function with a fresh,
                    // independent scope stack. A plain CreateAlloca
                    // here put the storage on main's stack frame,
                    // which is invisible to any other function by
                    // construction — every `absorb` handler's read of
                    // a flux variable silently fell through
                    // Identifier's own gen_expr "not found" fallback
                    // (a plain `i64 0`, not a compile error — see that
                    // case's own comment), so `absorb "purchase" {
                    // event_count = event_count + 1 }` never actually
                    // incremented anything visible outside the handler
                    // either. Caught by running the golden events test
                    // against real generated output.
                    //
                    // Fixed with a real, module-level GlobalVariable
                    // instead — registered into scopes[0] (the base
                    // scope pushed once in the constructor and never
                    // popped, unlike every per-function scope pushed
                    // by push_scope/pop_scope) rather than
                    // scopes.back(), so lookup()'s scope-stack walk
                    // (which always checks all the way down to index 0
                    // as a last resort) finds it from ANY function, not
                    // just whichever one happened to be on top when it
                    // was declared — the same reason ordinary def_var
                    // callers use scopes.back(): every OTHER kind of
                    // variable genuinely should be scoped to wherever
                    // it's declared, only `flux`'s "reachable from
                    // anywhere" semantics need this base-scope
                    // treatment. A GlobalVariable needs a Constant
                    // initializer (not an arbitrary computed Value*),
                    // so it's zero-initialized here and the real
                    // initializer expression (if any) is stored into
                    // it as a normal instruction in main's body, same
                    // as the alloca version already did.
                    Type* ty = xp_type(qualify_src(top->extra, realm_prefix_of(top->value)));
                    auto* g = precreated_globals_.count(top->value)
                        ? dyn_cast<GlobalVariable>(scopes[0].vars[top->value])
                        : nullptr;
                    if (!g) {
                        g = new GlobalVariable(M, ty, /*isConstant=*/false,
                            GlobalValue::InternalLinkage, Constant::getNullValue(ty),
                            "flux." + top->value);
                        scopes[0].vars[top->value] = g;
                        scopes[0].var_types[top->value] = ty;
                        if (needs_src(qualify_src(top->extra, realm_prefix_of(top->value)))) scopes[0].var_src[top->value] =
                            qualify_src(top->extra, realm_prefix_of(top->value));
                    }
                    if (!top->children.empty() && top->children[0]) {
                        Value* v = gen_expr(*top->children[0]);
                        B.CreateStore(coerce_value(deep_clone_value(
                            coerce_value(v, g->getValueType()), top->extra),
                            g->getValueType()), g);
                    }
                    break;
                }

                case NodeKind::PulseDecl:
                case NodeKind::AsyncPulseDecl: {
                    // Restore implicit_main insertion point after each pulse
                    BasicBlock* saved_bb = nullptr;
                    if (implicit_main && B.GetInsertBlock()) {
                        saved_bb = B.GetInsertBlock();
                    }
                    gen_pulse(*top);
                    if (saved_bb) B.SetInsertPoint(saved_bb);
                    break;
                }

                case NodeKind::ImplDecl: {
                    for (auto& method : top->children) {
                        if (!method || method->value.empty() ||
                            (method->kind != NodeKind::MethodDecl && method->kind != NodeKind::PulseDecl &&
                             method->kind != NodeKind::AsyncPulseDecl)) continue;
                        // Emit as free function: ForgeType__method_name(self, ...)
                        ASTNode synthetic = *method;
                        synthetic.value = top->extra + "__" + method->value;
                        BasicBlock* saved = implicit_main ? B.GetInsertBlock() : nullptr;
                        gen_pulse(synthetic, top->extra);
                        if (saved) B.SetInsertPoint(saved);
                    }
                    break;
                }

                case NodeKind::AbsorbStmt: {
                    if (implicit_main) gen_stmt(*top, implicit_main);
                    break;
                }

                default: {
                    // All other top-level stmts → implicit main
                    if (implicit_main) gen_stmt(*top, implicit_main);
                    break;
                }
            }
        }

        // Close implicit main
        if (implicit_main) {
            pop_scope();
            if (!xp_has_terminator(B.GetInsertBlock())) {
                emit_owned_releases();
                B.CreateRet(B.getInt32(0));
            }
            owned_active_ = false;
            cur_owned_.clear();
        }
    }

#endif // ENABLE_LLVM
