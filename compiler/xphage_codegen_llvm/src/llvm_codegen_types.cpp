// xphage_codegen_llvm — ASTCodegen methods (split from llvm_backend.cpp, structural refactor 2026-12-22)
#include "llvm_detail.hpp"

#ifdef ENABLE_LLVM

    void ASTCodegen::mark_temp_transferred(Value* v) {
        if (!v) return;
        for (auto& scope : temp_scopes_)
            for (auto& t : scope)
                if (t.v == v) t.transferred = true;
    }

    void ASTCodegen::mark_temp_transferred_node(const ASTNode* node) {
        if (!node) return;
        for (auto& scope : temp_scopes_)
            for (auto& t : scope)
                if (t.node == node) t.transferred = true;
    }

    void ASTCodegen::push_temp_scope() { temp_scopes_.emplace_back(); }

    void ASTCodegen::pop_temp_scope() {
        if (temp_scopes_.empty()) return;
        std::vector<TempValue> temps = std::move(temp_scopes_.back());
        temp_scopes_.pop_back();
        bool any = false;
        for (auto& t : temps) if (!t.transferred) any = true;
        if (!any) return;
        BasicBlock* bb = B.GetInsertBlock();
        if (!bb) return;
        // Destroy before a terminator (return/break) already
        // emitted by the statement; otherwise at the insert
        // point. A destroy may itself branch (conditional
        // element destruction), so the terminator is lifted out
        // and re-emitted after the destroys in whatever merge
        // block they end in — inserting branching destroys
        // before a live terminator would leave two terminators
        // in the original block (malformed IR; LLVM 23 codegen
        // segfaulted on it where LLVM 18 only complained).
        // LLVM 23: getTerminator() on an unterminated block is
        // UB/assert (see xp_has_terminator); guard it. This was
        // the Windows LLVM 23 segfault: pop_temp_scope runs at
        // unterminated insert points (probe/if merge blocks).
        Instruction* term = xp_has_terminator(bb) ? bb->getTerminator() : nullptr;
        Instruction* cloned = nullptr;
        if (term) {
            cloned = term->clone();
            term->eraseFromParent();
            B.SetInsertPoint(bb);
        }
        for (size_t i = temps.size(); i-- > 0;) {
            if (temps[i].transferred) continue;
            destroy_value(temps[i].v, temps[i].src);
        }
        if (cloned) B.Insert(cloned);
    }

    void ASTCodegen::emit_capsule_exit_one(bool pop_state, int level) {
        if (!capsule_owned_.empty()) {
            size_t idx = level >= 0 ? (size_t)level
                                    : capsule_owned_.size() - 1;
            if (idx < capsule_owned_.size()) {
                auto pre = capsule_owned_[idx];
                if (pop_state) capsule_owned_.pop_back();
                std::vector<OwnedSlot> keep;
                for (auto& o : cur_owned_) {
                    if (pre.count(o.slot)) { keep.push_back(o); continue; }
                    if (xphage::fntype::is_fn_type(o.src))
                        destroy_value(B.CreateLoad(o.ty, o.slot), o.src);
                    B.CreateStore(Constant::getNullValue(o.ty), o.slot);
                }
                if (pop_state) cur_owned_ = std::move(keep);
            }
        }
        B.CreateCall(xprt("xprt_capsule_exit", B.getVoidTy(), {}));
    }

    // Crossing exits (break/continue/return/`?`) are alternative
    // paths to the block-end exit still to be generated: emit
    // the nulling + exit call without mutating compile-time
    // owned state.
    void ASTCodegen::emit_capsule_exits(int to_depth) {
        for (int d = capsule_depth_; d > to_depth; d--)
            emit_capsule_exit_one(false, d - 1);
    }

    // Inline every finally copy an exit crosses, innermost
    // first, interleaved with the capsule exits it crosses in
    // the same order — the LLVM analogue of the IR builder's
    // lower_finally_exits. `min_loop_depth` selects the crossed
    // blocks (0 for return/`?`, loop_stack.size() for break/
    // continue); `capsule_target` is the depth the exit lands
    // at. Each copy is generated with the scope snapshot taken
    // at vortex entry. Compile-time state is restored after:
    // the exit is one alternative path among several.
    void ASTCodegen::emit_finally_exits(Function* fn,
                                        size_t min_loop_depth,
                                        int capsule_target) {
        int capsule_here = capsule_depth_;
        auto emit_capsules_to = [&](int to_depth) {
            if (capsule_here <= to_depth) return;
            int saved = capsule_depth_;
            capsule_depth_ = capsule_here;
            emit_capsule_exits(to_depth);
            capsule_depth_ = saved;
            capsule_here = to_depth;
        };
        std::vector<FinallyCtx> crossed;
        for (auto& ctx : finally_stack_)
            if (ctx.loop_depth >= min_loop_depth) crossed.push_back(ctx);
        for (auto it = crossed.rbegin(); it != crossed.rend(); ++it) {
            emit_capsules_to(std::max(it->capsule_depth, capsule_target));
            auto saved_scopes = scopes;
            auto saved_finally = finally_stack_;
            int saved_capsule_depth = capsule_depth_;
            scopes = it->scopes;
            // Transfers inside the copy belong to the copy; sema
            // (XP2079) rejected any that would escape it.
            finally_stack_.clear();
            capsule_depth_ = it->capsule_depth;
            gen_block(*it->block, fn);
            scopes = std::move(saved_scopes);
            finally_stack_ = std::move(saved_finally);
            capsule_depth_ = saved_capsule_depth;
        }
        emit_capsules_to(capsule_target);
    }

    // The value type a `ref T` / `mut_ref T` parameter aliases, or
    // nullptr when the type string is not a by-reference parameter.
    // Every T qualifies -- forge, enum, tuple, closure, Vec/Map/Set
    // and str handles, and scalars. (This used to cover forges
    // only, on the theory that handles "already share through
    // their pointer" and scalars were by value; both were silent
    // wrong answers: `mut_ref int`/`mut_ref str` mutations never
    // reached the caller, and reassigning a `mut_ref Vec` binding
    // was lost the same way.)
    Type* ASTCodegen::byref_forge_struct(const std::string& t, bool* is_mut) {
        std::string inner;
        bool mut = false;
        if (t.compare(0, 8, "mut_ref ") == 0)      { inner = t.substr(8); mut = true; }
        else if (t.compare(0, 4, "ref ") == 0)     { inner = t.substr(4); }
        else return nullptr;
        if (inner.empty() || inner == "void") return nullptr;
        if (is_mut) *is_mut = mut;
        return xp_type(inner);
    }

    // The LLVM parameter type for a declared parameter type string:
    // `ptr` for a by-reference forge parameter, the value type otherwise.
    Type* ASTCodegen::param_llvm_type(const std::string& t) {
        if (byref_forge_struct(t)) return opaque_ptr();
        return xp_type(t);
    }

    // Record a function's by-reference parameter layout (aligned with
    // its LLVM parameter list) for call sites to consult.
    void ASTCodegen::record_byref(const std::string& fname,
                      const std::vector<std::string>& ptypes,
                      bool self_first) {
        std::vector<Type*> v;
        std::vector<std::string> srcs;
        if (self_first) { v.push_back(nullptr); srcs.push_back(""); }
        for (auto& t : ptypes) { v.push_back(byref_forge_struct(t)); srcs.push_back(t); }
        fn_byref_params_[fname] = std::move(v);
        fn_param_src_[fname] = std::move(srcs);
    }

    Type* ASTCodegen::byref_struct_at(Function* fn, size_t idx) {
        if (!fn) return nullptr;
        auto it = fn_byref_params_.find(fn->getName().str());
        if (it == fn_byref_params_.end() || idx >= it->second.size()) return nullptr;
        return it->second[idx];
    }

    // Copy every live `mut_ref` forge parameter back to its caller
    // before a return. Must be emitted at the builder's current
    // insertion point, in the current function.
    void ASTCodegen::emit_copy_outs() {
        for (auto& co : cur_copyouts_)
            B.CreateStore(B.CreateLoad(co.ty, co.local, "byref.out"), co.incoming);
    }

    // The address to pass for a by-reference forge argument: the
    // argument place's own storage when it is addressable, a fresh
    // temporary holding the value otherwise (spawn already yields the
    // address of its fresh alloca, which is used directly).
    Value* ASTCodegen::gen_byref_arg(const ASTNode& e, Type* sty) {
        if (e.kind == NodeKind::Identifier || e.kind == NodeKind::MemberExpr) {
            Place p = gen_place(e);
            if (p.addr && p.ty == sty) return p.addr;
        }
        Value* v = gen_expr(e);
        // A spawn/call-result forge already yields the address of
        // its storage. A handle value (str/Vec/Map/Set) is itself
        // a pointer, but the by-reference ABI wants the address
        // OF the handle, so it still needs the temporary below.
        if (v->getType()->isPointerTy() && !sty->isPointerTy()) return v;
        if (v->getType() != sty)
            throw std::runtime_error("argument for a `ref`/`mut_ref` parameter "
                                     "does not evaluate to the parameter type");
        Value* tmp = entry_alloca(sty, "byref.arg");
        B.CreateStore(v, tmp);
        return tmp;
    }

    std::string ASTCodegen::forge_name_of(Type* t) {
        if (auto* st = dyn_cast<StructType>(t)) {
            if (st->hasName()) {
                llvm::StringRef sn = st->getName();
                if (sn.starts_with("forge.")) return sn.substr(6).str();
            }
        }
        return "";
    }

    // Resolves an lvalue expression — `x`, `self`, `a.b`, `self.items.c` —
    // to the address of the storage it names. This one routine is what
    // field reads, field assignment and method-call receivers all share,
    // so a receiver such as `b.items` or `self.inner` addresses the REAL
    // object (never a copy). Returns an empty Place when the expression is
    // not an addressable forge place.
    ASTCodegen::Place ASTCodegen::gen_place(const ASTNode& n) {
        Place p;
        if (n.kind == NodeKind::Identifier || n.kind == NodeKind::PathExpr) {
            // PathExpr: a realm-qualified global place
            // (Geo::bag.label, Geo::bag.n = ...) names the same
            // storage an Identifier would inside the realm.
            Value* slot = lookup(n.value);
            if (!slot) return p;
            auto sit = self_forge_.find(n.value);
            if (sit != self_forge_.end()) {
                p.addr  = B.CreateLoad(opaque_ptr(), slot, n.value + ".ptr");
                p.forge = sit->second;
                auto ft = forge_types.find(p.forge);
                p.ty = ft != forge_types.end() ? (Type*)ft->second : nullptr;
                return p;
            }
            p.addr  = slot;
            p.ty    = lookup_type(n.value);
            p.forge = forge_name_of(p.ty);
            return p;
        }
        if (n.kind == NodeKind::MemberExpr && !n.children.empty() && n.children[0]) {
            Place base = gen_place(*n.children[0]);
            if (!base.addr) return p;
            // Tuple element place: point.0 / point.1 (the base's source
            // type is the tuple type; its LLVM type is the literal struct).
            if (!n.value.empty() && std::isdigit((unsigned char)n.value[0])) {
                std::string bsrc = static_src_of(*n.children[0]);
                auto elems = tuple_elem_types(bsrc);
                if (!elems.empty() && base.ty && base.ty->isStructTy()) {
                    unsigned idx = (unsigned)std::stoul(n.value);
                    if (idx < elems.size() && idx < base.ty->getStructNumElements()) {
                        p.addr = B.CreateStructGEP(base.ty, base.addr, idx);
                        p.ty = base.ty->getStructElementType(idx);
                        p.forge = forge_name_of(p.ty);
                        return p;
                    }
                }
                return p;
            }
            if (base.forge.empty()) return p;
            auto fit = forge_fields.find(base.forge);
            auto tit = forge_types.find(base.forge);
            if (fit == forge_fields.end() || tit == forge_types.end()) return p;
            for (size_t i = 0; i < fit->second.size(); i++) {
                if (fit->second[i] != n.value) continue;
                p.addr  = B.CreateStructGEP(tit->second, base.addr, (unsigned)i);
                p.ty    = tit->second->getElementType(i);
                p.forge = forge_name_of(p.ty);
                return p;
            }
        }
        return p;
    }

    // Name of the forge an expression evaluates to, resolved WITHOUT emitting
    // any IR — for type inference at a declaration (`atom c = b.rebox(9)`),
    // where the result's type must be known before the initializer is
    // generated. Handles variables, `self`, and field chains.
    // ── Closure / tuple type-string helpers ───────────────────
    bool ASTCodegen::is_fn_src(const std::string& t) {
        return xphage::fntype::is_fn_type(t);
    }

    bool ASTCodegen::is_tuple_src(const std::string& t) {
        std::string b = xphage::fntype::strip_qualifiers(t);
        return b.size() >= 2 && b.front() == '(' && b.back() == ')' &&
               !xphage::fntype::split_top_level(b.substr(1, b.size() - 2)).empty();
    }

    std::vector<std::string> ASTCodegen::tuple_elem_types(const std::string& t) {
        std::string b = xphage::fntype::strip_qualifiers(t);
        if (b.size() < 2 || b.front() != '(' || b.back() != ')') return {};
        return xphage::fntype::split_top_level(b.substr(1, b.size() - 2));
    }

    // Source types worth remembering in var_src: anything whose LLVM
    // type erases information a later use needs.
    bool ASTCodegen::needs_src(const std::string& t) {
        // Raw pointers too: they share LLVM's opaque ptr with str,
        // and == must not become a string content compare.
        return t == "str" || t == "string" ||
               t.compare(0, 5, "*mut ") == 0 ||
               t.compare(0, 7, "*const ") == 0 ||
               is_container_src(t) || is_fn_src(t) || is_tuple_src(t) ||
               forge_types.count(base_type_name(t)) ||
               forge_field_types.count(base_type_name(t)) ||
               enum_types.count(base_type_name(t)) ||
               enum_decls.count(base_type_name(t));
    }

    Type* ASTCodegen::closure_ty() {
        return StructType::get(ctx, {opaque_ptr(), opaque_ptr()});
    }

    bool ASTCodegen::is_closure_ty(Type* t) { return t == closure_ty(); }

    std::string ASTCodegen::static_forge_of(const ASTNode& e) {
        std::string src = static_src_of(e);
        std::string bt = base_type_name(src);
        if (forge_types.count(bt) || forge_field_types.count(bt)) return bt;
        if (e.kind == NodeKind::Identifier) {
            auto sit = self_forge_.find(e.value);
            if (sit != self_forge_.end()) return sit->second;
            if (!lookup(e.value)) return "";
            return forge_name_of(lookup_type(e.value));
        }
        return "";
    }

    // The SOURCE type string an expression evaluates to, derived WITHOUT
    // emitting IR ("" when unknown). Handles variables and forge-field
    // chains (`bag.items`, `w.item.parts`): the field's declared source
    // type comes from forge_field_types. Used to resolve collection
    // method calls whose receiver is a field place rather than a plain
    // variable, and to type their results.
    std::string ASTCodegen::static_src_of(const ASTNode& e) {
        auto attr = [&](const char* k) -> std::string {
            auto it = e.attrs.find(k);
            return it == e.attrs.end() ? std::string() : it->second;
        };
        switch (e.kind) {
            case NodeKind::Identifier: {
                std::string pv = attr("pulse_value");
                if (!pv.empty()) return pv;
                auto sit = self_forge_.find(e.value);
                if (sit != self_forge_.end()) return sit->second;
                return lookup_src(e.value);
            }
            case NodeKind::PathExpr: {
                std::string pv = attr("pulse_value");
                if (!pv.empty()) return pv;
                // Realm::Enum::Variant fieldless construction.
                size_t cc = e.value.rfind("::");
                if (cc != std::string::npos &&
                    enum_types.count(e.value.substr(0, cc)))
                    return e.value.substr(0, cc);
                return lookup_src(e.value);
            }
            case NodeKind::LambdaExpr: return attr("fn_type");
            case NodeKind::StringLit:
            case NodeKind::FStringLit: return "str";
            case NodeKind::BoolLit: return "bool";
            case NodeKind::FloatLit: return attr("ty").empty() ? "float" : attr("ty");
            case NodeKind::IntLit: return attr("ty").empty() ? "int" : attr("ty");
            case NodeKind::CharLit: return "char";
            case NodeKind::SpawnExpr: return resolve_type_name(e.value);
            case NodeKind::CastExpr: return e.extra;
            case NodeKind::PropagateExpr: return propagate_ok_type(e);
            case NodeKind::AwaitExpr:
                return e.children.empty() || !e.children[0] ? "" : static_src_of(*e.children[0]);
            case NodeKind::AssignExpr:
                return e.children.empty() || !e.children[0] ? "" : static_src_of(*e.children[0]);
            case NodeKind::TupleExpr: {
                std::string out = "(";
                for (size_t i = 0; i < e.children.size(); i++) {
                    if (i) out += ", ";
                    std::string cs = e.children[i] ? static_src_of(*e.children[i]) : "";
                    if (cs.empty()) return "";
                    out += cs;
                }
                out += ")";
                return out;
            }
            case NodeKind::MemberExpr: {
                if (e.children.empty() || !e.children[0]) return "";
                // Enum variant value: Handler.None / Geo::Shape.Flat
                if ((e.children[0]->kind == NodeKind::Identifier ||
                     e.children[0]->kind == NodeKind::PathExpr) &&
                    enum_types.count(resolve_type_name(e.children[0]->value)) &&
                    !lookup(e.children[0]->value))
                    return resolve_type_name(e.children[0]->value);
                std::string bsrc = static_src_of(*e.children[0]);
                if (!e.value.empty() && std::isdigit((unsigned char)e.value[0])) {
                    auto elems = tuple_elem_types(bsrc);
                    unsigned idx = (unsigned)std::stoul(e.value);
                    return idx < elems.size() ? elems[idx] : "";
                }
                std::string base = base_type_name(bsrc);
                auto fit = forge_fields.find(base);
                auto tit = forge_field_types.find(base);
                if (fit == forge_fields.end() || tit == forge_field_types.end()) return "";
                for (size_t i = 0; i < fit->second.size() && i < tit->second.size(); i++)
                    if (fit->second[i] == e.value) return tit->second[i];
                return "";
            }
            case NodeKind::IndexExpr: {
                if (e.children.size() != 2 || !e.children[0]) return "";
                return vec_elem_type(static_src_of(*e.children[0]));
            }
            case NodeKind::PipelineExpr: {
                if (e.children.size() < 2 || !e.children[1]) return "";
                const ASTNode& t = *e.children[1];
                std::string tsrc = static_src_of(t);
                std::vector<std::string> ps; std::string r;
                if (xphage::fntype::split_fn_type(tsrc, ps, r)) return r;
                if (t.kind == NodeKind::Identifier || t.kind == NodeKind::PathExpr) {
                    auto it = fn_ret_src_.find(t.value);
                    if (it != fn_ret_src_.end()) return it->second;
                    auto uit = use_aliases.find(t.value);
                    if (uit != use_aliases.end()) {
                        it = fn_ret_src_.find(uit->second);
                        if (it != fn_ret_src_.end()) return it->second;
                    }
                    if (Function* f = lookup_fn(t.value)) {
                        it = fn_ret_src_.find(f->getName().str());
                        if (it != fn_ret_src_.end()) return it->second;
                    }
                }
                return "";
            }
            case NodeKind::CallExpr: {
                if (e.children.empty() || !e.children[0]) return "";
                const ASTNode& c = *e.children[0];
                if (c.kind == NodeKind::MemberExpr && !c.children.empty() && c.children[0] &&
                    (c.children[0]->kind == NodeKind::Identifier ||
                     c.children[0]->kind == NodeKind::PathExpr) &&
                    enum_types.count(resolve_type_name(c.children[0]->value)) &&
                    !lookup(c.children[0]->value))
                    return resolve_type_name(c.children[0]->value);
                // Realm::Enum::Variant(args...) path construction.
                if (c.kind == NodeKind::PathExpr) {
                    size_t cc = c.value.rfind("::");
                    if (cc != std::string::npos &&
                        enum_types.count(c.value.substr(0, cc)))
                        return c.value.substr(0, cc);
                }
                {
                    std::vector<std::string> ps; std::string r;
                    if (xphage::fntype::split_fn_type(static_src_of(c), ps, r)) return r;
                }
                if (c.kind == NodeKind::MemberExpr && !c.children.empty() && c.children[0]) {
                    std::string rsrc = static_src_of(*c.children[0]);
                    if (is_container_src(rsrc)) {
                        std::string cr = coll_method_result_src(rsrc, c.value);
                        if (!cr.empty()) return cr;
                        if (c.value == "len" || c.value == "size" || c.value == "remove") return "int";
                        if (c.value == "has" || c.value == "is_empty" || c.value == "add") return "bool";
                        return "";
                    }
                    if (Function* mf = method_callee_of(e)) {
                        auto it = fn_ret_src_.find(mf->getName().str());
                        if (it != fn_ret_src_.end()) return it->second;
                    }
                    return "";
                }
                if (c.kind == NodeKind::Identifier || c.kind == NodeKind::PathExpr) {
                    auto it = fn_ret_src_.find(c.value);
                    if (it != fn_ret_src_.end()) return it->second;
                    auto uit = use_aliases.find(c.value);
                    if (uit != use_aliases.end()) {
                        it = fn_ret_src_.find(uit->second);
                        if (it != fn_ret_src_.end()) return it->second;
                    }
                    if (Function* f = lookup_fn(c.value)) {
                        it = fn_ret_src_.find(f->getName().str());
                        if (it != fn_ret_src_.end()) return it->second;
                    }
                }
                return "";
            }
            default: return "";
        }
    }

    // The LLVM type an expression evaluates to, derived WITHOUT emitting IR
    // (nullptr when it cannot be determined). Used to size the slot of an
    // un-annotated `atom x = <expr>` before the initializer is generated:
    // the old rule was a growing list of recognised initializer shapes with
    // an `i64` fallback, so any other shape — `"pe" + "ar"`, `a * 1.5`,
    // `p.name`, `obj.len()` — silently got an integer slot and the first
    // use of it was ill-typed IR (or, worse, a wrong value).
    Type* ASTCodegen::static_type_of(const ASTNode& e) {
        {
            std::string src = static_src_of(e);
            if (is_fn_src(src) || is_tuple_src(src)) return xp_type(src);
            if (e.kind != NodeKind::Identifier &&
                (forge_types.count(base_type_name(src)) || enum_types.count(base_type_name(src))))
                return xp_type(src);
        }
        switch (e.kind) {
            case NodeKind::IntLit:     return B.getInt64Ty();
            case NodeKind::FloatLit:   return B.getDoubleTy();
            case NodeKind::BoolLit:    return B.getInt1Ty();
            case NodeKind::StringLit:
            case NodeKind::FStringLit: return xp_type("str");
            case NodeKind::Identifier: {
                auto pv = e.attrs.find("pulse_value");
                if (pv != e.attrs.end() && is_fn_src(pv->second)) return closure_ty();
                auto sit = self_forge_.find(e.value);
                if (sit != self_forge_.end() && forge_types.count(sit->second))
                    return forge_types.at(sit->second);
                if (self_forge_.count(e.value)) return opaque_ptr();
                if (!lookup(e.value)) return nullptr;
                return lookup_type(e.value);
            }
            case NodeKind::UnaryOp:
                if (e.value == "!" || e.value == "not") return B.getInt1Ty();
                if (!e.children.empty() && e.children[0]) return static_type_of(*e.children[0]);
                return nullptr;
            case NodeKind::PathExpr: {
                auto pv = e.attrs.find("pulse_value");
                return pv != e.attrs.end() && is_fn_src(pv->second) ? closure_ty() : nullptr;
            }
            case NodeKind::LambdaExpr: {
                auto ft = e.attrs.find("fn_type");
                return ft != e.attrs.end() && is_fn_src(ft->second) ? closure_ty() : nullptr;
            }
            case NodeKind::TupleExpr: {
                std::vector<Type*> ets;
                for (auto& c : e.children) {
                    Type* t = c ? static_type_of(*c) : nullptr;
                    if (!t) return nullptr;
                    ets.push_back(t);
                }
                return StructType::get(ctx, ets);
            }
            case NodeKind::SpawnExpr:
                return e.value.empty() ? nullptr : xp_type(e.value);
            case NodeKind::CastExpr:
                return e.extra.empty() ? nullptr : xp_type(e.extra);
            case NodeKind::PropagateExpr: {
                std::string ok = propagate_ok_type(e);
                return ok.empty() ? nullptr : xp_type(ok);
            }
            case NodeKind::BinaryOp: {
                const std::string& op = e.value;
                if (op == "&&" || op == "||" || op == "and" || op == "or" || op == "==" || op == "!=" ||
                    op == "<" || op == "<=" || op == ">" || op == ">=") return B.getInt1Ty();
                if (e.children.size() < 2 || !e.children[0] || !e.children[1]) return nullptr;
                Type* l = static_type_of(*e.children[0]);
                Type* r = static_type_of(*e.children[1]);
                if ((l && l->isDoubleTy()) || (r && r->isDoubleTy())) return B.getDoubleTy();
                if (op == "+" && ((l && l->isPointerTy()) || (r && r->isPointerTy())))
                    return xp_type("str");
                Type* t = l ? l : r;
                if (t && t->isIntegerTy(1)) return B.getInt64Ty();   // bool in arithmetic
                return t;
            }
            case NodeKind::CallExpr: {
                if (e.children.empty() || !e.children[0]) return nullptr;
                const ASTNode& c = *e.children[0];
                {
                    std::vector<std::string> ps; std::string r;
                    if (xphage::fntype::split_fn_type(static_src_of(c), ps, r))
                        return r.empty() || r == "void" ? Type::getVoidTy(ctx) : xp_type(r);
                }
                if ((c.kind == NodeKind::Identifier && !lookup(c.value)) ||
                    c.kind == NodeKind::PathExpr) {
                    Function* f = lookup_fn(c.value);
                    if (!f) f = M.getFunction(c.value);
                    if (f && !f->getReturnType()->isVoidTy()) return f->getReturnType();
                    return nullptr;
                }
                // A Vec<T> method call (`v.get(i)`, `v.len()`): the callee
                // is a MemberExpr, not a forge method, so method_callee_of
                // below returns nullptr and the caller defaulted the new
                // variable's alloca to i64 -- after which the store of a
                // `Vec<float>` element silently converted 2.0 to the
                // integer 2 (the value only looked right when a later
                // coercion, e.g. a declared float return type, converted
                // it back; an enum payload stored the raw integer bits).
                // Caught by the math module's stat_min/stat_max on LLVM.
                if (c.kind == NodeKind::MemberExpr && !c.children.empty() && c.children[0]) {
                    std::string rsrc = static_src_of(*c.children[0]);
                    std::string elem = vec_elem_type(rsrc);
                    if (!elem.empty()) {
                        if (c.value == "get" || c.value == "at" || c.value == "pop" ||
                            c.value == "remove_at" || c.value == "set")
                            return xp_type(elem);
                        if (c.value == "len" || c.value == "size") return B.getInt64Ty();
                        if (c.value == "is_empty") return B.getInt1Ty();
                    }
                    if (auto kv = map_kv_type(rsrc); !kv.first.empty()) {
                        if (c.value == "get" || c.value == "get_or" || c.value == "set")
                            return xp_type(kv.second);
                        if (c.value == "has" || c.value == "is_empty") return B.getInt1Ty();
                        if (c.value == "len" || c.value == "size" || c.value == "remove")
                            return B.getInt64Ty();
                        if (c.value == "keys" || c.value == "values") return opaque_ptr();
                    }
                    if (std::string se = set_elem_type(rsrc); !se.empty()) {
                        if (c.value == "add" || c.value == "has" || c.value == "is_empty")
                            return B.getInt1Ty();
                        if (c.value == "len" || c.value == "size" || c.value == "remove")
                            return B.getInt64Ty();
                        if (c.value == "to_vec") return opaque_ptr();
                    }
                }
                if (Function* mf = method_callee_of(e))
                    if (!mf->getReturnType()->isVoidTy()) return mf->getReturnType();
                return nullptr;
            }
            case NodeKind::IndexExpr: {
                // `v[i]` is `v.get(i)`: the element type, so a variable
                // bound from an index expression gets the right alloca
                // type (same reasoning as the Vec method-call case in
                // CallExpr above).
                if (e.children.size() != 2 || !e.children[0]) return nullptr;
                std::string elem = vec_elem_type(static_src_of(*e.children[0]));
                if (elem.empty()) return nullptr;
                return xp_type(elem);
            }
            case NodeKind::MemberExpr: {
                {
                    std::string msrc = static_src_of(e);
                    if (!msrc.empty()) return xp_type(msrc);
                }
                if (e.children.empty() || !e.children[0]) return nullptr;
                std::string base = static_forge_of(*e.children[0]);
                if (base.empty()) return nullptr;
                auto fit = forge_fields.find(base);
                auto tit = forge_types.find(base);
                if (fit == forge_fields.end() || tit == forge_types.end()) return nullptr;
                for (size_t i = 0; i < fit->second.size(); i++)
                    if (fit->second[i] == e.value) return tit->second->getElementType(i);
                return nullptr;
            }
            default: return nullptr;
        }
    }

    // The Function an `obj.method(...)` call resolves to, or null.
    Function* ASTCodegen::method_callee_of(const ASTNode& call) {
        if (call.kind != NodeKind::CallExpr || call.children.empty() || !call.children[0] ||
            call.children[0]->kind != NodeKind::MemberExpr ||
            call.children[0]->children.empty() || !call.children[0]->children[0]) return nullptr;
        const ASTNode& c = *call.children[0];
        std::string recv = static_forge_of(*c.children[0]);
        if (recv.empty()) return nullptr;
        std::string nm = recv + "__" + c.value;
        if (Function* f = lookup_fn(nm)) return f;
        return M.getFunction(nm);
    }

    // Value coercions shared by call arguments, field stores and defaults:
    // spawn/enum construction return a POINTER to a fresh alloca holding
    // the struct; a struct slot wants the struct VALUE, so load through
    // it. Numeric values convert to the expected width. Else unchanged.
    Value* ASTCodegen::coerce_value(Value* v, Type* want) {
        if (!v || !want) return v;
        Type* have = v->getType();
        if (have == want) return v;
        if (want->isStructTy() && have->isPointerTy()) return B.CreateLoad(want, v);
        if (want->isPointerTy() && have->isIntegerTy(64)) return B.CreateIntToPtr(v, want);
        if (want->isIntegerTy(64) && have->isPointerTy()) return B.CreatePtrToInt(v, want);
        if (want->isIntegerTy() && have->isIntegerTy()) return B.CreateIntCast(v, want, true);
        if (want->isFloatingPointTy() && have->isIntegerTy()) return B.CreateSIToFP(v, want);
        if (want->isIntegerTy() && have->isFloatingPointTy()) return B.CreateFPToSI(v, want);
        if (want->isFloatingPointTy() && have->isFloatingPointTy())
            return have->getPrimitiveSizeInBits() < want->getPrimitiveSizeInBits()
                       ? B.CreateFPExt(v, want) : B.CreateFPTrunc(v, want);
        return v;
    }

    ASTCodegen::ASTCodegen(LLVMContext& c, Module& m)
        : ctx(c), B(c), M(m) {
        scopes.push_back({});
    }

    // ── Type helpers ──────────────────────────────────────────
    // Resolve a bare type name written inside a realm to the
    // realm-qualified declaration (`Shape` inside
    // `Geometry::area` -> `Geometry::Shape`); two realms may
    // declare same-named types, so the enclosing pulse's realm
    // wins, then a unique suffix match.
    std::string ASTCodegen::resolve_type_name(const std::string& t) {
        if (forge_types.count(t) || enum_types.count(t) ||
            enum_decls.count(t) || forge_decls.count(t)) return t;
        if (t.find("::") != std::string::npos) return t;
        auto known = [&](const std::string& q) {
            return forge_types.count(q) || enum_types.count(q) ||
                   enum_decls.count(q) || forge_decls.count(q);
        };
        std::string cur = cur_fn_name_;
        for (size_t cc = cur.rfind("::"); cc != std::string::npos;
             cc = cur.rfind("::", cc - 1)) {
            std::string cand = cur.substr(0, cc + 2) + t;
            if (known(cand)) return cand;
            if (cc == 0) break;
        }
        std::string found;
        auto scan = [&](const auto& m) {
            for (auto& kv : m) {
                const std::string& k = kv.first;
                if (k.size() > t.size() + 2 &&
                    k.compare(k.size() - t.size(), t.size(), t) == 0 &&
                    k.compare(k.size() - t.size() - 2, 2, "::") == 0) {
                    if (!found.empty() && found != k) { found = ""; return false; }
                    found = k;
                }
            }
            return true;
        };
        if (scan(forge_types) && scan(enum_types) &&
            scan(enum_decls) && scan(forge_decls) && !found.empty())
            return found;
        return t;
    }

    // Qualify bare realm-sibling type names inside a type string
    // against an explicit realm prefix: Vec<Bag> in Geo becomes
    // Vec<Geo::Bag>. Source-type strings (var_src, field types,
    // return types) must carry the qualified name, or member /
    // method resolution looks up a top-level Bag that does not
    // exist. Already-qualified and non-sibling names pass through.
    std::string ASTCodegen::qualify_src(const std::string& t,
                            const std::string& prefix) {
        if (prefix.empty() || t.empty()) return t;
        auto known = [&](const std::string& q) {
            return forge_types.count(q) || enum_types.count(q) ||
                   enum_decls.count(q) || forge_decls.count(q);
        };
        std::string out;
        size_t i = 0;
        while (i < t.size()) {
            if (!(std::isalnum((unsigned char)t[i]) || t[i] == '_')) {
                out += t[i++]; continue;
            }
            size_t j = i;
            while (j < t.size() &&
                   (std::isalnum((unsigned char)t[j]) || t[j] == '_')) j++;
            std::string w = t.substr(i, j - i);
            bool qualified_already =
                out.size() >= 2 && out.compare(out.size() - 2, 2, "::") == 0;
            if (!qualified_already && known(prefix + "::" + w))
                out += prefix + "::" + w;
            else
                out += w;
            i = j;
        }
        return out;
    }

    // Qualify against the enclosing function's realm, innermost
    // outward (a method Geo::Bag::sum resolves Geo siblings).
    std::string ASTCodegen::qualify_src_here(const std::string& t) {
        std::string cur = cur_fn_name_;
        for (size_t cc = cur.rfind("::"); cc != std::string::npos;
             cc = cur.rfind("::", cc - 1)) {
            std::string q = qualify_src(t, cur.substr(0, cc));
            if (q != t) return q;
            if (cc == 0) break;
        }
        return t;
    }

    std::string ASTCodegen::realm_prefix_of(const std::string& qualified) {
        size_t cc = qualified.rfind("::");
        return cc == std::string::npos ? std::string()
                                       : qualified.substr(0, cc);
    }

    Type* ASTCodegen::xp_type(const std::string& t_in) {
        std::string t = xphage::fntype::strip_qualifiers(t_in);
        // Closure: fat pointer {fn, env}.
        if (is_fn_src(t)) return closure_ty();
        // Tuple: literal struct of element types.
        if (is_tuple_src(t)) {
            std::vector<Type*> ets;
            for (auto& e : tuple_elem_types(t)) ets.push_back(xp_type(e));
            return StructType::get(ctx, ets);
        }
        // Sized numeric types: exact LLVM widths. LLVM integers carry no
        // signedness — it comes from the AST's `ty`/`opty` annotations (see
        // numeric_types.hpp) and selects sdiv/udiv, icmp slt/ult, ashr/lshr...
        if (t == "char")                                   return B.getInt32Ty();   // a Unicode scalar value
        if (t == "i8"  || t == "u8")                       return B.getInt8Ty();
        if (t == "i16" || t == "u16")                      return B.getInt16Ty();
        if (t == "i32" || t == "u32")                      return B.getInt32Ty();
        if (t == "isize" || t == "u64" || t == "usize")    return B.getInt64Ty();
        if (t == "f32")                                    return B.getFloatTy();
        if (t == "int"  || t == "long long" || t.empty()) return B.getInt64Ty();
        if (t == "float"|| t == "double")                  return B.getDoubleTy();
        if (t == "bool")                                   return B.getInt1Ty();
        if (t == "str")                                    return xpstr_ptr_ty();
        if (t == "void")                                   return B.getVoidTy();
        // Raw pointer (FFI): *mut T / *const T → opaque pointer.
        // LLVM's opaque-pointer model means the pointee type doesn't
        // need to be resolved here — any pointer is just `ptr`.
        if (t.size() > 1 && t[0] == '*')                    return opaque_ptr();
        {
            std::string rt = resolve_type_name(t);
            if (forge_types.count(rt))                     return forge_types.at(rt);
            if (enum_types.count(rt))                      return enum_types.at(rt).type;
        }
        if (!vec_elem_type(t).empty())                     return opaque_ptr();
        // Map<K, V> / Set<T> are runtime handles (XpHMap/XpHSet),
        // like Vec: one opaque pointer, element types tracked
        // through source type strings (var_src), not the LLVM type.
        if (!map_kv_type(t).first.empty())                 return opaque_ptr();
        if (!set_elem_type(t).empty())                     return opaque_ptr();
        // Ownership qualifiers fold into the type string ("mut_ref Vec<int>").
        if (t.compare(0, 8, "mut_ref ") == 0)              return xp_type(t.substr(8));
        if (t.compare(0, 4, "ref ") == 0)                  return xp_type(t.substr(4));
        if (t.compare(0, 4, "own ") == 0)                  return xp_type(t.substr(4));
        // A mangled generic specialization ("Option__int") that reached
        // here unregistered would otherwise silently become an i64 and
        // miscompile. Every legitimate one is registered in Pass 1, so
        // this can only mean the monomorphizer emitted a use without its
        // declaration — surface that instead of computing garbage.
        if (t.find("__") != std::string::npos && !t.empty() && std::isupper((unsigned char)t[0]))
            throw std::runtime_error("unresolved specialized type '" + t +
                                     "' (declaration missing from the program)");
        return B.getInt64Ty(); // default
    }

    // XpStr* is an opaque ptr in LLVM 17+, i8* before
    Type* ASTCodegen::xpstr_ptr_ty() {
#if LLVM_VERSION_MAJOR >= 17
        return PointerType::getUnqual(ctx);
#else
        return PointerType::getUnqual(Type::getInt8Ty(ctx));
#endif
    }

    Type* ASTCodegen::opaque_ptr() {
#if LLVM_VERSION_MAJOR >= 17
        return PointerType::getUnqual(ctx);
#else
        return PointerType::getUnqual(Type::getInt8Ty(ctx));
#endif
    }

    // ── Scope helpers ─────────────────────────────────────────
    void ASTCodegen::push_scope() { scopes.push_back({}); }

    void ASTCodegen::pop_scope() { scopes.pop_back(); }

    // Bare global reference inside a realm pulse/method resolves
    // to that realm's own const/flux/atom (Geo::LIMIT), not the
    // first same-named global in another realm. An inner-scope
    // local/parameter of the same name shadows it.
    std::string ASTCodegen::resolve_var_name(const std::string& name) {
        if (name.find("::") != std::string::npos || scopes.empty())
            return name;
        for (int i = (int)scopes.size() - 1; i >= 1; i--)
            if (scopes[i].vars.count(name)) return name;
        std::string cur = cur_fn_name_;
        for (size_t cc = cur.rfind("::"); cc != std::string::npos;
             cc = cur.rfind("::", cc - 1)) {
            std::string cand = cur.substr(0, cc + 2) + name;
            if (scopes[0].vars.count(cand)) return cand;
            if (cc == 0) break;
        }
        return name;
    }

    Value* ASTCodegen::lookup(const std::string& name_in) {
        std::string name = resolve_var_name(name_in);
        for (int i = (int)scopes.size()-1; i >= 0; i--) {
            auto it = scopes[i].vars.find(name);
            if (it != scopes[i].vars.end()) return it->second;
        }
        return nullptr;
    }

    Type* ASTCodegen::lookup_type(const std::string& name_in) {
        std::string name = resolve_var_name(name_in);
        for (int i = (int)scopes.size()-1; i >= 0; i--) {
            auto it = scopes[i].var_types.find(name);
            if (it != scopes[i].var_types.end()) return it->second;
        }
        return B.getInt64Ty();
    }

    Function* ASTCodegen::lookup_fn(const std::string& name) {
        for (int i = (int)scopes.size()-1; i >= 0; i--) {
            auto it = scopes[i].fns.find(name);
            if (it != scopes[i].fns.end()) return it->second;
        }
        if (auto* f = M.getFunction(name)) return f;
        // Unqualified call inside a realm resolves to that
        // realm's member pulse (`make(...)` inside `Geo::via`
        // -> `Geo::make`), even when another realm declares a
        // same-named pulse.
        if (name.find("::") == std::string::npos) {
            std::string cur = cur_fn_name_;
            for (size_t cc = cur.rfind("::"); cc != std::string::npos;
                 cc = cur.rfind("::", cc - 1)) {
                std::string cand = cur.substr(0, cc + 2) + name;
                for (int i = (int)scopes.size()-1; i >= 0; i--) {
                    auto it = scopes[i].fns.find(cand);
                    if (it != scopes[i].fns.end()) return it->second;
                }
                if (auto* f = M.getFunction(cand)) return f;
                if (cc == 0) break;
            }
        }
        // Renamed pulses (`abs` -> xp_abs) live under their symbol
        // name in the module; the registry above normally finds
        // them first, this is the fallback for a missed entry.
        if (auto* f = M.getFunction(pulse_symbol_name(name))) return f;
        return nullptr;
    }

    void ASTCodegen::def_var(const std::string& n, Value* v, Type* t) {
        scopes.back().vars[n] = v;
        scopes.back().var_types[n] = t;
    }

    // Allocas belong in the function's entry block. An alloca emitted at
    // the point of declaration executes every time control reaches it, so
    // a declaration inside a loop body reserved NEW stack on every
    // iteration and a long loop overflowed the stack (segfault after
    // ~200k iterations of a loop declaring one variable; found via
    // core's checked_pow_int(1, 1000000)). Hoisting the alloca reuses one
    // slot per declaration -- the same frame layout the C++ backends get
    // from block scope -- while stores/loads stay at the use sites.
    Value* ASTCodegen::entry_alloca(Type* ty, const std::string& name) {
        BasicBlock* cur = B.GetInsertBlock();
        if (!cur) return B.CreateAlloca(ty, nullptr, name);
        Function* fn = cur->getParent();
        if (!fn) return B.CreateAlloca(ty, nullptr, name);
        BasicBlock& entry = fn->getEntryBlock();
        IRBuilder<>::InsertPoint saved = B.saveIP();
        auto it = entry.begin();
        while (it != entry.end() && isa<AllocaInst>(&*it)) ++it;
        if (it == entry.end()) B.SetInsertPoint(&entry);
        else B.SetInsertPoint(&entry, it);
        Value* a = B.CreateAlloca(ty, nullptr, name);
        B.restoreIP(saved);
        return a;
    }

    void ASTCodegen::def_var_src(const std::string& n, const std::string& src) {
        scopes.back().var_src[n] = qualify_src_here(src);
    }

    std::string ASTCodegen::lookup_src(const std::string& n_in) {
        std::string n = resolve_var_name(n_in);
        for (int i = (int)scopes.size()-1; i >= 0; i--) {
            // A name defined in an inner scope WITHOUT a recorded source
            // type must not inherit an outer variable's, so stop at the
            // first scope that defines the variable at all.
            if (scopes[i].vars.count(n)) {
                auto it = scopes[i].var_src.find(n);
                return it != scopes[i].var_src.end() ? it->second : std::string();
            }
        }
        return std::string();
    }

    // "Vec<int>" -> "int"; empty when `t` is not a Vec<...> type string.
    std::string ASTCodegen::vec_elem_type(std::string t) {
        for (;;) {   // strip ownership qualifiers the parser folds into types
            if (t.compare(0, 4, "own ") == 0)          t = t.substr(4);
            else if (t.compare(0, 4, "ref ") == 0)     t = t.substr(4);
            else if (t.compare(0, 8, "mut_ref ") == 0) t = t.substr(8);
            else break;
        }
        if (t.size() > 5 && t.compare(0, 4, "Vec<") == 0 && t.back() == '>')
            return t.substr(4, t.size() - 5);
        return std::string();
    }

    std::string ASTCodegen::strip_qualifiers(std::string t) {
        for (;;) {
            if (t.compare(0, 4, "own ") == 0)          t = t.substr(4);
            else if (t.compare(0, 4, "ref ") == 0)     t = t.substr(4);
            else if (t.compare(0, 8, "mut_ref ") == 0) t = t.substr(8);
            else break;
        }
        return t;
    }

    std::string ASTCodegen::trim_ws(const std::string& s) {
        size_t a = s.find_first_not_of(" \t");
        if (a == std::string::npos) return std::string();
        size_t b = s.find_last_not_of(" \t");
        return s.substr(a, b - a + 1);
    }

    // Top-level comma split of a container type string's angle-bracket
    // arguments: "Map<str, Vec<int>>" with kw "Map" -> {"str", "Vec<int>"}.
    // Empty when `t` is not a `kw<...>` type string.
    std::vector<std::string> ASTCodegen::container_args(std::string t, const char* kw) {
        t = strip_qualifiers(std::move(t));
        std::string prefix = std::string(kw) + "<";
        if (t.compare(0, prefix.size(), prefix) != 0 || t.empty() || t.back() != '>')
            return {};
        std::string inner = t.substr(prefix.size(), t.size() - prefix.size() - 1);
        // split_top_level ignores the '>' of '->', so
        // Map<pulse(int) -> int, str> splits into the closure key type
        // and str, not at the arrow.
        return xphage::fntype::split_top_level(inner);
    }

    // "Map<str, int>" -> {"str", "int"}; {"", ""} when not a Map type.
    std::pair<std::string, std::string> ASTCodegen::map_kv_type(const std::string& t) {
        auto a = container_args(t, "Map");
        if (a.size() == 2) return {a[0], a[1]};
        return {"", ""};
    }

    // "Set<int>" -> "int"; empty when not a Set type.
    std::string ASTCodegen::set_elem_type(const std::string& t) {
        auto a = container_args(t, "Set");
        if (a.size() == 1) return a[0];
        return std::string();
    }

    // True for Vec<...>/Map<...>/Set<...> source type strings — the
    // container kinds whose element/key/value types the LLVM type
    // erases, so a variable's source type must be remembered.
    bool ASTCodegen::is_container_src(const std::string& t) {
        return !vec_elem_type(t).empty() || !map_kv_type(t).first.empty() ||
               !set_elem_type(t).empty();
    }

    bool ASTCodegen::is_float_key(const std::string& t) {
        return t == "float" || t == "double" || t == "f32" || t == "f64";
    }

    // The source type a collection method call evaluates to, when it is
    // itself a container (the only case a binding needs to remember):
    // Map.keys/values and Set.to_vec produce Vec<...> snapshots.
    std::string ASTCodegen::coll_method_result_src(const std::string& recv_src,
                                              const std::string& method) {
        auto kv = map_kv_type(recv_src);
        if (!kv.first.empty()) {
            if (method == "keys")   return "Vec<" + kv.first + ">";
            if (method == "values") return "Vec<" + kv.second + ">";
            // get/get_or/set return the VALUE type, which is itself a
            // container for Map<K, Vec<V>> (the group_pairs shape):
            // `atom bucket = g.get(k)` must keep "Vec<V>" as its
            // source type or bucket.len() is unrecognised.
            if (method == "get" || method == "get_or" || method == "set")
                return kv.second;
            return std::string();
        }
        std::string se = set_elem_type(recv_src);
        if (!se.empty() && method == "to_vec") return "Vec<" + se + ">";
        std::string ve = vec_elem_type(recv_src);
        if (!ve.empty() && (method == "get" || method == "at" || method == "pop" ||
                            method == "remove_at" || method == "set"))
            return ve;
        return std::string();
    }

    void ASTCodegen::def_fn(const std::string& n, Function* f) {
        scopes.back().fns[n] = f;
    }

    // The LLVM symbol name for an XPhage pulse. Only `abs` differs:
    // the stdlib math pulse `abs(x: float) -> float` emitted as
    // `@abs(double)` shadows libc's `abs(int)` at link time (any
    // runtime/object code calling the C function would bind to the
    // double version), the same collision the C++ backends rename
    // away for macOS libc++. The def_fn registry key stays the
    // XPhage name, so call sites resolve unchanged; an
    // `extern "C"` pulse named abs keeps the real symbol
    // (gen_extern does not come through here).
    std::string ASTCodegen::pulse_symbol_name(const std::string& name) {
        if (name == "abs") return "xp_abs";
        // WASI: wasi-libc's crt1 entry (_start -> __main_void)
        // calls __main_argc_argv(argc, argv), which is what clang
        // renames a C main(int, char**) to for wasm32-wasi. A
        // plain @main(i32, ptr) does not bind there — wasm-ld
        // leaves an undefined-weak stub that traps at startup —
        // so the entry pulse carries the wasi-libc name on
        // wasm*-wasi targets. Calls to main from XPhage code
        // resolve through the registry, not the symbol name.
        if (name == "main") {
            std::string triple = target_triple_str();
            if (triple.find("wasm") != std::string::npos &&
                triple.find("wasi") != std::string::npos)
                return "__main_argc_argv";
        }
        return name;
    }

    // ── xprt function declarations (lazy) ─────────────────────
    FunctionCallee ASTCodegen::xprt(const std::string& name,
                        Type* ret,
                        std::vector<Type*> params,
                        bool variadic) {
        auto it = xprt_cache.find(name);
        if (it != xprt_cache.end()) return it->second;
        auto ft = FunctionType::get(ret, params, variadic);
        auto fc = M.getOrInsertFunction(name, ft);
        xprt_cache[name] = fc;
        return fc;
    }

    // Common xprt shorthands
    FunctionCallee ASTCodegen::xprt_str_new() {
        return xprt("xprt_str_new", xpstr_ptr_ty(), {opaque_ptr()});
    }

    FunctionCallee ASTCodegen::xprt_beam_str() {
        return xprt("xprt_beam_str", B.getVoidTy(), {xpstr_ptr_ty()});
    }

    FunctionCallee ASTCodegen::xprt_beam_int() {
        return xprt("xprt_beam_int", B.getVoidTy(), {B.getInt64Ty()});
    }

    FunctionCallee ASTCodegen::xprt_beam_float() {
        return xprt("xprt_beam_float", B.getVoidTy(), {B.getDoubleTy()});
    }

    FunctionCallee ASTCodegen::xprt_beam_bool() {
        // Runtime ABI is `void xprt_beam_bool(int v)`: a 32-bit int (declared
        // as i1 and called with an i64 — the verifier rejected every
        // `beam <bool expression>`; same fix as xprt_str_from_bool).
        return xprt("xprt_beam_bool", B.getVoidTy(), {B.getInt32Ty()});
    }

    FunctionCallee ASTCodegen::xprt_str_concat() {
        return xprt("xprt_str_concat", xpstr_ptr_ty(),
                    {xpstr_ptr_ty(), xpstr_ptr_ty()});
    }

    // ── XpVec inline fast paths ─────────────────────────────
    // XpVec layout (xprt.h): { void** data; int64 len; int64 cap }.
    // push/get/len are the hot Vec operations; inlining the
    // bounds/capacity check and the slot access avoids a runtime
    // call per element. The slow paths (growth, out-of-range
    // panic with the exact contract message, null Vec) keep the
    // runtime call, so semantics are unchanged.
    Value* ASTCodegen::vec_field(Value* vptr, int64_t off) {
        return B.CreateInBoundsGEP(B.getInt8Ty(), vptr, B.getInt64(off));
    }

    void ASTCodegen::vec_push_inline(Value* vptr, Value* slot_word) {
        Function* curf = B.GetInsertBlock()->getParent();
        BasicBlock* fast_bb = BasicBlock::Create(ctx, "vec_push_fast", curf);
        BasicBlock* slow_bb = BasicBlock::Create(ctx, "vec_push_slow", curf);
        BasicBlock* done_bb = BasicBlock::Create(ctx, "vec_push_done", curf);
        Value* len = B.CreateLoad(B.getInt64Ty(), vec_field(vptr, 8));
        Value* cap = B.CreateLoad(B.getInt64Ty(), vec_field(vptr, 16));
        B.CreateCondBr(B.CreateICmpSLT(len, cap), fast_bb, slow_bb);
        B.SetInsertPoint(fast_bb);
        Value* data = B.CreateLoad(opaque_ptr(), vec_field(vptr, 0));
        B.CreateStore(slot_word,
                      B.CreateInBoundsGEP(B.getInt64Ty(), data, len));
        B.CreateStore(B.CreateAdd(len, B.getInt64(1)), vec_field(vptr, 8));
        B.CreateBr(done_bb);
        B.SetInsertPoint(slow_bb);
        B.CreateCall(xprt("xprt_vec_push_word", B.getVoidTy(),
                          {opaque_ptr(), B.getInt64Ty()}),
                     {vptr, slot_word});
        B.CreateBr(done_bb);
        B.SetInsertPoint(done_bb);
    }

    // Raw element word (matching xprt_vec_get_word's return).
    Value* ASTCodegen::vec_get_inline(Value* vptr, Value* idx,
                          const char* oob_msg) {
        Function* curf = B.GetInsertBlock()->getParent();
        BasicBlock* ok_bb = BasicBlock::Create(ctx, "vec_get_ok", curf);
        BasicBlock* oob_bb = BasicBlock::Create(ctx, "vec_get_oob", curf);
        BasicBlock* chk_bb = BasicBlock::Create(ctx, "vec_get_chk", curf);
        B.CreateCondBr(B.CreateICmpEQ(
                           vptr, Constant::getNullValue(opaque_ptr())),
                       oob_bb, chk_bb);
        B.SetInsertPoint(chk_bb);
        Value* len = B.CreateLoad(B.getInt64Ty(), vec_field(vptr, 8));
        Value* in_range = B.CreateAnd(B.CreateICmpSGE(idx, B.getInt64(0)),
                                      B.CreateICmpSLT(idx, len));
        B.CreateCondBr(in_range, ok_bb, oob_bb);
        B.SetInsertPoint(oob_bb);
        B.CreateCall(xprt("xprt_panic", B.getVoidTy(), {xpstr_ptr_ty()}),
                     {make_str_literal(oob_msg)});
        B.CreateUnreachable();
        B.SetInsertPoint(ok_bb);
        Value* data = B.CreateLoad(opaque_ptr(), vec_field(vptr, 0));
        // Return the raw 8-byte slot word itself (not a pointer):
        // on wasm32 an inttoptr/ptrtoint round-trip would truncate
        // int/float element values to 32 bits.
        return B.CreateLoad(
            B.getInt64Ty(), B.CreateInBoundsGEP(B.getInt64Ty(), data, idx));
    }

    Value* ASTCodegen::vec_len_inline(Value* vptr) {
        Function* curf = B.GetInsertBlock()->getParent();
        BasicBlock* null_bb = BasicBlock::Create(ctx, "vec_len_null", curf);
        BasicBlock* load_bb = BasicBlock::Create(ctx, "vec_len_load", curf);
        BasicBlock* done_bb = BasicBlock::Create(ctx, "vec_len_done", curf);
        B.CreateCondBr(B.CreateICmpEQ(
                           vptr, Constant::getNullValue(opaque_ptr())),
                       null_bb, load_bb);
        B.SetInsertPoint(null_bb);
        B.CreateBr(done_bb);
        B.SetInsertPoint(load_bb);
        Value* len = B.CreateLoad(B.getInt64Ty(), vec_field(vptr, 8));
        B.CreateBr(done_bb);
        B.SetInsertPoint(done_bb);
        PHINode* phi = B.CreatePHI(B.getInt64Ty(), 2);
        phi->addIncoming(B.getInt64(0), null_bb);
        phi->addIncoming(len, load_bb);
        return phi;
    }

    FunctionCallee ASTCodegen::xprt_str_from_int() {
        return xprt("xprt_str_from_int", xpstr_ptr_ty(), {B.getInt64Ty()});
    }

    FunctionCallee ASTCodegen::xprt_str_from_float() {
        return xprt("xprt_str_from_float", xpstr_ptr_ty(), {B.getDoubleTy()});
    }

    FunctionCallee ASTCodegen::xprt_str_from_bool() {
        // The C runtime signature is `XpStr* xprt_str_from_bool(int v)`, a
        // 32-bit int. This was declared as i1 and then called with an i64
        // (three different widths for one argument), which the LLVM
        // verifier rejects on every bool interpolation. It only produced
        // correct output by accident of x86-64 register passing. Declare
        // and call it with the runtime's actual ABI: i32.
        return xprt("xprt_str_from_bool", xpstr_ptr_ty(), {B.getInt32Ty()});
    }

    FunctionCallee ASTCodegen::xprt_str_eq_cstr() {
        return xprt("xprt_str_eq_cstr", B.getInt1Ty(),
                    {xpstr_ptr_ty(), opaque_ptr()});
    }

    // Global constant char* for a literal (no XpStr allocation):
    // the append fast path appends straight from rodata.
    Value* ASTCodegen::make_cstr_literal(const std::string& s) {
        Constant* cstr = ConstantDataArray::getString(ctx, s, true);
        auto* gv = new GlobalVariable(M, cstr->getType(), true,
                    GlobalValue::PrivateLinkage, cstr, ".xpcstr");
        gv->setUnnamedAddr(GlobalValue::UnnamedAddr::Global);
        return B.CreateConstGEP2_32(cstr->getType(), gv, 0, 0);
    }

    // Append rhs (an AST node) onto cur in place; a string
    // literal rhs appends from rodata with no temporary XpStr.
    Value* ASTCodegen::append_value(Value* cur, const ASTNode& rhs_node) {
        if (rhs_node.kind == NodeKind::StringLit) {
            return B.CreateCall(
                xprt("xprt_str_append_cstr", xpstr_ptr_ty(),
                     {xpstr_ptr_ty(), opaque_ptr(), B.getInt64Ty()}),
                {cur, make_cstr_literal(rhs_node.value),
                 B.getInt64((int64_t)rhs_node.value.size())});
        }
        Value* rhs = gen_expr(rhs_node);
        return B.CreateCall(
            xprt("xprt_str_append_assign", xpstr_ptr_ty(),
                 {xpstr_ptr_ty(), xpstr_ptr_ty()}),
            {cur, rhs});
    }

    // ── String literal → global constant + xprt_str_new ──────
    Value* ASTCodegen::make_str_literal(const std::string& s) {
        // Create a global constant char array
        Constant* cstr = ConstantDataArray::getString(ctx, s, true);
        auto* gv = new GlobalVariable(M, cstr->getType(), true,
                    GlobalValue::PrivateLinkage, cstr, ".xpstr");
        gv->setUnnamedAddr(GlobalValue::UnnamedAddr::Global);
        // Decay to i8* / ptr
        Value* ptr = B.CreateConstGEP2_32(cstr->getType(), gv, 0, 0);
        return B.CreateCall(xprt_str_new(), {ptr});
    }

    // ── f-string builder ─────────────────────────────────────
    // Parses raw f-string content, builds XpStr by concatenation
    Value* ASTCodegen::build_fstring(const std::string& raw, Function* fn,
                         const std::vector<ASTNodePtr>* parts) {
        size_t part_k = 0;
        // Start with empty XpStr*
        Value* result = make_str_literal("");
        std::string cur_lit;
        bool in_expr = false;
        std::string expr_buf;

        auto flush_lit = [&]() {
            if (cur_lit.empty()) return;
            Value* part = make_str_literal(cur_lit);
            result = B.CreateCall(xprt_str_concat(), {result, part});
            cur_lit.clear();
        };

        int brace_depth = 0;   // same brace-depth segmentation as the parser and the other backends
        for (size_t i = 0; i < raw.size(); i++) {
            if (!in_expr) {
                if (raw[i] == '{') { flush_lit(); in_expr = true; brace_depth = 1; }
                else cur_lit += raw[i];
            } else {
                if (raw[i] == '{') { brace_depth++; expr_buf += raw[i]; }
                else if (raw[i] == '}' && --brace_depth > 0) { expr_buf += raw[i]; }
                else if (raw[i] == '}') {
                    // Evaluate expr_buf as an arbitrary expression —
                    // NOT just a bare known-identifier or an inline
                    // integer constant, which is all the previous
                    // version of this code handled (anything else,
                    // including a function call like `fib(10)`, a
                    // field access like `r.val`, or a qualified call
                    // like `Geometry::length_sq(v)`, silently fell
                    // into the catch(...) below and produced a literal
                    // "?...?" placeholder string instead — caught by
                    // running the golden suite against real generated
                    // output: every golden test uses an f-string with
                    // at least one non-trivial interpolation, and every
                    // one of them showed this exact placeholder text
                    // in its output). Fixed the same way ir_lower.cpp's
                    // lower_fstring_expr already does for the XIL
                    // backend: re-lex and re-parse the interpolation's
                    // raw source text with the real Lexer + Parser,
                    // then lower the resulting expression node through
                    // this class's own normal expression codegen
                    // (gen_expr) — rather than hand-rolling a second,
                    // much more limited mini-parser inline here.
                    std::string trimmed = expr_buf;
                    while (!trimmed.empty() && trimmed.front() == ' ') trimmed.erase(0,1);
                    while (!trimmed.empty() && trimmed.back()  == ' ') trimmed.pop_back();
                    Value* ev = nullptr;

                    // the pre-parsed interpolation (parser's attach_fstring_parts), if any
                    ASTNodePtr pre = (parts && part_k < parts->size()) ? (*parts)[part_k] : nullptr;
                    part_k++;
                    if (!trimmed.empty()) {
                        xphage::lexer::Lexer lex(trimmed, "<fstring>");
                        auto toks = pre ? std::vector<Token>() : lex.tokenize();
                        if (pre || !lex.has_errors()) {
                            xphage::parse::Parser parser(toks, "<fstring>");
                            ASTNodePtr node = pre ? pre : parser.parse_single_expression();
                            if ((pre || !parser.has_errors()) && node) {
                                Value* raw_val = gen_expr(*node);
                                bool is_uns = false;
                                if (raw_val && attr_ty(*node) == "char" && raw_val->getType()->isIntegerTy(32))
                                    ev = B.CreateCall(xprt("xprt_str_from_char", xpstr_ptr_ty(), {B.getInt32Ty()}), {raw_val});
                                else if (raw_val) raw_val = widen_for_show(raw_val, attr_ty(*node), is_uns);
                                if (raw_val && !ev) {
                                    Type* t = raw_val->getType();
                                    if (t == B.getInt64Ty() && is_uns)
                                        ev = B.CreateCall(xprt("xprt_str_from_uint", xpstr_ptr_ty(), {B.getInt64Ty()}), {raw_val});
                                    else if (t == B.getInt64Ty())
                                        ev = B.CreateCall(xprt_str_from_int(), {raw_val});
                                    else if (t == B.getDoubleTy())
                                        ev = B.CreateCall(xprt_str_from_float(), {raw_val});
                                    else if (t == B.getInt1Ty())
                                        ev = B.CreateCall(xprt_str_from_bool(),
                                                           {B.CreateZExt(raw_val, B.getInt32Ty())});
                                    else
                                        ev = raw_val; // already XpStr*
                                }
                            }
                        }
                    }
                    // A segment that cannot be parsed/resolved is a
                    // hard error, never a silently dropped piece of
                    // the string (Stage 5 silent-failure hunt).
                    if (!ev)
                        throw std::runtime_error(
                            "f-string interpolation '{" + trimmed +
                            "}' could not be resolved in the LLVM backend");
                    result = B.CreateCall(xprt_str_concat(), {result, ev});
                    expr_buf.clear();
                    in_expr = false;
                } else {
                    expr_buf += raw[i];
                }
            }
        }
        flush_lit();
        return result;
    }

    // ── Load a value (auto-deref alloca) ──────────────────────
    Value* ASTCodegen::load_var(const std::string& name) {
        Value* ptr = lookup(name);
        if (!ptr) throw std::runtime_error(
            "variable `" + name + "` has no storage in the LLVM backend "
            "(sema should have reported it as XP2001)");
        return B.CreateLoad(lookup_type(name), ptr, name);
    }

    // ── Closures (Stage 4) ────────────────────────────────────
    // A closure value is the fat pointer {fn, env}: fn points at a
    // lifted body `Ret __xp_closure_N(ptr env, params...)`, env at a
    // heap struct holding the captured variables. Captures are
    // SNAPSHOT at creation (deep-cloned where the type needs it) and
    // the environment is SHARED by copies of the closure value, so
    // mutating a captured shadow persists across calls and copies
    // while the original local is untouched. Environments are heap
    // allocated and not individually freed (like boxes/containers).
    // Module-level globals (flux or otherwise) are the exception:
    // they are LIVE inside closures, not snapshot captures — the
    // body aliases the name straight to the GlobalVariable, so
    // reads/writes act on module storage (matching the
    // transpiler). A local, parameter or outer capture of the
    // same name is a real capture and snapshots as usual.
    Value* ASTCodegen::make_closure_value(Function* fn, Value* env) {
        Value* out = Constant::getNullValue(closure_ty());
        out = B.CreateInsertValue(out, fn, {0});
        out = B.CreateInsertValue(out, env, {1});
        return out;
    }

    // The module-global slot a capture name refers to live, or
    // nullptr when the name is a real snapshot capture. The
    // innermost binding decides: a local/parameter/outer-capture
    // slot (alloca or env GEP) shadows a same-named global, while
    // a GlobalVariable binding is a live-global alias an outer
    // closure body installed (nested closures stay live). With no
    // inner binding, the name must resolve to a scope-0 global —
    // realm-qualified through resolve_var_name, or through a
    // `use Realm::name` import. `qualified` receives the scope-0
    // key the slot is registered under.
    Value* ASTCodegen::live_global_slot(const std::string& name,
                            std::string* qualified) {
        if (name == "self" || scopes.empty()) return nullptr;
        for (int i = (int)scopes.size() - 1; i >= 1; i--) {
            auto it = scopes[i].vars.find(name);
            if (it == scopes[i].vars.end()) continue;
            if (!isa<GlobalVariable>(it->second)) return nullptr;
            // Recover the scope-0 key for type/source lookup.
            for (auto& [qname, slot] : scopes[0].vars)
                if (slot == it->second) {
                    if (qualified) *qualified = qname;
                    break;
                }
            return it->second;
        }
        std::string resolved = resolve_var_name(name);
        auto it = scopes[0].vars.find(resolved);
        if (it != scopes[0].vars.end() &&
            isa<GlobalVariable>(it->second)) {
            if (qualified) *qualified = resolved;
            return it->second;
        }
        auto uit = use_aliases.find(name);
        if (uit != use_aliases.end()) {
            auto git = scopes[0].vars.find(uit->second);
            if (git != scopes[0].vars.end() &&
                isa<GlobalVariable>(git->second)) {
                if (qualified) *qualified = uit->second;
                return git->second;
            }
        }
        return nullptr;
    }

    // Load a captured variable's snapshot value in the OUTER context.
    Value* ASTCodegen::gen_capture_value(const std::string& name, const std::string& ty) {
        std::string bt = xphage::fntype::strip_qualifiers(ty);
        Value* v = nullptr;
        auto sit = self_forge_.find(name);
        if (sit != self_forge_.end() && forge_types.count(sit->second)) {
            Place p = gen_place(ASTNode(NodeKind::Identifier, name));
            v = B.CreateLoad(forge_types.at(sit->second), p.addr);
        } else if (Value* slot = lookup(name)) {
            v = B.CreateLoad(lookup_type(name), slot, name);
        } else {
            throw std::runtime_error("closure capture `" + name +
                "` has no storage in the LLVM backend");
        }
        v = coerce_value(v, xp_type(bt));
        return deep_clone_value(v, bt);
    }

    // Define one parameter of a lifted closure body: by-ref forge
    // copy-in/out, plain container/composite deep clone, source type.
    void ASTCodegen::define_param(const std::string& name, const std::string& ty, Value* arg) {
        std::string bt = xphage::fntype::strip_qualifiers(ty);
        bool mut = false;
        if (Type* sty = byref_forge_struct(ty, &mut)) {
            Value* local = entry_alloca(sty, name);
            B.CreateStore(B.CreateLoad(sty, arg), local);
            def_var(name, local, sty);
            if (needs_src(bt)) def_var_src(name, bt);
            if (mut) cur_copyouts_.push_back({arg, local, sty});
            return;
        }
        Type* lt = xp_type(bt);
        Value* v = coerce_value(arg, lt);
        bool ref_like = ty.compare(0, 4, "ref ") == 0 ||
                        ty.compare(0, 8, "mut_ref ") == 0;
        bool own_like = ty.compare(0, 4, "own ") == 0;
        if (!ref_like && !own_like) v = deep_clone_value(v, bt);
        Value* slot = entry_alloca(lt, name);
        if (!ref_like) ensure_owned(slot, lt, bt);
        B.CreateStore(coerce_value(v, lt), slot);
        def_var(name, slot, lt);
        if (needs_src(bt)) def_var_src(name, bt);
    }

    Value* ASTCodegen::gen_lambda(const ASTNode& n) {
        auto ft_it = n.attrs.find("fn_type");
        if (ft_it == n.attrs.end() || !is_fn_src(ft_it->second))
            throw std::runtime_error("lambda without a resolved function type "
                                     "in the LLVM backend (sema XP2060)");
        std::string fn_type = ft_it->second;
        std::vector<std::string> params; std::string ret;
        xphage::fntype::split_fn_type(fn_type, params, ret);
        std::vector<std::pair<std::string, std::string>> all_caps;
        auto cap_it = n.attrs.find("captures");
        if (cap_it != n.attrs.end())
            all_caps = xphage::fntype::parse_captures(cap_it->second);
        // Parameter declarations are FieldDecl children; last child body.
        std::vector<const ASTNode*> pdecls;
        for (auto& c : n.children)
            if (c && c->kind == NodeKind::FieldDecl) pdecls.push_back(c.get());
        if (pdecls.size() != params.size())
            throw std::runtime_error("lambda parameter count does not match its "
                                     "function type in the LLVM backend");
        if (n.children.empty() || !n.children.back())
            throw std::runtime_error("lambda without a body in the LLVM backend");
        const ASTNode& body = *n.children.back();
        // Partition sema's capture list: a name resolving to a
        // module-level global (and not shadowed by a local,
        // parameter or outer capture, and not the closure's own
        // parameter) is live, not captured — no env slot, no
        // snapshot clone; the body aliases it to the global
        // itself (below). Everything else snapshots.
        std::vector<std::pair<std::string, std::string>> caps;
        struct LiveGlobal {
            std::string name; std::string qualified; std::string ty;
            Value* slot; Type* llvm_ty; std::string src;
        };
        std::vector<LiveGlobal> live_globals;
        for (auto& [cname, cty] : all_caps) {
            bool own_param = false;
            for (auto& pd : pdecls) if (pd->value == cname) own_param = true;
            std::string qualified;
            Value* slot = own_param ? nullptr
                                    : live_global_slot(cname, &qualified);
            if (!slot) {
                caps.push_back({cname, cty});
                continue;
            }
            LiveGlobal lg;
            lg.name = cname;
            lg.qualified = qualified;
            lg.ty = cty;
            lg.slot = slot;
            auto tit = scopes[0].var_types.find(qualified);
            lg.llvm_ty = tit != scopes[0].var_types.end()
                ? tit->second
                : xp_type(xphage::fntype::strip_qualifiers(cty));
            auto sit = scopes[0].var_src.find(qualified);
            lg.src = sit != scopes[0].var_src.end() ? sit->second : cty;
            live_globals.push_back(std::move(lg));
        }
        // Snapshot captures in the outer context first.
        std::vector<Value*> cap_vals;
        std::vector<Type*> cap_tys;
        for (auto& [cname, cty] : caps) {
            cap_vals.push_back(gen_capture_value(cname, cty));
            cap_tys.push_back(xp_type(xphage::fntype::strip_qualifiers(cty)));
        }
        Value* env = Constant::getNullValue(opaque_ptr());
        StructType* env_ty = nullptr;
        if (!caps.empty()) {
            env_ty = StructType::get(ctx, cap_tys);
            // Capture destructor: run by xprt_env_release when the
            // last copy of this closure dies, destroying the
            // snapshot captures the env owns.
            Function* dtor = Function::Create(
                FunctionType::get(B.getVoidTy(), {opaque_ptr()}, false),
                Function::InternalLinkage,
                "__xp_closure_env_dtor_" + std::to_string(closure_counter_), &M);
            {
                auto dtor_ip = B.saveIP();
                auto dtor_owned = cur_owned_;
                bool dtor_active = owned_active_;
                cur_owned_.clear(); owned_active_ = false;
                BasicBlock* dentry = BasicBlock::Create(ctx, "entry", dtor);
                B.SetInsertPoint(dentry);
                for (size_t i = 0; i < caps.size(); i++) {
                    std::string bt = xphage::fntype::strip_qualifiers(caps[i].second);
                    if (!type_needs_destroy(bt)) continue;
                    Value* gep = B.CreateStructGEP(env_ty, dtor->getArg(0), (unsigned)i);
                    destroy_value(B.CreateLoad(cap_tys[i], gep), bt);
                }
                B.CreateRetVoid();
                cur_owned_ = dtor_owned; owned_active_ = dtor_active;
                B.restoreIP(dtor_ip);
            }
            Value* size = B.CreatePtrToInt(
                B.CreateGEP(env_ty, Constant::getNullValue(opaque_ptr()),
                            {B.getInt64(1)}), B.getInt64Ty());
            env = B.CreateCall(
                xprt("xprt_env_alloc_dtor", opaque_ptr(), {B.getInt64Ty(), opaque_ptr()}),
                {size, dtor}, "closure.env");
            for (size_t i = 0; i < caps.size(); i++) {
                Value* gep = B.CreateStructGEP(env_ty, env, (unsigned)i);
                B.CreateStore(coerce_value(cap_vals[i], cap_tys[i]), gep);
            }
        }
        // Lifted body signature: Ret(ptr env, params...).
        std::vector<Type*> sig{opaque_ptr()};
        for (auto& pt : params) sig.push_back(param_llvm_type(pt));
        Type* ret_ty = (ret.empty() || ret == "void") ? B.getVoidTy() : xp_type(ret);
        auto* fty = FunctionType::get(ret_ty, sig, false);
        std::string lname = "__xp_closure_" + std::to_string(closure_counter_++);
        Function* fn = Function::Create(fty, Function::InternalLinkage, lname, &M);
        fn_ret_src_[lname] = ret;
        record_byref(lname, params, true);
        // Generate the body with isolated scopes: only globals (scope 0)
        // plus captures (env slots) and parameters are visible.
        auto saved_ip = B.saveIP();
        auto saved_scopes = scopes;
        auto saved_self = self_forge_;
        auto saved_copyouts = cur_copyouts_;
        auto saved_loops = loop_stack;
        int saved_capsule_depth = capsule_depth_;
        auto saved_capsule_owned = capsule_owned_;
        auto saved_finally = finally_stack_;
        capsule_depth_ = 0;
        capsule_owned_.clear();
        finally_stack_.clear();
        auto saved_owned = cur_owned_;
        bool saved_owned_active = owned_active_;
        auto saved_temps = temp_scopes_;
        temp_scopes_.clear();
        cur_owned_.clear(); owned_active_ = true;
        scopes = {saved_scopes.empty() ? Scope() : saved_scopes[0]};
        self_forge_.clear();
        cur_copyouts_.clear();
        loop_stack.clear();
        BasicBlock* entry = BasicBlock::Create(ctx, "entry", fn);
        B.SetInsertPoint(entry);
        push_scope();
        Value* env_arg = fn->getArg(0);
        for (size_t i = 0; i < caps.size(); i++) {
            std::string bt = xphage::fntype::strip_qualifiers(caps[i].second);
            Value* gep = B.CreateStructGEP(env_ty, env_arg, (unsigned)i);
            def_var(caps[i].first, gep, cap_tys[i]);
            if (needs_src(bt)) def_var_src(caps[i].first, bt);
        }
        // Live globals alias the GlobalVariable itself, so every
        // read/write/method call in the body acts on module
        // storage. Not registered as owned: the frame does not
        // own the global's value. Parameters are defined after,
        // so a parameter of the same name shadows the alias.
        for (auto& lg : live_globals) {
            def_var(lg.name, lg.slot, lg.llvm_ty);
            if (needs_src(lg.src)) def_var_src(lg.name, lg.src);
        }
        for (size_t i = 0; i < pdecls.size(); i++)
            define_param(pdecls[i]->value, params[i], fn->getArg((unsigned)i + 1));
        if (body.kind == NodeKind::Block) {
            gen_block(body, fn);
            if (!xp_has_terminator(B.GetInsertBlock())) {
                if (ret_ty->isVoidTy()) {
                    emit_copy_outs();
                    emit_owned_releases();
                    B.CreateRetVoid();
                } else {
                    B.CreateCall(xprt("xprt_panic", B.getVoidTy(), {xpstr_ptr_ty()}),
                        {make_str_literal("reached the end of a closure without returning a value")});
                    B.CreateUnreachable();
                }
            }
        } else {
            push_temp_scope();
            if (ret_ty->isVoidTy()) {
                gen_expr(body);
                pop_temp_scope();
                emit_copy_outs();
                emit_owned_releases();
                B.CreateRetVoid();
            } else {
                Value* v = gen_expr(body);
                if (!is_fresh_value_expr(body))
                    v = deep_clone_value(coerce_value(v, ret_ty), ret);
                else
                    mark_temp_transferred(v);
                pop_temp_scope();
                emit_copy_outs();
                emit_owned_releases();
                B.CreateRet(coerce_value(v, ret_ty));
            }
        }
        pop_scope();
        // No verifyFunction: diagnostic only, module verified once
        // before emission (see gen_pulse).
        scopes = saved_scopes;
        self_forge_ = saved_self;
        cur_copyouts_ = saved_copyouts;
        loop_stack = saved_loops;
        capsule_depth_ = saved_capsule_depth;
        capsule_owned_ = saved_capsule_owned;
        finally_stack_ = saved_finally;
        cur_owned_ = saved_owned;
        owned_active_ = saved_owned_active;
        temp_scopes_ = saved_temps;
        B.restoreIP(saved_ip);
        return make_closure_value(fn, env);
    }

    // A named pulse used as a value: cached env-ignoring wrapper.
    Value* ASTCodegen::gen_pulse_value(const ASTNode& n) {
        auto pv = n.attrs.find("pulse_value");
        if (pv == n.attrs.end() || !is_fn_src(pv->second))
            throw std::runtime_error("pulse value without a function type in the LLVM backend");
        std::string fn_type = pv->second;
        std::string target = n.value;
        auto pn = n.attrs.find("pulse_name");
        if (pn != n.attrs.end() && !pn->second.empty()) target = pn->second;
        auto pk = n.attrs.find("pulse_kind");
        std::string symbol = target;
        if (pk != n.attrs.end() && pk->second == "assoc") {
            // Type::fn -> Type__fn ; Realm::Type::fn -> Realm::Type__fn
            size_t pos = symbol.rfind("::");
            if (pos != std::string::npos) symbol.replace(pos, 2, "__");
        }
        Function* callee = lookup_fn(symbol);
        if (!callee) callee = M.getFunction(symbol);
        if (!callee) {
            auto uit = use_aliases.find(symbol);
            if (uit != use_aliases.end()) callee = lookup_fn(uit->second);
        }
        if (!callee)
            throw std::runtime_error("pulse `" + target +
                "` used as a value was not found in the LLVM backend");
        std::string key = callee->getName().str() + "|" + fn_type;
        auto wit = pulse_value_wrappers_.find(key);
        Function* wrapper = wit != pulse_value_wrappers_.end() ? wit->second : nullptr;
        if (!wrapper) {
            std::vector<std::string> params; std::string ret;
            xphage::fntype::split_fn_type(fn_type, params, ret);
            std::vector<Type*> sig{opaque_ptr()};
            for (auto& pt : params) sig.push_back(param_llvm_type(pt));
            Type* ret_ty = (ret.empty() || ret == "void") ? B.getVoidTy() : xp_type(ret);
            auto* fty = FunctionType::get(ret_ty, sig, false);
            wrapper = Function::Create(fty, Function::InternalLinkage,
                "__xp_pulse_value_" + std::to_string(closure_counter_++), &M);
            auto saved_ip = B.saveIP();
            BasicBlock* entry = BasicBlock::Create(ctx, "entry", wrapper);
            B.SetInsertPoint(entry);
            std::vector<Value*> args;
            for (size_t i = 0; i < params.size(); i++)
                args.push_back(wrapper->getArg((unsigned)i + 1));
            if (ret_ty->isVoidTy()) {
                B.CreateCall(callee, args);
                B.CreateRetVoid();
            } else {
                B.CreateRet(coerce_value(B.CreateCall(callee, args), ret_ty));
            }
            B.restoreIP(saved_ip);
            pulse_value_wrappers_[key] = wrapper;
        }
        return make_closure_value(wrapper, Constant::getNullValue(opaque_ptr()));
    }

    // Call through a closure value. arg_nodes are the argument ASTs;
    // first_arg, when set, is a precomputed first argument (pipeline).
    Value* ASTCodegen::gen_closure_call(const ASTNode& callee_node,
                            const std::vector<const ASTNode*>& arg_nodes,
                            const std::string& fn_type,
                            Value* first_arg,
                            const ASTNode* first_arg_node) {
        std::vector<std::string> params; std::string ret;
        if (!xphage::fntype::split_fn_type(fn_type, params, ret))
            throw std::runtime_error("call through a value of non-function type '" +
                                     fn_type + "' in the LLVM backend");
        size_t nargs = arg_nodes.size() + (first_arg ? 1 : 0);
        if (nargs != params.size())
            throw std::runtime_error("closure call arity mismatch in the LLVM backend");
        Value* cv = coerce_value(gen_expr(callee_node), closure_ty());
        Value* fn_ptr = B.CreateExtractValue(cv, {0});
        Value* env_ptr = B.CreateExtractValue(cv, {1});
        Function* cur = B.GetInsertBlock()->getParent();
        BasicBlock* empty_bb = BasicBlock::Create(ctx, "closure.empty", cur);
        BasicBlock* call_bb = BasicBlock::Create(ctx, "closure.call", cur);
        Value* is_empty = B.CreateICmpEQ(fn_ptr, Constant::getNullValue(opaque_ptr()));
        B.CreateCondBr(is_empty, empty_bb, call_bb);
        B.SetInsertPoint(empty_bb);
        B.CreateCall(xprt("xprt_panic", B.getVoidTy(), {xpstr_ptr_ty()}),
            {make_str_literal("called an empty closure (it was never assigned a value)")});
        B.CreateUnreachable();
        B.SetInsertPoint(call_bb);
        std::vector<Type*> sig{opaque_ptr()};
        for (auto& pt : params) sig.push_back(param_llvm_type(pt));
        Type* ret_ty = (ret.empty() || ret == "void") ? B.getVoidTy() : xp_type(ret);
        auto* fty = FunctionType::get(ret_ty, sig, false);
        std::vector<Value*> args{env_ptr};
        size_t ai = 0;
        if (first_arg) {
            if (Type* sty = byref_forge_struct(params[0])) {
                if (first_arg_node) args.push_back(gen_byref_arg(*first_arg_node, sty));
                else {
                    Value* tmp = entry_alloca(sty, "byref.arg");
                    B.CreateStore(coerce_value(first_arg, sty), tmp);
                    args.push_back(tmp);
                }
            } else {
                args.push_back(coerce_value(
                    maybe_clone_own_arg(first_arg_node, params[0], first_arg),
                    sig[1]));
            }
            ai = 1;
        }
        for (auto* an : arg_nodes) {
            if (Type* sty = byref_forge_struct(params[ai])) {
                args.push_back(gen_byref_arg(*an, sty));
            } else {
                args.push_back(coerce_value(
                    maybe_clone_own_arg(an, params[ai], gen_expr(*an)),
                    sig[ai + 1]));
            }
            ai++;
        }
        Value* r = B.CreateCall(fty, fn_ptr, args);
        if (first_arg_node && !params.empty())
            transfer_own_arg(first_arg_node, params[0]);
        for (size_t i = 0; i < arg_nodes.size(); i++) {
            size_t pi = i + (first_arg ? 1 : 0);
            if (pi < params.size()) transfer_own_arg(arg_nodes[i], params[pi]);
        }
        return ret_ty->isVoidTy() ? (Value*)B.getInt64(0) : r;
    }

    // ── Expression codegen ────────────────────────────────────
    Value* ASTCodegen::gen_expr(const ASTNode& n) {
        Value* v = gen_expr_inner(n);
        // Record fresh owned temporaries for statement-end
        // destruction (see TempValue). Aliasing reads (identifier,
        // field, index of a place) are not tracked: they borrow.
        // IndexExpr is tracked: Vec indexing deep-clones the
        // element (load_element), so the result is fresh owned.
        if (v && !temp_scopes_.empty() && owned_active_) {
            bool track = false;
            switch (n.kind) {
                case NodeKind::StringLit:
                case NodeKind::FStringLit:
                case NodeKind::SpawnExpr:
                case NodeKind::TupleExpr:
                case NodeKind::IndexExpr:
                    track = true;
                    break;
                case NodeKind::BinaryOp:
                    track = n.value == "+" &&
                            (static_src_of(n) == "str" ||
                             v->getType() == xpstr_ptr_ty());
                    break;
                case NodeKind::MemberExpr:
                case NodeKind::PathExpr:
                    track = is_fresh_value_expr(n);
                    break;
                case NodeKind::CallExpr:
                    // User/method/snapshot results are fresh owned;
                    // runtime-intrinsic and extern str results are
                    // fresh allocations whose binding clone is a
                    // copy, so the original is a temp either way.
                    track = true;
                    break;
                default:
                    break;
            }
            if (track) {
                std::string src = static_src_of(n);
                if (src.empty() && (n.kind == NodeKind::StringLit ||
                                    n.kind == NodeKind::FStringLit ||
                                    n.kind == NodeKind::BinaryOp))
                    src = "str";
                if (!src.empty() && type_needs_destroy(src))
                    temp_scopes_.back().push_back({v, src, false, &n});
            }
        }
        return v;
    }

#endif // ENABLE_LLVM
