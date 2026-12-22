// xphage_codegen_llvm — ASTCodegen methods (split from llvm_backend.cpp, structural refactor 2026-12-22)
#include "llvm_detail.hpp"

#ifdef ENABLE_LLVM

    Value* ASTCodegen::gen_expr_inner(const ASTNode& n) {
        switch (n.kind) {
            case NodeKind::CharLit:
                return B.getInt32(std::stoul(n.value));
            case NodeKind::IntLit: {
                auto t = n.attrs.find("ty");
                if (t != n.attrs.end()) {            // typed (sized) literal: exactly its type
                    Type* T = xp_type(t->second);
                    unsigned long long v = std::stoull(n.value);
                    if (T->isFloatingPointTy()) return ConstantFP::get(T, (double)v);
                    return ConstantInt::get(T, v, false);
                }
                return B.getInt64((uint64_t)std::stoull(n.value));   // legacy `int`: up to 2^64-1, wraps
            }
            case NodeKind::FloatLit: {
                auto t = n.attrs.find("ty");
                return ConstantFP::get(t != n.attrs.end() ? xp_type(t->second) : B.getDoubleTy(),
                                       std::stod(n.value));
            }
            case NodeKind::BoolLit:
                return B.getInt1(n.value == "true" ? 1 : 0);
            case NodeKind::NullLit:
                return Constant::getNullValue(opaque_ptr());
            case NodeKind::StringLit:
                return make_str_literal(n.value);
            case NodeKind::FStringLit:
                return build_fstring(n.value, B.GetInsertBlock()->getParent(), &n.children);

            case NodeKind::Identifier: {
                if (n.attrs.count("pulse_value") && !lookup(n.value))
                    return gen_pulse_value(n);
                Value* ptr = lookup(n.value);
                if (!ptr) {
                    // Could be a zero-arg function call shorthand
                    Function* f = lookup_fn(n.value);
                    if (f && f->arg_size() == 0)
                        return B.CreateCall(f, {});
                    // The analyzer rejects undefined names, so reaching here means THIS
                    // backend failed to define something the program legitimately
                    // declared (it was a top-level `flux` under an explicit main). It
                    // used to evaluate to a constant 0 and the program ran on with
                    // wrong values; say so instead.
                    throw std::runtime_error("name `" + n.value + "` has no storage in the LLVM backend");
                }
                return B.CreateLoad(lookup_type(n.value), ptr, n.value);
            }

            case NodeKind::PathExpr: {
                if (n.attrs.count("pulse_value")) return gen_pulse_value(n);
                // Realm::Enum::Variant fieldless construction.
                {
                    size_t cc = n.value.rfind("::");
                    if (cc != std::string::npos) {
                        if (Value* ev = gen_enum_construct(
                                n.value.substr(0, cc),
                                n.value.substr(cc + 2), {}))
                            return ev;
                    }
                }
                // Qualified global value (Geo::LIMIT).
                if (Value* ptr = lookup(n.value))
                    return B.CreateLoad(lookup_type(n.value), ptr, n.value);
                throw std::runtime_error("path `" + n.value +
                    "` used as a value is not supported by the LLVM backend");
            }
            case NodeKind::LambdaExpr:
                return gen_lambda(n);
            case NodeKind::TupleExpr: {
                std::vector<Type*> ets;
                std::vector<Value*> vals;
                for (auto& c : n.children) {
                    Value* v = gen_expr(*c);
                    Type* t = static_type_of(*c);
                    if (!t) t = v->getType();
                    v = coerce_value(v, t);
                    if (!is_fresh_value_expr(*c))
                        v = deep_clone_value(v, static_src_of(*c));
                    else
                        mark_temp_transferred_node(c.get());
                    ets.push_back(t); vals.push_back(coerce_value(v, t));
                }
                Value* out = Constant::getNullValue(StructType::get(ctx, ets));
                for (size_t i = 0; i < vals.size(); i++)
                    out = B.CreateInsertValue(out, vals[i], {(unsigned)i});
                return out;
            }
            case NodeKind::BinaryOp: {
                if (n.children.size() < 2) return B.getInt64(0);
                if (n.value == "&&" || n.value == "and") return gen_short_circuit(n, true);
                if (n.value == "||" || n.value == "or")  return gen_short_circuit(n, false);
                Value* L = gen_expr(*n.children[0]);
                Value* R = gen_expr(*n.children[1]);
                if (n.value == "==" || n.value == "!=") {
                    std::string src = static_src_of(*n.children[0]);
                    if (src.empty()) src = static_src_of(*n.children[1]);
                    std::string bt = base_type_name(src);
                    if (!bt.empty() && (is_composite_src(bt) || is_container_src(bt))) {
                        Value* eq = eq_value(L, R, bt);
                        return n.value == "!=" ? B.CreateNot(eq) : eq;
                    }
                }
                if (n.value == "<" || n.value == "<=" ||
                    n.value == ">" || n.value == ">=") {
                    std::string src = static_src_of(*n.children[0]);
                    if (src.empty()) src = static_src_of(*n.children[1]);
                    std::string bt = base_type_name(src);
                    if (!bt.empty() && (is_composite_src(bt) || is_container_src(bt))) {
                        Value* rc = cmp_value(L, R, bt);
                        Value* zero = B.getInt32(0);
                        if (n.value == "<")  return B.CreateICmpSLT(rc, zero);
                        if (n.value == "<=") return B.CreateICmpSLE(rc, zero);
                        if (n.value == ">")  return B.CreateICmpSGT(rc, zero);
                        return B.CreateICmpSGE(rc, zero);
                    }
                }
                if (L->getType()->isStructTy() || R->getType()->isStructTy())
                    throw std::runtime_error("operator `" + n.value +
                        "` on a composite value is not supported in the LLVM backend "
                        "(only comparison operators compare forge/enum/tuple values)");
                const std::string& op = n.value;
                {   // sized operands: the typer recorded the type both sides share
                    auto ot = n.attrs.find("opty");
                    if (ot != n.attrs.end())
                        if (Value* tv = typed_binop(op, ot->second, L, R)) return tv;
                }

                // Determine dominant type
                bool is_float = L->getType()->isDoubleTy() ||
                                R->getType()->isDoubleTy();
                bool is_bool  = op=="&&"||op=="||"||
                                op=="=="||op=="!="||op=="<"||op=="<="||
                                op==">"||op==">="||op=="and"||op=="or";

                // Coerce int → float if needed
                if (is_float) {
                    if (L->getType()->isIntegerTy())
                        L = B.CreateSIToFP(L, B.getDoubleTy());
                    if (R->getType()->isIntegerTy())
                        R = B.CreateSIToFP(R, B.getDoubleTy());
                }
                // Coerce i1 → i64 for arithmetic
                if (!is_bool && !is_float) {
                    if (L->getType()->isIntegerTy(1))
                        L = B.CreateZExt(L, B.getInt64Ty());
                    if (R->getType()->isIntegerTy(1))
                        R = B.CreateZExt(R, B.getInt64Ty());
                }

                // `+` on two strings is concatenation (runtime XpStr objects, so
                // the integer add below produced `add ptr`, which LLVM's own
                // verifier rejects: every program that joined two strings with
                // `+` failed to compile on this backend).
                // Raw pointers are also LLVM pointers: without the
                // source-type check, `p == q` on *mut void values was
                // emitted as a string content compare over foreign
                // memory (segfault), and ordering likewise.
                auto is_raw_ptr_src = [&](const ASTNode& e) {
                    std::string t = static_src_of(e);
                    return t.compare(0, 5, "*mut ") == 0 ||
                           t.compare(0, 7, "*const ") == 0;
                };
                bool raw_ptr_cmp = is_raw_ptr_src(*n.children[0]) ||
                                   is_raw_ptr_src(*n.children[1]);
                if (op == "+" && !raw_ptr_cmp && L->getType()->isPointerTy() && R->getType()->isPointerTy())
                    return B.CreateCall(xprt_str_concat(), {L, R});
                if (op == "+") return is_float ? B.CreateFAdd(L,R) : B.CreateAdd(L,R);
                if (op == "-") return is_float ? B.CreateFSub(L,R) : B.CreateSub(L,R);
                if (op == "*") return is_float ? B.CreateFMul(L,R) : B.CreateMul(L,R);
                if (op == "/") return is_float ? B.CreateFDiv(L,R) : checked_idiv(L, R, false, false);
                if (op == "%") return is_float ? B.CreateFRem(L,R) : checked_idiv(L, R, false, true);

                // Two string values compare by CONTENT. They are pointers to
                // runtime XpStr objects, so the plain integer compare below
                // would compare ADDRESSES: `s == "1"` was false whenever the
                // literal in the callee and the argument were different
                // objects (always, across functions) — a silent wrong answer.
                // A compare against a literal null stays a pointer compare.
                if ((op == "==" || op == "!=" || op == "eq") && !raw_ptr_cmp &&
                    L->getType()->isPointerTy() && R->getType()->isPointerTy() &&
                    !isa<ConstantPointerNull>(L) && !isa<ConstantPointerNull>(R)) {
                    Value* rc = B.CreateCall(xprt("xprt_str_eq", B.getInt32Ty(),
                                                  {xpstr_ptr_ty(), xpstr_ptr_ty()}), {L, R});
                    Value* eq = B.CreateICmpNE(rc, B.getInt32(0));
                    return op == "!=" ? B.CreateNot(eq) : eq;
                }
                // Ordering of two strings: the sign of xprt_str_cmp (byte-wise
                // lexicographic, like std::string::compare) against 0. Before,
                // `<` on two strings either compared ADDRESSES (silently wrong:
                // `max("pear", "apple")` returned "apple") or asserted inside
                // LLVM when the operand types differed.
                if ((op == "<" || op == "<=" || op == ">" || op == ">=") && !raw_ptr_cmp &&
                    L->getType()->isPointerTy() && R->getType()->isPointerTy()) {
                    Value* rc = B.CreateCall(xprt("xprt_str_cmp", B.getInt32Ty(),
                                                  {xpstr_ptr_ty(), xpstr_ptr_ty()}), {L, R});
                    Value* zero = B.getInt32(0);
                    if (op == "<")  return B.CreateICmpSLT(rc, zero);
                    if (op == "<=") return B.CreateICmpSLE(rc, zero);
                    if (op == ">")  return B.CreateICmpSGT(rc, zero);
                    return B.CreateICmpSGE(rc, zero);
                }
                if (op == "=="||op=="eq") return is_float ? B.CreateFCmpOEQ(L,R):B.CreateICmpEQ(L,R);
                if (op == "!=")           return is_float ? B.CreateFCmpUNE(L,R):B.CreateICmpNE(L,R);
                if (op == "<")            return is_float ? B.CreateFCmpOLT(L,R):B.CreateICmpSLT(L,R);
                if (op == "<=")           return is_float ? B.CreateFCmpOLE(L,R):B.CreateICmpSLE(L,R);
                if (op == ">")            return is_float ? B.CreateFCmpOGT(L,R):B.CreateICmpSGT(L,R);
                if (op == ">=")           return is_float ? B.CreateFCmpOGE(L,R):B.CreateICmpSGE(L,R);

                if (op == "&&"||op=="and") {
                    if (!L->getType()->isIntegerTy(1)) L = B.CreateICmpNE(L, B.getInt64(0));
                    if (!R->getType()->isIntegerTy(1)) R = B.CreateICmpNE(R, B.getInt64(0));
                    return B.CreateAnd(L, R);
                }
                if (op == "||"||op=="or") {
                    if (!L->getType()->isIntegerTy(1)) L = B.CreateICmpNE(L, B.getInt64(0));
                    if (!R->getType()->isIntegerTy(1)) R = B.CreateICmpNE(R, B.getInt64(0));
                    return B.CreateOr(L, R);
                }
                // Bitwise operators (integer only)
                if (op == "&")  return B.CreateAnd(L, R);
                if (op == "|")  return B.CreateOr(L, R);
                if (op == "^")  return B.CreateXor(L, R);
                if (op == "<<") return B.CreateShl(L, R);
                if (op == ">>") return B.CreateAShr(L, R); // arithmetic right shift
                throw std::runtime_error("operator `" + op +
                    "` is not supported by the LLVM backend");
            }

            case NodeKind::UnaryOp: {
                if (n.children.empty()) return B.getInt64(0);
                if (n.value == "&") {
                    // Address-of a plain variable: its alloca.
                    if (n.children[0]->kind != NodeKind::Identifier)
                        throw std::runtime_error(
                            "address-of needs a plain variable (sema XP2064) "
                            "in the LLVM backend");
                    Value* slot = lookup(n.children[0]->value);
                    if (!slot)
                        throw std::runtime_error(
                            "address-of unknown variable '" +
                            n.children[0]->value + "' in the LLVM backend");
                    return slot;
                }
                if (n.value == "*") {
                    // Dereference a raw pointer: load the pointee.
                    Value* V = gen_expr(*n.children[0]);
                    std::string src = static_src_of(*n.children[0]);
                    std::string pointee;
                    if (src.compare(0, 5, "*mut ") == 0) pointee = src.substr(5);
                    else if (src.compare(0, 7, "*const ") == 0) pointee = src.substr(7);
                    if (pointee.empty() || pointee == "void")
                        throw std::runtime_error(
                            "dereference of '" + src + "' has no pointee type "
                            "in the LLVM backend; cast to a typed pointer first");
                    return B.CreateLoad(xp_type(pointee), V);
                }
                Value* V = gen_expr(*n.children[0]);
                if (V->getType()->isStructTy())
                    throw std::runtime_error("unary operator `" + n.value +
                        "` on a closure/composite value is not supported (sema XP2064) in the LLVM backend");
                if (n.value == "!") {
                    if (!V->getType()->isIntegerTy(1))
                        V = B.CreateICmpNE(V, B.getInt64(0));
                    return B.CreateNot(V);
                }
                if (n.value == "-") {
                    if (V->getType()->isFloatingPointTy()) return B.CreateFNeg(V);
                    return B.CreateNeg(V);
                }
                if (n.value == "~") {      // bitwise NOT
                    return B.CreateNot(V);
                }
                return V;
            }

            case NodeKind::AssignExpr: {
                if (n.children.size() < 2) return B.getInt64(0);
                std::string op = n.value;
                const ASTNode& lhs = *n.children[0];
                // String append fast path: `s += rhs` and
                // `s = s + rhs` append in place with geometric
                // capacity growth (xprt_str_append_assign) instead
                // of copying the whole string every time. Sound
                // because str copies are independent buffers (see
                // deep_clone_value) and the assignment target is
                // exactly the left operand's slot, so no other
                // slot observes the mutation. For the `s = s + rhs`
                // spelling rhs must be pure (no calls/assignments):
                // the general form reads s before evaluating rhs,
                // and a rhs that mutated s would observe a
                // different value through the in-place path. The
                // `+=` spelling evaluates rhs first on every
                // backend, so it needs no purity restriction.
                std::function<bool(const ASTNode&)> pure_expr =
                    [&](const ASTNode& e) -> bool {
                    if (e.kind == NodeKind::CallExpr ||
                        e.kind == NodeKind::AssignExpr ||
                        e.kind == NodeKind::ProcExpr ||
                        e.kind == NodeKind::AwaitExpr)
                        return false;
                    for (auto& c : e.children)
                        if (c && !pure_expr(*c)) return false;
                    return true;
                };
                std::function<bool(const ASTNode&, const ASTNode&)> same_place =
                    [&](const ASTNode& a, const ASTNode& b) -> bool {
                    if (a.kind != b.kind) return false;
                    if (a.kind == NodeKind::Identifier)
                        return a.value == b.value;
                    if (a.kind == NodeKind::MemberExpr)
                        return a.value == b.value &&
                               a.children.size() == 1 && b.children.size() == 1 &&
                               a.children[0] && b.children[0] &&
                               same_place(*a.children[0], *b.children[0]);
                    if (a.kind == NodeKind::IndexExpr)
                        return a.children.size() == 2 && b.children.size() == 2 &&
                               a.children[0] && b.children[0] &&
                               a.children[1] && b.children[1] &&
                               same_place(*a.children[0], *b.children[0]) &&
                               a.children[1]->kind == b.children[1]->kind &&
                               a.children[1]->value == b.children[1]->value &&
                               (a.children[1]->kind == NodeKind::Identifier ||
                                a.children[1]->kind == NodeKind::IntLit);
                    return false;
                };
                // The rhs of an append-shaped assignment, or
                // nullptr: `lhs += rhs`, or `lhs = lhs + rhs`
                // with pure rhs.
                auto append_rhs = [&]() -> const ASTNode* {
                    if (op == "+=") return n.children[1].get();
                    if (op != "=") return nullptr;
                    const ASTNode& r = *n.children[1];
                    if (r.kind != NodeKind::BinaryOp || r.value != "+" ||
                        r.children.size() != 2 || !r.children[0] ||
                        !r.children[1])
                        return nullptr;
                    if (!same_place(lhs, *r.children[0])) return nullptr;
                    if (!pure_expr(*r.children[1])) return nullptr;
                    return r.children[1].get();
                };
                // Vec index assignment: v[i] = x / v[i] op= x
                if (lhs.kind == NodeKind::IndexExpr) {
                    if (lhs.children.size() != 2)
                        throw std::runtime_error("malformed index assignment in the LLVM backend");
                    std::string elem = vec_elem_type(static_src_of(*lhs.children[0]));
                    if (elem.empty())
                        throw std::runtime_error("index assignment is only supported on a Vec "
                                                 "in the LLVM backend");
                    Value* vptr = gen_expr(*lhs.children[0]);
                    Value* idx = gen_expr(*lhs.children[1]);
                    if (!idx->getType()->isIntegerTy(64))
                        idx = B.CreateSExtOrTrunc(idx, B.getInt64Ty());
                    if (elem == "str" || elem == "string") {
                        if (const ASTNode* arhs = append_rhs()) {
                            // The raw element word IS the owned
                            // XpStr*; append in place and store the
                            // same pointer back (vec_get bounds-
                            // checks with the contract panic). A
                            // non-literal rhs evaluates first (the
                            // += order); a literal has no effects.
                            Value* rhs = arhs->kind == NodeKind::StringLit
                                ? nullptr : gen_expr(*arhs);
                            Value* cur = B.CreateIntToPtr(
                                vec_get_inline(vptr, idx,
                                               "Vec.set: index out of range"),
                                xpstr_ptr_ty());
                            Value* val = rhs
                                ? B.CreateCall(
                                      xprt("xprt_str_append_assign",
                                           xpstr_ptr_ty(),
                                           {xpstr_ptr_ty(), xpstr_ptr_ty()}),
                                      {cur, rhs})
                                : append_value(cur, *arhs);
                            B.CreateCall(
                                xprt("xprt_vec_set_word", B.getVoidTy(),
                                     {opaque_ptr(), B.getInt64Ty(), B.getInt64Ty()}),
                                {vptr, idx, B.CreatePtrToInt(val, B.getInt64Ty())});
                            return val;
                        }
                    }
                    Value* rhs = gen_expr(*n.children[1]);
                    Value* val = rhs;
                    if (op != "=") {
                        Value* raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                            {vptr, idx});
                        Value* cur = load_element(raw, elem);
                        std::string bop = op.substr(0, op.size() - 1);
                        auto ot = n.attrs.find("opty");
                        Value* tv = ot != n.attrs.end() ? typed_binop(bop, ot->second, cur, rhs) : nullptr;
                        if (!tv) {
                            Type* t = cur->getType();
                            if (t->isStructTy())
                                throw std::runtime_error("compound assignment `" + op +
                                    "` on a closure/composite element is not supported (sema XP2064)");
                            std::string nm = t->isDoubleTy() ? "float" : t->isIntegerTy(64) ? "int" : name_of_llvm(t);
                            tv = nm.empty() ? nullptr : typed_binop(bop, nm, cur, rhs);
                        }
                        if (!tv)
                            throw std::runtime_error("compound assignment `" + op +
                                "` is not supported by the LLVM backend for this element type");
                        val = tv;
                    }
                    Value* slot = store_element(coerce_value(val, xp_type(elem)), elem,
                                                op == "=" && is_fresh_value_expr(*n.children[1]));
                    {
                        Value* len = B.CreateCall(
                            xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {vptr});
                        Value* in_range = B.CreateAnd(
                            B.CreateICmpSGE(idx, B.getInt64(0)),
                            B.CreateICmpSLT(idx, len));
                        Function* curf = B.GetInsertBlock()->getParent();
                        BasicBlock* del_bb = BasicBlock::Create(ctx, "idx_set_destroy", curf);
                        BasicBlock* set_bb = BasicBlock::Create(ctx, "idx_set_do", curf);
                        B.CreateCondBr(in_range, del_bb, set_bb);
                        B.SetInsertPoint(del_bb);
                        Value* old_raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                            {vptr, idx});
                        destroy_element_slot(old_raw, elem);
                        B.CreateBr(set_bb);
                        B.SetInsertPoint(set_bb);
                    }
                    B.CreateCall(xprt("xprt_vec_set_word", B.getVoidTy(), {opaque_ptr(), B.getInt64Ty(), B.getInt64Ty()}),
                                 {vptr, idx, slot});
                    return load_element(slot, elem);
                }
                std::string name;
                Value* ptr = nullptr;
                Type* t = nullptr;
                std::string lhs_src = static_src_of(lhs);
                if (lhs.kind == NodeKind::Identifier) {
                    name = lhs.value;
                    ptr = lookup(name);
                    if (ptr) t = lookup_type(name);
                    // Captured self / receiver self: assign through place.
                    if (self_forge_.count(name)) {
                        Place fp = gen_place(lhs);
                        if (fp.addr && fp.ty) { ptr = fp.addr; t = fp.ty; }
                    }
                } else if (lhs.kind == NodeKind::MemberExpr) {
                    Place fp = gen_place(lhs);
                    if (!fp.addr || !fp.ty)
                        throw std::runtime_error("cannot assign to `." + lhs.value +
                            "`: the target is not an addressable forge/tuple field on the LLVM backend");
                    ptr = fp.addr; t = fp.ty; name = lhs.value;
                }
                if (!ptr)
                    throw std::runtime_error("assignment target has no storage in the LLVM backend");
                if (t == xpstr_ptr_ty()) {
                    if (const ASTNode* arhs = append_rhs()) {
                        // rhs first (the `+=` evaluation order on
                        // every backend; the pure `s = s + rhs`
                        // form cannot observe the difference).
                        // Ownership of the slot's buffer stays with
                        // the slot: no clone, no release.
                        Value* rhs = arhs->kind == NodeKind::StringLit
                            ? nullptr : gen_expr(*arhs);
                        Value* cur = B.CreateLoad(t, ptr, name);
                        Value* val = rhs
                            ? B.CreateCall(
                                  xprt("xprt_str_append_assign",
                                       xpstr_ptr_ty(),
                                       {xpstr_ptr_ty(), xpstr_ptr_ty()}),
                                  {cur, rhs})
                            : append_value(cur, *arhs);
                        B.CreateStore(val, ptr);
                        return val;
                    }
                }
                Value* rhs = gen_expr(*n.children[1]);
                Value* val = rhs;
                if (op != "=") {
                    if (t->isStructTy())
                        throw std::runtime_error("compound assignment `" + op +
                            "` on a closure/composite value is not supported (sema XP2064)");
                    Value* cur = B.CreateLoad(t, ptr, name);
                    std::string bop = op.substr(0, op.size() - 1);
                    auto ot = n.attrs.find("opty");
                    Value* tv = ot != n.attrs.end() ? typed_binop(bop, ot->second, cur, rhs) : nullptr;
                    if (!tv) {
                        std::string nm = t->isDoubleTy() ? "float" : t->isIntegerTy(64) ? "int" : name_of_llvm(t);
                        tv = nm.empty() ? nullptr : typed_binop(bop, nm, cur, rhs);
                    }
                    if (!tv)
                        throw std::runtime_error("compound assignment `" + op +
                            "` is not supported by the LLVM backend for this operand type");
                    val = tv;
                } else if (!is_fresh_value_expr(*n.children[1]) ||
                           (capsule_depth_ > 0 &&
                            t == xpstr_ptr_ty())) {
                    // A fresh str (literal/concat) allocated
                    // inside a capsule is arena memory: clone
                    // it (heap, via deep_clone_value) before
                    // storing, or it dangles at capsule exit.
                    if (lhs_src.empty() && t == xpstr_ptr_ty()) lhs_src = "str";
                    val = deep_clone_value(coerce_value(val, t), lhs_src);
                } else {
                    mark_temp_transferred_node(n.children[1].get());
                }
                if (op != "=" && t == xpstr_ptr_ty())
                    val = deep_clone_value(coerce_value(val, t), "str");
                val = coerce_value(val, t);
                // Overwriting an owned local destroys its previous
                // value (the new value was computed/cloned first, so
                // self-assignment stays correct). Field targets are
                // not released here: the field may alias a caller's
                // struct through mut_ref/self copy-in.
                if (lhs.kind == NodeKind::Identifier && !self_forge_.count(name))
                    release_owned_slot(ptr);
                B.CreateStore(val, ptr);
                return val;
            }

            case NodeKind::CallExpr: {
                if (n.children.empty()) return B.getInt64(0);
                // `Option__int.Some(42)` — enum variant construction. The
                // callee is a MemberExpr whose object names a registered
                // enum; anything else falls through to normal call handling.
                if (n.children[0] && n.children[0]->kind == NodeKind::MemberExpr &&
                    !n.children[0]->children.empty() && n.children[0]->children[0] &&
                    (n.children[0]->children[0]->kind == NodeKind::Identifier ||
                     n.children[0]->children[0]->kind == NodeKind::PathExpr)) {
                    std::vector<ASTNodePtr> cargs(n.children.begin() + 1, n.children.end());
                    if (Value* ev = gen_enum_construct(n.children[0]->children[0]->value,
                                                       n.children[0]->value, cargs)) {
                        return ev;
                    }
                }
                // Realm::Enum::Variant(args...) path construction.
                if (n.children[0] && n.children[0]->kind == NodeKind::PathExpr) {
                    size_t cc = n.children[0]->value.rfind("::");
                    if (cc != std::string::npos) {
                        std::vector<ASTNodePtr> cargs(n.children.begin() + 1, n.children.end());
                        if (Value* ev = gen_enum_construct(
                                n.children[0]->value.substr(0, cc),
                                n.children[0]->value.substr(cc + 2), cargs))
                            return ev;
                    }
                }
                // Method call on a Vec<T> receiver: `xs.push(x)`, `xs.get(i)`,
                // `xs.len()`. Previously ANY method call fell through to the
                // "unknown callee" fallback below and silently evaluated to
                // 0, so every Vec operation was a no-op that still reported
                // success (len=0, get=0) — a silent miscompile.
                // Map<K, V> / Set<T> receivers dispatch through the same
                // block (runtime hash containers, xprt_hmap_*/xprt_hset_*).
                // The method surface is the converged builtin surface the
                // C++ backends implement in their $coll:/STL mappings;
                // anything outside it is a hard error here, as there.
                if (n.children[0] && n.children[0]->kind == NodeKind::MemberExpr &&
                    !n.children[0]->children.empty() && n.children[0]->children[0]) {
                    // The receiver's source type and container handle,
                    // resolved for a plain variable (`v.push`) and for
                    // a forge-field place (`bag.items.push`) alike: a
                    // field's handle lives inside the struct, so the
                    // method acts on the REAL stored container, exactly
                    // as the C++ backends' field access does. (A call
                    // RESULT as receiver stays unsupported, matching the
                    // other backends' inference limits.)
                    std::string rsrc = static_src_of(*n.children[0]->children[0]);
                    Value* recv_handle = nullptr;
                    if (is_container_src(rsrc)) {
                        recv_handle = gen_expr(*n.children[0]->children[0]);
                        const std::string& mname = n.children[0]->value;
                        if (mname == "push" || mname == "set" ||
                            mname == "add" || mname == "remove" ||
                            mname == "remove_at" || mname == "pop" ||
                            mname == "clear" || mname == "reserve")
                            recv_handle = materialize_container(
                                *n.children[0]->children[0], rsrc, recv_handle);
                    }
                    std::string elem = vec_elem_type(rsrc);
                    if (!elem.empty() && recv_handle) {
                        const std::string& method = n.children[0]->value;
                        Value* vptr = recv_handle;
                        auto idx_arg = [&](size_t i) {
                            Value* v = gen_expr(*n.children[i]);
                            if (!v->getType()->isIntegerTy(64))
                                v = B.CreateSExtOrTrunc(v, B.getInt64Ty());
                            return v;
                        };
                        if (method == "push") {
                            if (n.children.size() != 2)
                                throw std::runtime_error("Vec.push takes exactly 1 argument");
                            Value* item = gen_expr(*n.children[1]);
                            vec_push_inline(vptr, store_element(item, elem,
                                             is_fresh_value_expr(*n.children[1])));
                            return B.getInt64(0);
                        }
                        if (method == "len" || method == "size") {
                            return vec_len_inline(vptr);
                        }
                        if (method == "get" || method == "at") {
                            if (n.children.size() != 2)
                                throw std::runtime_error("Vec.get takes exactly 1 argument");
                            Value* idx = idx_arg(1);
                            Value* raw = vec_get_inline(vptr, idx);
                            return load_element(raw, elem);
                        }
                        if (method == "set") {
                            if (n.children.size() != 3)
                                throw std::runtime_error("Vec.set takes exactly 2 arguments");
                            Value* item = gen_expr(*n.children[2]);
                            Value* slot = store_element(item, elem,
                                                        is_fresh_value_expr(*n.children[2]));
                            Value* sidx = idx_arg(1);
                            {
                                Value* len = B.CreateCall(
                                    xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {vptr});
                                Value* in_range = B.CreateAnd(
                                    B.CreateICmpSGE(sidx, B.getInt64(0)),
                                    B.CreateICmpSLT(sidx, len));
                                Function* curf = B.GetInsertBlock()->getParent();
                                BasicBlock* del_bb = BasicBlock::Create(ctx, "vec_set_destroy", curf);
                                BasicBlock* set_bb = BasicBlock::Create(ctx, "vec_set_do", curf);
                                B.CreateCondBr(in_range, del_bb, set_bb);
                                B.SetInsertPoint(del_bb);
                                Value* old_raw = B.CreateCall(
                                    xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                                    {vptr, sidx});
                                destroy_element_slot(old_raw, elem);
                                B.CreateBr(set_bb);
                                B.SetInsertPoint(set_bb);
                            }
                            B.CreateCall(xprt("xprt_vec_set_word", B.getVoidTy(), {opaque_ptr(), B.getInt64Ty(), B.getInt64Ty()}),
                                         {vptr, sidx,
                                          slot});
                            // Like the C++ backends' assignment
                            // expression, set evaluates to the stored
                            // value.
                            return load_element(slot, elem);
                        }
                        if (method == "clear") {
                            if (type_needs_destroy(elem)) {
                                Value* len = B.CreateCall(
                                    xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {vptr});
                                emit_index_loop(len, [&](Value* i) {
                                    Value* raw = B.CreateCall(
                                        xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                                        {vptr, i});
                                    destroy_element_slot(raw, elem);
                                });
                            }
                            B.CreateCall(xprt("xprt_vec_clear", B.getVoidTy(), {opaque_ptr()}), {vptr});
                            return B.getInt64(0);
                        }
                        if (method == "reserve") {
                            if (n.children.size() != 2)
                                throw std::runtime_error("Vec.reserve takes exactly 1 argument");
                            // Capacity only; xprt_vec_reserve
                            // no-ops on n <= cap (incl. n <= 0).
                            B.CreateCall(xprt("xprt_vec_reserve", B.getVoidTy(),
                                              {opaque_ptr(), B.getInt64Ty()}),
                                         {vptr, idx_arg(1)});
                            return B.getInt64(0);
                        }
                        if (method == "is_empty") {
                            Value* len = B.CreateCall(
                                xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {vptr});
                            return B.CreateICmpEQ(len, B.getInt64(0));
                        }
                        if (method == "remove_at" || method == "pop") {
                            if (method == "pop") {
                                // xprt_vec_pop panics ("Vec.pop: empty
                                // Vec") on an empty Vec — the same message
                                // the C++ backends emit; routing pop
                                // through remove_at(len-1) would report
                                // the wrong operation.
                                Value* rawp = B.CreateCall(
                                    xprt("xprt_vec_pop_word", B.getInt64Ty(), {opaque_ptr()}), {vptr});
                                Value* out = load_element(rawp, elem);
                                destroy_element_slot(rawp, elem);
                                return out;
                            }
                            Value* idx;
                            {
                                if (n.children.size() != 2)
                                    throw std::runtime_error("Vec.remove_at takes exactly 1 argument");
                                idx = idx_arg(1);
                            }
                            Value* raw = B.CreateCall(
                                xprt("xprt_vec_remove_at_word", B.getInt64Ty(),
                                     {opaque_ptr(), B.getInt64Ty()}), {vptr, idx});
                            Value* out = load_element(raw, elem);
                            destroy_element_slot(raw, elem);
                            return out;
                        }
                        if (method == "first" || method == "last") {
                            Value* len = B.CreateCall(
                                xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {vptr});
                            Function* curf = B.GetInsertBlock()->getParent();
                            BasicBlock* empty_bb = BasicBlock::Create(ctx, "vec_first_last_empty", curf);
                            BasicBlock* ok_bb = BasicBlock::Create(ctx, "vec_first_last_ok", curf);
                            B.CreateCondBr(B.CreateICmpEQ(len, B.getInt64(0)), empty_bb, ok_bb);
                            B.SetInsertPoint(empty_bb);
                            B.CreateCall(xprt("xprt_panic", B.getVoidTy(), {xpstr_ptr_ty()}),
                                {make_str_literal(method == "first" ? "Vec.first: empty Vec"
                                                                    : "Vec.last: empty Vec")});
                            B.CreateUnreachable();
                            B.SetInsertPoint(ok_bb);
                            Value* idx = method == "first" ? B.getInt64(0)
                                                           : B.CreateSub(len, B.getInt64(1));
                            Value* raw = B.CreateCall(
                                xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                                {vptr, idx});
                            return load_element(raw, elem);
                        }
                        throw std::runtime_error("Vec has no method '" + method +
                                                 "' in the LLVM backend yet");
                    }
                    if (auto kv = map_kv_type(rsrc); !kv.first.empty() && recv_handle) {
                        const std::string& method = n.children[0]->value;
                        const std::string& kt = kv.first;
                        const std::string& vt = kv.second;
                        if (xphage::fntype::contains_fn_type(kt))
                            throw std::runtime_error("Map key type '" + kt +
                                "' contains a closure: closures cannot be Map keys (sema XP2064)");
                        if (is_float_key(kt))
                            throw std::runtime_error("Map key type '" + kt +
                                "' is not supported (keys are int-family, bool, char, or str)");
                        Value* hptr = recv_handle;
                        auto key_slot = [&](size_t i) {
                            return store_element(gen_expr(*n.children[i]), kt,
                                                 is_fresh_value_expr(*n.children[i]));
                        };
                        // Lookup keys are borrowed: no retain/clone
                        // ownership is transferred to the map, so use
                        // the raw slot and free a composite key's
                        // temporary box once the lookup is done.
                        auto key_slot_raw = [&](size_t i) {
                            return store_element_raw(gen_expr(*n.children[i]), kt);
                        };
                        auto free_raw_key = [&](Value* ks, size_t i = 1) {
                            // A fresh lookup key (literal, call
                            // result, spawn) is a temporary this
                            // expression owns: destroy it. A
                            // borrowed key only frees its
                            // composite lookup box.
                            if (i < n.children.size() && n.children[i] &&
                                is_fresh_value_expr(*n.children[i])) {
                                // Destroyed here; the statement
                                // temp tracker must not repeat it.
                                mark_temp_transferred_node(n.children[i].get());
                                destroy_element_slot(ks, kt);
                            }
                            else if (is_composite_src(kt))
                                B.CreateCall(xprt("free", B.getVoidTy(), {opaque_ptr()}),
                                             {B.CreateIntToPtr(ks, opaque_ptr())});
                        };
                        if (method == "set") {
                            if (n.children.size() != 3)
                                throw std::runtime_error("Map.set takes exactly 2 arguments");
                            Value* ks = key_slot(1);
                            Value* vs = store_element(gen_expr(*n.children[2]), vt,
                                                      is_fresh_value_expr(*n.children[2]));
                            Value* had = B.CreateCall(
                                xprt("xprt_hmap_has", B.getInt32Ty(),
                                     {opaque_ptr(), B.getInt64Ty()}), {hptr, ks});
                            Function* curf = B.GetInsertBlock()->getParent();
                            BasicBlock* over_bb = BasicBlock::Create(ctx, "map_overwrite", curf);
                            BasicBlock* set_bb = BasicBlock::Create(ctx, "map_set", curf);
                            B.CreateCondBr(B.CreateICmpNE(had, B.getInt32(0)), over_bb, set_bb);
                            B.SetInsertPoint(over_bb);
                            {
                                Value* old_vs = B.CreateCall(
                                    xprt("xprt_hmap_get", B.getInt64Ty(),
                                         {opaque_ptr(), B.getInt64Ty()}), {hptr, ks});
                                destroy_element_slot(old_vs, vt);
                            }
                            B.CreateBr(set_bb);
                            B.SetInsertPoint(set_bb);
                            B.CreateCall(xprt("xprt_hmap_set", B.getVoidTy(),
                                              {opaque_ptr(), B.getInt64Ty(), B.getInt64Ty()}),
                                         {hptr, ks, vs});
                                                        {
                                // On overwrite the runtime kept the
                                // original key slot; destroy our
                                // cloned key now that set has hashed it.
                                Function* curf2 = B.GetInsertBlock()->getParent();
                                BasicBlock* key_bb = BasicBlock::Create(ctx, "map_key_destroy", curf2);
                                BasicBlock* done_bb = BasicBlock::Create(ctx, "map_set_done", curf2);
                                B.CreateCondBr(B.CreateICmpNE(had, B.getInt32(0)), key_bb, done_bb);
                                B.SetInsertPoint(key_bb);
                                destroy_element_slot(ks, kt);
                                B.CreateBr(done_bb);
                                B.SetInsertPoint(done_bb);
                            }
                            return load_element(vs, vt);
                        }
                        if (method == "get") {
                            if (n.children.size() != 2)
                                throw std::runtime_error("Map.get takes exactly 1 argument");
                            // xprt_hmap_get panics on a missing key —
                            // Map.get's contract on every backend.
                            Value* ks = key_slot_raw(1);
                            Value* raw = B.CreateCall(
                                xprt("xprt_hmap_get", B.getInt64Ty(),
                                     {opaque_ptr(), B.getInt64Ty()}), {hptr, ks});
                            Value* out = load_element(raw, vt);
                            free_raw_key(ks);
                            return out;
                        }
                        if (method == "get_or") {
                            if (n.children.size() != 3)
                                throw std::runtime_error("Map.get_or takes exactly 2 arguments");
                            Value* ks = key_slot_raw(1);
                            Value* dflt = store_element(gen_expr(*n.children[2]), vt,
                                                        is_fresh_value_expr(*n.children[2]));
                            Value* raw = B.CreateCall(
                                xprt("xprt_hmap_get_or", B.getInt64Ty(),
                                     {opaque_ptr(), B.getInt64Ty(), B.getInt64Ty()}),
                                {hptr, ks, dflt});
                            Value* out = load_element(raw, vt);
                            // The default clone is only consumed when
                            // the key is absent; when present it is a
                            // temporary we still own.
                            destroy_element_slot(dflt, vt);
                            free_raw_key(ks);
                            return out;
                        }
                        if (method == "has") {
                            Value* ks = key_slot_raw(1);
                            Value* r = B.CreateCall(
                                xprt("xprt_hmap_has", B.getInt32Ty(),
                                     {opaque_ptr(), B.getInt64Ty()}), {hptr, ks});
                            free_raw_key(ks);
                            return B.CreateICmpNE(r, B.getInt32(0));
                        }
                        if (method == "remove") {
                            Value* ks = key_slot_raw(1);
                            // Record the stored key slot before the
                            // remove drops it, destroy it after.
                            Value* keys_snap = nullptr;
                            std::pair<Value*, Value*> stored_key{
                                B.getInt1(false), B.getInt64(0)};
                            if (type_needs_destroy(kt)) {
                                keys_snap = B.CreateCall(
                                    xprt("xprt_hmap_keys", opaque_ptr(), {opaque_ptr()}), {hptr});
                                stored_key = find_stored_slot(keys_snap, ks, kt);
                            }
                            Value* had = B.CreateCall(
                                xprt("xprt_hmap_has", B.getInt32Ty(),
                                     {opaque_ptr(), B.getInt64Ty()}), {hptr, ks});
                            Function* curf = B.GetInsertBlock()->getParent();
                            BasicBlock* del_bb = BasicBlock::Create(ctx, "map_remove_destroy", curf);
                            BasicBlock* done_bb = BasicBlock::Create(ctx, "map_remove_done", curf);
                            B.CreateCondBr(B.CreateICmpNE(had, B.getInt32(0)), del_bb, done_bb);
                            B.SetInsertPoint(del_bb);
                            {
                                Value* old_vs = B.CreateCall(
                                    xprt("xprt_hmap_get", B.getInt64Ty(),
                                         {opaque_ptr(), B.getInt64Ty()}), {hptr, ks});
                                destroy_element_slot(old_vs, vt);
                            }
                            B.CreateBr(done_bb);
                            B.SetInsertPoint(done_bb);
                            Value* r = B.CreateCall(
                                xprt("xprt_hmap_remove", B.getInt32Ty(),
                                     {opaque_ptr(), B.getInt64Ty()}), {hptr, ks});
                            destroy_found_slot(stored_key, kt);
                            if (keys_snap)
                                B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {keys_snap});
                            free_raw_key(ks);
                            return B.CreateZExt(r, B.getInt64Ty());
                        }
                        if (method == "len" || method == "size") {
                            return B.CreateCall(
                                xprt("xprt_hmap_len", B.getInt64Ty(), {opaque_ptr()}), {hptr});
                        }
                        if (method == "clear") {
                            if (type_needs_destroy(kt)) {
                                Value* keys = B.CreateCall(
                                    xprt("xprt_hmap_keys", opaque_ptr(), {opaque_ptr()}), {hptr});
                                Value* klen = B.CreateCall(
                                    xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {keys});
                                emit_index_loop(klen, [&](Value* i) {
                                    Value* raw = B.CreateCall(
                                        xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                                        {keys, i});
                                    destroy_element_slot(raw, kt);
                                });
                                B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {keys});
                            }
                            if (type_needs_destroy(vt)) {
                                Value* vals = B.CreateCall(
                                    xprt("xprt_hmap_values", opaque_ptr(), {opaque_ptr()}), {hptr});
                                Value* len = B.CreateCall(
                                    xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {vals});
                                emit_index_loop(len, [&](Value* i) {
                                    Value* raw = B.CreateCall(
                                        xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                                        {vals, i});
                                    destroy_element_slot(raw, vt);
                                });
                                B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {vals});
                            }
                            B.CreateCall(xprt("xprt_hmap_clear", B.getVoidTy(), {opaque_ptr()}), {hptr});
                            return B.getInt64(0);
                        }
                        if (method == "is_empty") {
                            Value* len = B.CreateCall(
                                xprt("xprt_hmap_len", B.getInt64Ty(), {opaque_ptr()}), {hptr});
                            return B.CreateICmpEQ(len, B.getInt64(0));
                        }
                        if (method == "keys") {
                            return owned_snapshot(B.CreateCall(
                                xprt("xprt_hmap_keys", opaque_ptr(), {opaque_ptr()}), {hptr}), kt);
                        }
                        if (method == "values") {
                            return owned_snapshot(B.CreateCall(
                                xprt("xprt_hmap_values", opaque_ptr(), {opaque_ptr()}), {hptr}), vt);
                        }
                        throw std::runtime_error("Map has no method '" + method +
                                                 "' in the LLVM backend yet");
                    }
                    if (std::string se = set_elem_type(rsrc); !se.empty() && recv_handle) {
                        const std::string& method = n.children[0]->value;
                        if (xphage::fntype::contains_fn_type(se))
                            throw std::runtime_error("Set element type '" + se +
                                "' contains a closure: closures cannot be Set elements (sema XP2064)");
                        if (is_float_key(se))
                            throw std::runtime_error("Set element type '" + se +
                                "' is not supported (elements are int-family, bool, char, or str)");
                        Value* hptr = recv_handle;
                        auto elem_slot = [&](size_t i) {
                            return store_element(gen_expr(*n.children[i]), se,
                                                 is_fresh_value_expr(*n.children[i]));
                        };
                        auto elem_slot_raw = [&](size_t i) {
                            return store_element_raw(gen_expr(*n.children[i]), se);
                        };
                        auto free_raw_elem = [&](Value* ks, size_t i = 1) {
                            if (i < n.children.size() && n.children[i] &&
                                is_fresh_value_expr(*n.children[i])) {
                                mark_temp_transferred_node(n.children[i].get());
                                destroy_element_slot(ks, se);
                            }
                            else if (is_composite_src(se))
                                B.CreateCall(xprt("free", B.getVoidTy(), {opaque_ptr()}),
                                             {B.CreateIntToPtr(ks, opaque_ptr())});
                        };
                        if (method == "add") {
                            if (n.children.size() != 2)
                                throw std::runtime_error("Set.add takes exactly 1 argument");
                            Value* es = elem_slot(1);
                            Value* r = B.CreateCall(
                                xprt("xprt_hset_add", B.getInt32Ty(),
                                     {opaque_ptr(), B.getInt64Ty()}), {hptr, es});
                            // Duplicate add: the set kept its original
                            // element; destroy the clone we made.
                            Function* curf = B.GetInsertBlock()->getParent();
                            BasicBlock* dup_bb = BasicBlock::Create(ctx, "set_add_dup", curf);
                            BasicBlock* done_bb = BasicBlock::Create(ctx, "set_add_done", curf);
                            B.CreateCondBr(B.CreateICmpEQ(r, B.getInt32(0)), dup_bb, done_bb);
                            B.SetInsertPoint(dup_bb);
                            destroy_element_slot(es, se);
                            B.CreateBr(done_bb);
                            B.SetInsertPoint(done_bb);
                            return B.CreateICmpNE(r, B.getInt32(0));
                        }
                        if (method == "has") {
                            Value* es = elem_slot_raw(1);
                            Value* r = B.CreateCall(
                                xprt("xprt_hset_has", B.getInt32Ty(),
                                     {opaque_ptr(), B.getInt64Ty()}), {hptr, es});
                            free_raw_elem(es);
                            return B.CreateICmpNE(r, B.getInt32(0));
                        }
                        if (method == "remove") {
                            Value* es = elem_slot_raw(1);
                            // Record the stored element slot before
                            // the remove drops it, destroy after.
                            Value* elems_snap = nullptr;
                            std::pair<Value*, Value*> stored_elem{
                                B.getInt1(false), B.getInt64(0)};
                            if (type_needs_destroy(se)) {
                                elems_snap = B.CreateCall(
                                    xprt("xprt_hset_to_vec", opaque_ptr(), {opaque_ptr()}), {hptr});
                                stored_elem = find_stored_slot(elems_snap, es, se);
                            }
                            Value* r = B.CreateCall(
                                xprt("xprt_hset_remove", B.getInt32Ty(),
                                     {opaque_ptr(), B.getInt64Ty()}), {hptr, es});
                            destroy_found_slot(stored_elem, se);
                            if (elems_snap)
                                B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {elems_snap});
                            free_raw_elem(es);
                            return B.CreateZExt(r, B.getInt64Ty());
                        }
                        if (method == "len" || method == "size") {
                            return B.CreateCall(
                                xprt("xprt_hset_len", B.getInt64Ty(), {opaque_ptr()}), {hptr});
                        }
                        if (method == "clear") {
                            if (type_needs_destroy(se)) {
                                Value* elems = B.CreateCall(
                                    xprt("xprt_hset_to_vec", opaque_ptr(), {opaque_ptr()}), {hptr});
                                Value* len = B.CreateCall(
                                    xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {elems});
                                emit_index_loop(len, [&](Value* i) {
                                    Value* raw = B.CreateCall(
                                        xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                                        {elems, i});
                                    destroy_element_slot(raw, se);
                                });
                                B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {elems});
                            }
                            B.CreateCall(xprt("xprt_hset_clear", B.getVoidTy(), {opaque_ptr()}), {hptr});
                            return B.getInt64(0);
                        }
                        if (method == "is_empty") {
                            Value* len = B.CreateCall(
                                xprt("xprt_hset_len", B.getInt64Ty(), {opaque_ptr()}), {hptr});
                            return B.CreateICmpEQ(len, B.getInt64(0));
                        }
                        if (method == "to_vec") {
                            return owned_snapshot(B.CreateCall(
                                xprt("xprt_hset_to_vec", opaque_ptr(), {opaque_ptr()}), {hptr}), se);
                        }
                        throw std::runtime_error("Set has no method '" + method +
                                                 "' in the LLVM backend yet");
                    }
                }
                std::string fname;
                if (n.children[0]->kind == NodeKind::Identifier) {
                    fname = n.children[0]->value;
                } else if (n.children[0]->kind == NodeKind::PathExpr) {
                    // A qualified realm call (`Geometry::length_sq(v)`)
                    // — the parser already assembles the full
                    // "Realm::name" string directly onto the PathExpr
                    // node's own value (see parse_primary's
                    // COLON_COLON loop, and ir_lower.cpp's identical
                    // handling of this same node kind, which this
                    // mirrors), and gen_pulse/gen_module already
                    // declare a realm-nested pulse's LLVM Function
                    // under that exact qualified name (see RealmDecl's
                    // own fix below). Previously unhandled here
                    // entirely — fname stayed empty and this always
                    // fell through to the `!fn` "return B.getInt64(0)"
                    // fallback below, explaining why every qualified
                    // call always evaluated to 0 with no error at all.
                    fname = n.children[0]->value;
                }
                // A bare name imported via `use Realm::name` resolves
                // to its qualified name — e.g. `circle_area(2.0)`
                // after `use Geometry::circle_area` needs to look up
                // the Function actually declared as
                // "Geometry::circle_area" (per RealmDecl's own
                // qualification), not a nonexistent bare
                // "circle_area". Checked only when the direct/
                // unqualified lookup below would otherwise fail
                // (lookup_fn/M.getFunction(fname) first, alias as a
                // fallback) so an ordinary same-name local function
                // (if one somehow existed) would still take priority
                // over an alias — matching ir_lower.cpp's identical
                // alias-as-fallback ordering for Identifier lowering.
                // `panic(msg)`: the always-available abort primitive (see the C++
                // backends' `panic`). Lowered to the runtime's xprt_panic, which
                // prints to stderr and exits with status 101.
                if (fname == "panic" && !lookup_fn("panic") && n.children.size() == 2) {
                    Value* m = gen_expr(*n.children[1]);
                    B.CreateCall(xprt("xprt_panic", B.getVoidTy(), {xpstr_ptr_ty()}), {m});
                    return B.getInt64(0);
                }
                // `obj.method(args)` on a forge place: call `Forge__method`
                // with the object's ADDRESS as the receiver (a method mutates
                // the real object, never a copy). Receivers that are not
                // plain places fall through to the explicit "not supported"
                // diagnostic below; Vec methods and enum construction were
                // already handled above.
                if (n.children[0]->kind == NodeKind::MemberExpr && !n.children[0]->children.empty() &&
                    n.children[0]->children[0]) {
                    const ASTNode& callee = *n.children[0];
                    Place rp = gen_place(*callee.children[0]);
                    std::string recv_forge = rp.forge;
                    if (recv_forge.empty())
                        recv_forge = base_type_name(static_src_of(*callee.children[0]));
                    if (!recv_forge.empty() && forge_types.count(recv_forge)) {
                        if (!rp.addr) {
                            // Call-result / spawn receiver: materialise a temp.
                            Value* rv = coerce_value(gen_expr(*callee.children[0]),
                                                     forge_types.at(recv_forge));
                            rp.addr = entry_alloca(forge_types.at(recv_forge), "recv.tmp");
                            B.CreateStore(rv, rp.addr);
                            rp.forge = recv_forge;
                        }
                        std::string mname = rp.forge + "__" + callee.value;
                        Function* mf = lookup_fn(mname);
                        if (!mf) mf = M.getFunction(mname);
                        if (mf) {
                            std::vector<Value*> margs = { rp.addr };
                            for (size_t i = 1; i < n.children.size(); i++) {
                                if (!n.children[i]) continue;
                                if (Type* sty = byref_struct_at(mf, margs.size())) {
                                    margs.push_back(gen_byref_arg(*n.children[i], sty));
                                    continue;
                                }
                                Value* a = maybe_clone_own_arg(
                                    n.children[i].get(),
                                    param_src_of(mf, margs.size()),
                                    gen_expr(*n.children[i]));
                                if (margs.size() < mf->arg_size())
                                    a = coerce_value(a, mf->getFunctionType()->getParamType((unsigned)margs.size()));
                                margs.push_back(a);
                            }
                            Value* mr = B.CreateCall(mf, margs);
                            {
                                std::vector<const ASTNode*> anodes;
                                for (size_t i = 1; i < n.children.size(); i++)
                                    anodes.push_back(n.children[i].get());
                                transfer_own_args(mf, anodes, 1);
                            }
                            return mf->getReturnType()->isVoidTy() ? (Value*)B.getInt64(0) : mr;
                        }
                    }
                }
                // Closure call: callee value has a function type. After
                // enum/collection/forge-method dispatch (a real method
                // wins over a same-named closure field), before plain
                // pulse lookup (a local closure shadows a pulse name).
                {
                    std::string csrc = static_src_of(*n.children[0]);
                    if (is_fn_src(csrc)) {
                        std::vector<const ASTNode*> cargs;
                        for (size_t i = 1; i < n.children.size(); i++)
                            if (n.children[i]) cargs.push_back(n.children[i].get());
                        return gen_closure_call(*n.children[0], cargs, csrc);
                    }
                }
                Function* fn = lookup_fn(fname);
                if (!fn) fn = M.getFunction(fname);
                if (!fn) {
                    auto uit = use_aliases.find(fname);
                    if (uit != use_aliases.end()) {
                        // lookup_fn first, not M.getFunction directly
                        // — see gen_pulse's own def_fn(name, fn) call:
                        // every pulse's Function is actually created
                        // TWICE (once as an empty forward-declaration
                        // in Pass 2 below, keeping the clean symbol
                        // name; once for real, with its body, in
                        // gen_pulse itself — LLVM auto-suffixes the
                        // second Function::Create's name on collision,
                        // e.g. "Geometry::circle_area.2"), and
                        // def_fn's scope-tracked registry is what gets
                        // updated to point at the SECOND, real one.
                        // M.getFunction(qualified_name) would instead
                        // find the module's first-registered (empty,
                        // Pass-2) declaration directly, bypassing that
                        // update entirely — caught by testing: the
                        // direct-PathExpr-call path above already got
                        // this right by using lookup_fn first, but
                        // this use_aliases fallback initially didn't,
                        // and produced a real, distinct link failure
                        // ("undefined reference to Geometry::circle_area")
                        // rather than a wrong answer, since the
                        // empty Pass-2 declaration this found really
                        // has no body to link against at all.
                        fn = lookup_fn(uit->second);
                        if (!fn) fn = M.getFunction(uit->second);
                    }
                }
                if (!fn) {
                    // A call whose callee is `obj.method` reaches here when no
                    // dispatch above claimed it (Vec methods and enum
                    // construction are handled earlier). impl methods ARE
                    // generated as functions, but a CALL to one is not lowered
                    // yet (self-pointer passing is unimplemented), so this
                    // used to fall through to a constant 0: the program
                    // compiled, linked, ran, and printed a wrong answer. Fail
                    // loudly instead.
                    if (n.children[0]->kind == NodeKind::MemberExpr) {
                        std::string mname = n.children[0]->value;
                        throw std::runtime_error("method call `." + mname +
                            "(...)` is not supported by the LLVM backend yet (only Vec methods and "
                            "enum construction are); use --backend=transpiler or --backend=xil");
                    }
                    // A plain name that resolved to nothing: not a declared pulse,
                    // not a builtin the backend lowers, not an import alias.
                    // This used to evaluate to a constant 0 — the program
                    // compiled and ran and used 0 as the call's result (e.g. an
                    // un-specialized generic call, or a stdlib function this
                    // backend has no implementation of). Say so instead.
                    throw std::runtime_error("call to `" + fname + "` could not be resolved by the LLVM backend "
                        "(not a declared pulse, and not a runtime function this backend provides)");
                }

                {
                    // EchoAgg<T> intrinsics (library/task/task.xh):
                    // box deep-copies into a heap slot named by an
                    // int handle; unbox deep-copies out; box_free
                    // destroys the boxed original and releases it.
                    std::string cname = fn->getName().str();
                    if (cname.rfind("xp_agg_box__", 0) == 0 ||
                        cname.rfind("xp_agg_unbox__", 0) == 0 ||
                        cname.rfind("xp_agg_box_free__", 0) == 0) {
                        auto strip_ref = [](std::string t) {
                            if (t.compare(0, 8, "mut_ref ") == 0) return t.substr(8);
                            if (t.compare(0, 4, "ref ") == 0) return t.substr(4);
                            return t;
                        };
                        Value* a0 = gen_expr(*n.children[1]);
                        if (cname.rfind("xp_agg_box__", 0) == 0 &&
                            cname.rfind("xp_agg_box_free__", 0) != 0) {
                            std::string t = fn_param_src_[cname][0];
                            Value* clone = deep_clone_value(
                                coerce_value(a0, xp_type(t)), t);
                            uint64_t sz = M.getDataLayout()
                                .getTypeAllocSize(xp_type(t));
                            Value* slot = B.CreateCall(
                                xprt("xprt_env_alloc", opaque_ptr(),
                                     {B.getInt64Ty()}),
                                {B.getInt64(sz)}, "aggbox");
                            B.CreateStore(clone, slot);
                            return B.CreatePtrToInt(slot, B.getInt64Ty());
                        }
                        if (cname.rfind("xp_agg_unbox__", 0) == 0) {
                            std::string t = fn_ret_src_[cname];
                            Value* slot = B.CreateIntToPtr(
                                coerce_value(a0, B.getInt64Ty()),
                                opaque_ptr());
                            Value* v = B.CreateLoad(xp_type(t), slot);
                            return deep_clone_value(v, t);
                        }
                        std::string t = strip_ref(fn_param_src_[cname][1]);
                        Value* slot = B.CreateIntToPtr(
                            coerce_value(a0, B.getInt64Ty()), opaque_ptr());
                        Value* v = B.CreateLoad(xp_type(t), slot);
                        destroy_value(v, t);
                        B.CreateCall(xprt("xprt_env_release", B.getVoidTy(),
                                          {opaque_ptr()}), {slot});
                        return B.getInt64(0);
                    }
                }
                {
                    auto shf = extern_shapes.find(fn->getName().str());
                    if (shf != extern_shapes.end() && shf->second.struct_ffi)
                        return gen_extern_struct_call(fn, shf->second, n);
                }
                std::vector<Value*> args;
                for (size_t i = 1; i < n.children.size(); i++) {
                    if (!n.children[i]) continue;
                    // A by-reference forge parameter receives the
                    // ADDRESS of the caller's struct, not a copy of it.
                    if (Type* sty = byref_struct_at(fn, i - 1)) {
                        args.push_back(gen_byref_arg(*n.children[i], sty));
                        continue;
                    }
                    Value* arg = maybe_clone_own_arg(
                        n.children[i].get(), param_src_of(fn, i - 1),
                        gen_expr(*n.children[i]));
                    {
                        auto shc = extern_shapes.find(fn->getName().str());
                        if (shc != extern_shapes.end() &&
                            i - 1 < shc->second.closure_param.size() &&
                            shc->second.closure_param[i - 1]) {
                            // Box the fat {fn, env} closure value for
                            // the C ABI: heap box via xprt_env_alloc,
                            // env retained into it. The callee retains
                            // the box and releases that retain when
                            // done (task_spawn / task_with_lock do);
                            // an empty closure boxes a null fn, which
                            // the xprt task primitives panic on.
                            Value* cv = coerce_value(arg, closure_ty());
                            Value* box = B.CreateCall(
                                xprt("xprt_env_alloc", opaque_ptr(),
                                     {B.getInt64Ty()}),
                                {B.getInt64(16)}, "task.box");
                            B.CreateStore(B.CreateExtractValue(cv, {0}), box);
                            Value* env_slot = B.CreateGEP(
                                B.getInt8Ty(), box, {B.getInt64(8)});
                            B.CreateStore(B.CreateExtractValue(cv, {1}),
                                          env_slot);
                            B.CreateCall(
                                xprt("xprt_env_retain", B.getVoidTy(),
                                     {opaque_ptr()}),
                                {B.CreateExtractValue(cv, {1})});
                            args.push_back(box);
                            continue;
                        }
                    }
                    if (i - 1 < fn->arg_size())
                        arg = coerce_value(arg, fn->getFunctionType()->getParamType(i-1));
                    // extern "C": an XPhage `str` is an XpStr*, C wants `const char*`
                    auto sh = extern_shapes.find(fn->getName().str());
                    if (sh != extern_shapes.end() && i - 1 < sh->second.str_param.size() &&
                        sh->second.str_param[i - 1] && arg->getType()->isPointerTy())
                        arg = B.CreateCall(xprt("xprt_str_cstr", B.getPtrTy(), {xpstr_ptr_ty()}), {arg});
                    args.push_back(arg);
                }
                Value* call = B.CreateCall(fn, args);
                {
                    std::vector<const ASTNode*> anodes;
                    for (size_t i = 1; i < n.children.size(); i++)
                        anodes.push_back(n.children[i].get());
                    transfer_own_args(fn, anodes, 0);
                }
                if (fn->getReturnType()->isVoidTy()) return B.getInt64(0);
                // ... and a returned `const char*` becomes an XPhage str
                auto shr = extern_shapes.find(fn->getName().str());
                if (shr != extern_shapes.end() && shr->second.str_ret)
                    return B.CreateCall(xprt("xprt_str_new", xpstr_ptr_ty(), {B.getPtrTy()}), {call});
                return call;
            }

            case NodeKind::CastExpr: {
                if (n.children.empty()) return B.getInt64(0);
                if (is_fn_src(static_src_of(*n.children[0])) || is_fn_src(n.extra) ||
                    is_tuple_src(n.extra))
                    throw std::runtime_error("cast to/from a closure or tuple type '" + n.extra +
                        "' is not supported (sema XP2064) in the LLVM backend");
                Value* v  = gen_expr(*n.children[0]);
                if (v->getType()->isStructTy())
                    throw std::runtime_error("cast of a closure/composite value is not supported "
                                             "(sema XP2064) in the LLVM backend");
                Type*  to = xp_type(n.extra);
                if (v->getType() == to) return v;
                // Raw-pointer casts need ptrtoint/inttoptr: the generic
                // path below emitted an invalid bitcast for ptr->int
                // (module verify error, then a segfault at runtime).
                if (v->getType()->isPointerTy() && to->isIntegerTy())
                    return B.CreatePtrToInt(v, to);
                if (v->getType()->isIntegerTy() && to->isPointerTy())
                    return B.CreateIntToPtr(v, to);
                if (to->isIntegerTy() || to->isFloatingPointTy()) {
                    auto f = n.attrs.find("from");
                    std::string from = f != n.attrs.end() ? f->second : name_of_llvm(v->getType());
                    return convert_numeric(v, from, n.extra);
                }
                return B.CreateBitCast(v, to);
            }

            case NodeKind::PipelineExpr: {
                // expr |> fn  →  fn(expr); expr |> closure likewise.
                if (n.children.size() < 2 || !n.children[0] || !n.children[1])
                    throw std::runtime_error("malformed pipeline expression in the LLVM backend");
                Value* arg = gen_expr(*n.children[0]);
                const ASTNode& target = *n.children[1];
                std::string tsrc = static_src_of(target);
                if (is_fn_src(tsrc))
                    return gen_closure_call(target, {}, tsrc, arg, n.children[0].get());
                std::string fn_name;
                if (target.kind == NodeKind::Identifier || target.kind == NodeKind::PathExpr)
                    fn_name = target.value;
                Function* fn = fn_name.empty() ? nullptr : lookup_fn(fn_name);
                if (!fn && !fn_name.empty()) {
                    auto uit = use_aliases.find(fn_name);
                    if (uit != use_aliases.end()) fn = lookup_fn(uit->second);
                }
                if (!fn)
                    throw std::runtime_error("pipeline target `" + fn_name +
                        "` could not be resolved by the LLVM backend");
                if (Type* sty = byref_struct_at(fn, 0))
                    arg = gen_byref_arg(*n.children[0], sty);
                else if (fn->arg_size() > 0)
                    arg = coerce_value(
                        maybe_clone_own_arg(n.children[0].get(),
                                            param_src_of(fn, 0), arg),
                        fn->getFunctionType()->getParamType(0));
                Value* r = B.CreateCall(fn, {arg});
                transfer_own_args(fn, {n.children[0].get()}, 0);
                return fn->getReturnType()->isVoidTy() ? (Value*)B.getInt64(0) : r;
            }

            case NodeKind::ProcExpr: {
                if (n.children.empty()) return make_str_literal("");
                Value* cmd = gen_expr(*n.children[0]);
                // If cmd is XpStr*, get cstr
                FunctionCallee cstr_fn = xprt("xprt_str_cstr", opaque_ptr(),
                                              {xpstr_ptr_ty()});
                Value* cstr = B.CreateCall(cstr_fn, {cmd});
                FunctionCallee proc_fn = xprt("xprt_proc", xpstr_ptr_ty(),
                                              {opaque_ptr()});
                return B.CreateCall(proc_fn, {cstr});
            }

            case NodeKind::EnvExpr: {
                Value* key = make_cstr(n.value);
                FunctionCallee env_fn = xprt("xprt_env_get", xpstr_ptr_ty(),
                                             {opaque_ptr()});
                return B.CreateCall(env_fn, {key});
            }

            case NodeKind::PropagateExpr:
                return gen_propagate(n);

            case NodeKind::AwaitExpr: {
                if (n.children.empty()) return B.getInt64(0);
                // std::future<T>::get() equivalent — call as regular function for now
                // Full async requires coroutine support (Phase 6+)
                return gen_expr(*n.children[0]);
            }

            case NodeKind::IndexExpr: {
                // `v[i]` is exactly `v.get(i)` for a Vec receiver —
                // including the bounds contract (xprt_vec_get_word panics on
                // an out-of-range or negative index, identically on
                // every backend). Any other receiver is a hard error.
                if (n.children.size() != 2 || !n.children[0] || !n.children[1])
                    throw std::runtime_error("[] indexing is only supported on a Vec "
                                             "(use .get(i)); for str use byte_at/char_at/slice");
                std::string elem = vec_elem_type(static_src_of(*n.children[0]));
                if (elem.empty())
                    throw std::runtime_error("[] indexing is only supported on Vec "
                                             "(use .get(i)); for str use byte_at/char_at/slice");
                Value* vptr = gen_expr(*n.children[0]);
                Value* idx = gen_expr(*n.children[1]);
                if (!idx->getType()->isIntegerTy(64))
                    idx = B.CreateSExtOrTrunc(idx, B.getInt64Ty());
                Value* raw = vec_get_inline(vptr, idx);
                return load_element(raw, elem);
            }

            case NodeKind::MemberExpr: {
                if (n.children.empty()) return B.getInt64(0);
                // `Option__int.None` / `Color.Green` — a fieldless variant
                // used as a value. Only when the object is an Identifier
                // naming a registered enum AND no variable of that name
                // shadows it.
                if (n.children[0] &&
                    (n.children[0]->kind == NodeKind::Identifier ||
                     n.children[0]->kind == NodeKind::PathExpr) &&
                    enum_types.count(resolve_type_name(n.children[0]->value)) &&
                    !lookup(n.children[0]->value)) {
                    if (Value* ev = gen_enum_construct(n.children[0]->value, n.value, {})) return ev;
                }
                // A field of a forge place — `r.val`, `self.n`, `h.c.n`,
                // `b.items.len`: resolved through gen_place so nested access
                // and `self` work. (Previously only `ident.field` was
                // understood; anything deeper silently evaluated to 0.)
                {
                    Place fp = gen_place(n);
                    if (fp.addr && fp.ty) return B.CreateLoad(fp.ty, fp.addr);
                }
                // Tuple element / forge field of a non-place value
                // (call result, spawn, closure result...): evaluate the
                // base struct value and extract.
                {
                    std::string bsrc = static_src_of(*n.children[0]);
                    if (!n.value.empty() && std::isdigit((unsigned char)n.value[0]) &&
                        is_tuple_src(bsrc)) {
                        auto elems = tuple_elem_types(bsrc);
                        unsigned idx = (unsigned)std::stoul(n.value);
                        if (idx >= elems.size())
                            throw std::runtime_error("tuple index ." + n.value + " is out of range in the LLVM backend");
                        Value* bv = coerce_value(gen_expr(*n.children[0]), xp_type(bsrc));
                        return B.CreateExtractValue(bv, {idx});
                    }
                    std::string base = base_type_name(bsrc);
                    auto fit = forge_fields.find(base);
                    if (fit != forge_fields.end() && forge_types.count(base)) {
                        for (size_t i = 0; i < fit->second.size(); i++) {
                            if (fit->second[i] == n.value) {
                                StructType* sty = forge_types.at(base);
                                Value* bv = coerce_value(gen_expr(*n.children[0]), sty);
                                return B.CreateExtractValue(bv, {(unsigned)i});
                            }
                        }
                    }
                }
                if (is_fn_src(static_src_of(*n.children[0])))
                    throw std::runtime_error("member access `." + n.value +
                        "` on a closure is not supported (sema XP2067) in the LLVM backend");
                if (n.children[0]->kind != NodeKind::Identifier)
                    throw std::runtime_error("member access `." + n.value +
                        "` on a value that is not an addressable forge place is not supported by the "
                        "LLVM backend; use --backend=transpiler or --backend=xil");
                // Handle flux.get()
                std::string obj_name;
                if (n.children[0]->kind == NodeKind::Identifier)
                    obj_name = n.children[0]->value;
                Value* ptr = lookup(obj_name);
                if (!ptr)
                    throw std::runtime_error("member access `." + n.value + "` on `" + obj_name +
                        "` has no storage in the LLVM backend");
                Type*  t   = lookup_type(obj_name);
                Value* obj = B.CreateLoad(t, ptr, obj_name);
                // For forge structs. forge_fields/forge_types are
                // keyed by the forge's own declared name (e.g.
                // "Result"), NOT by the variable name (e.g. "r") — the
                // old `forge_fields.count(obj_name)` here checked the
                // variable name directly against that map, which can
                // never match (a real, previously-undetected bug:
                // every field access silently fell through to
                // `return obj` — the whole loaded struct value's raw
                // bit pattern — instead of the actual field; caught by
                // running the golden suite against real generated
                // output, where `f"val={r.val}"` printed a garbage-
                // looking large integer instead of the real field
                // value). Resolve the variable's actual forge type
                // name first — StructType::getName() recovers it from
                // the "forge." prefix gen_forge names every forge
                // struct type with — then look up forge_fields/
                // forge_types by THAT name.
                std::string forge_name;
                if (auto* st = dyn_cast<StructType>(t)) {
                    llvm::StringRef sn = st->getName();
                    if (sn.starts_with("forge.")) forge_name = sn.substr(6).str();
                }
                if (!forge_name.empty() && forge_fields.count(forge_name)) {
                    auto& fields = forge_fields.at(forge_name);
                    for (size_t i = 0; i < fields.size(); i++) {
                        if (fields[i] == n.value) {
                            Value* gep = B.CreateStructGEP(
                                forge_types.count(forge_name) ? (Type*)forge_types.at(forge_name) : t,
                                ptr, (unsigned)i);
                            // Field type — need to query the struct element type
                            if (forge_types.count(forge_name)) {
                                Type* ft = forge_types.at(forge_name)->getElementType(i);
                                return B.CreateLoad(ft, gep);
                            }
                            return B.CreateLoad(B.getInt64Ty(), gep);
                        }
                    }
                }
                (void)obj;
                throw std::runtime_error("member access `." + n.value +
                    "` could not be resolved by the LLVM backend");
            }

            case NodeKind::SpawnExpr: {
                // spawn Vec<T> { } — a growable array; the runtime owns it.
                if (!vec_elem_type(n.value).empty()) {
                    return B.CreateCall(xprt("xprt_vec_new", opaque_ptr(), {}), {}, "vec");
                }
                // spawn Map<K, V> { } / spawn Set<T> { } — open-addressing
                // hash containers in the runtime (xprt_hmap_new /
                // xprt_hset_new). The creation flag selects content
                // hashing for str keys/elements; every other scalar key
                // hashes by its slot bits. A composite (enum/forge) key
                // or element selects the runtime's blob mode instead:
                // the slot is a pointer to the value's flattened word
                // array (store_element's box) and the table hashes and
                // compares those WORDS, never the pointer. Float keys
                // are rejected: their identity (NaN, -0.0) has no
                // converged meaning across backends (the C++ backends
                // reject them too).
                if (auto kv = map_kv_type(n.value); !kv.first.empty())
                    return spawn_map_handle(kv);
                if (std::string se = set_elem_type(n.value); !se.empty()) {
                    if (xphage::fntype::contains_fn_type(se))
                        throw std::runtime_error("Set element type '" + se +
                            "' contains a closure: closures cannot be Set elements (sema XP2064)");
                    if (is_float_key(se))
                        throw std::runtime_error("Set element type '" + se +
                            "' is not supported (elements are int-family, bool, char, or str)");
                    return spawn_set_handle(se);
                }
                // spawn TypeName { field: val, ... } — a bare type
                // inside its realm names the realm sibling.
                std::string spawn_name = resolve_type_name(n.value);
                if (!forge_types.count(spawn_name))
                    throw std::runtime_error("spawn of unknown forge '" + n.value +
                                             "' in the LLVM backend");
                StructType* st = forge_types.at(spawn_name);
                Value* alloca  = entry_alloca(st, spawn_name + "_spawn");
                // Zero first: omitted fields without defaults are the
                // type's default (an empty closure for a closure field,
                // which the empty-closure guard then panics on).
                B.CreateStore(Constant::getNullValue(st), alloca);
                auto& fields   = forge_fields.at(spawn_name);
                for (auto& child : n.children) {
                    if (!child) continue;
                    std::string fname = child->attrs.count("field")
                                        ? child->attrs.at("field") : "";
                    for (size_t i = 0; i < fields.size(); i++) {
                        if (fields[i] == fname) {
                            Value* gep = B.CreateStructGEP(st, alloca, (unsigned)i);
                            Value* val = gen_expr(*child);
                            // Coerce — through coerce_value, NOT a local
                            // numeric-only chain: a forge- or enum-typed
                            // field whose initializer is a spawn / enum
                            // construction arrives as a POINTER to a fresh
                            // alloca (both gen_expr cases return one), and
                            // the old chain fell through with the pointer
                            // itself as the value. CreateStore then wrote
                            // the 8 pointer bytes over the field's first
                            // word and left the rest uninitialised — a
                            // nested forge read back pointer garbage for
                            // its first field and zeros elsewhere, and an
                            // enum field's tag was pointer bits, so a
                            // probe on it silently matched no arm.
                            // coerce_value loads through the pointer when
                            // the field type is a struct, which is the
                            // same normalisation ReturnStmt/AtomDecl
                            // already apply to whole-forge values.
                            Type* ft = st->getElementType(i);
                            val = coerce_value(val, ft);
                            {
                                auto tit = forge_field_types.find(spawn_name);
                                if (tit != forge_field_types.end() && i < tit->second.size() &&
                                    !is_fresh_value_expr(*child))
                                    val = deep_clone_value(val, tit->second[i]);
                                else
                                    mark_temp_transferred_node(child.get());
                            }
                            B.CreateStore(coerce_value(val, ft), gep);
                        }
                    }
                }
                // Fields the spawn did not mention take their declared default.
                {
                    std::unordered_set<std::string> given;
                    for (auto& child : n.children)
                        if (child && child->attrs.count("field")) given.insert(child->attrs.at("field"));
                    auto dit = forge_defaults.find(spawn_name);
                    if (dit != forge_defaults.end()) {
                        for (size_t i = 0; i < fields.size(); i++) {
                            if (given.count(fields[i])) continue;
                            auto fd = dit->second.find(fields[i]);
                            if (fd == dit->second.end()) continue;
                            // The default was written in the forge's
                            // scope, not the spawn site's: generate
                            // it with only globals visible and the
                            // forge's realm as the resolution
                            // context. Without this, a spawn-site
                            // local shadowing a global leaked into
                            // the default (a default closure
                            // snapshot-captured the local, plain
                            // reads read it), while the transpiler's
                            // struct-scope initializer reads the
                            // live global.
                            auto saved_scopes = scopes;
                            auto saved_self = self_forge_;
                            std::string saved_fn_name = cur_fn_name_;
                            scopes = {saved_scopes.empty() ? Scope()
                                                           : saved_scopes[0]};
                            self_forge_.clear();
                            cur_fn_name_ = spawn_name;
                            Value* raw = gen_expr(*fd->second);
                            scopes = saved_scopes;
                            self_forge_ = saved_self;
                            cur_fn_name_ = saved_fn_name;
                            Value* val = coerce_value(raw, st->getElementType(i));
                            {
                                auto tit = forge_field_types.find(spawn_name);
                                if (tit != forge_field_types.end() && i < tit->second.size() &&
                                    !is_fresh_value_expr(*fd->second))
                                    val = deep_clone_value(val, tit->second[i]);
                                else
                                    mark_temp_transferred_node(fd->second);
                            }
                            B.CreateStore(coerce_value(val, st->getElementType(i)),
                                          B.CreateStructGEP(st, alloca, (unsigned)i));
                        }
                    }
                }
                return alloca;
            }

            default:
                throw std::runtime_error("expression kind " +
                    std::to_string((int)n.kind) +
                    " is not supported by the LLVM backend yet; use --backend=transpiler or --backend=xil");
        }
    }

    // ── Enum helpers ──────────────────────────────────────────
    // Widen/narrow a value to the uniform 8-byte payload slot type (i64).
    // Every payload field is stored as one i64 so reading variant field j
    // is always "load slot j", independent of the field's own type.
    // ── sized numeric operations ────────────────────────────────────────────
    bool ASTCodegen::xs_uint(const std::string& t) {
        return t == "u8" || t == "u16" || t == "u32" || t == "u64" || t == "usize" || t == "char";
    }

    std::string ASTCodegen::attr_ty(const ASTNode& n) {
        auto it = n.attrs.find("ty");
        return it == n.attrs.end() ? std::string() : it->second;
    }

    std::string ASTCodegen::name_of_llvm(Type* t) {
        if (t->isIntegerTy(1))  return "bool";
        if (t->isIntegerTy(64)) return "int";
        if (t->isDoubleTy())    return "float";
        if (t->isFloatTy())     return "f32";
        if (t->isIntegerTy(32)) return "i32";
        if (t->isIntegerTy(16)) return "i16";
        if (t->isIntegerTy(8))  return "i8";
        return "";
    }

    // Resize/convert `v` to `want`, taking integer signedness from `sgn`.
    Value* ASTCodegen::fit_numeric(Value* v, Type* want, bool sgn) {
        Type* have = v->getType();
        if (have == want) return v;
        if (want->isIntegerTy() && have->isIntegerTy()) return B.CreateIntCast(v, want, sgn);
        if (want->isFloatingPointTy() && have->isFloatingPointTy())
            return have->getPrimitiveSizeInBits() < want->getPrimitiveSizeInBits()
                       ? B.CreateFPExt(v, want) : B.CreateFPTrunc(v, want);
        if (want->isFloatingPointTy() && have->isIntegerTy())
            return sgn ? B.CreateSIToFP(v, want) : B.CreateUIToFP(v, want);
        return v;
    }

    // Integer division/remainder with the language's panic semantics:
    // by zero -> panic "division by zero"; INT_MIN / -1 -> panic
    // "division overflow" (never SIGFPE, never poison/0). Matches the
    // transpiler/XIL helpers and the native backend.
    Value* ASTCodegen::checked_idiv(Value* L, Value* R, bool uns, bool rem) {
        Function* fn = B.GetInsertBlock()->getParent();
        Type* T = L->getType();
        auto panic_if = [&](Value* cond, const char* msg) {
            BasicBlock* panic_bb = BasicBlock::Create(ctx, "div_panic", fn);
            BasicBlock* ok_bb = BasicBlock::Create(ctx, "div_ok", fn);
            B.CreateCondBr(cond, panic_bb, ok_bb);
            B.SetInsertPoint(panic_bb);
            B.CreateCall(xprt("xprt_panic", B.getVoidTy(), {xpstr_ptr_ty()}),
                         {make_str_literal(msg)});
            B.CreateUnreachable();
            B.SetInsertPoint(ok_bb);
        };
        panic_if(B.CreateICmpEQ(R, ConstantInt::get(T, 0)), "division by zero");
        if (!uns) {
            unsigned bits = T->getIntegerBitWidth();
            Value* is_min = B.CreateICmpEQ(
                L, ConstantInt::get(T, APInt::getSignedMinValue(bits)));
            Value* is_neg1 = B.CreateICmpEQ(
                R, ConstantInt::get(T, APInt::getAllOnes(bits)));
            panic_if(B.CreateAnd(is_min, is_neg1), "division overflow");
        }
        if (rem) return uns ? B.CreateURem(L, R) : B.CreateSRem(L, R);
        return uns ? B.CreateUDiv(L, R) : B.CreateSDiv(L, R);
    }

    // One binary operator in sized type `ty`: integer arithmetic wraps, shifts
    // mask their count to the width, division/remainder/compare/shift-right
    // choose signed or unsigned by `ty`. nullptr when `op` is not one of them.
    Value* ASTCodegen::typed_binop(const std::string& op, const std::string& ty, Value* L, Value* R) {
        Type* T = xp_type(ty);
        const bool fp = T->isFloatingPointTy(), uns = xs_uint(ty);
        if (op == "<<" || op == ">>") {
            L = fit_numeric(L, T, !uns);
            unsigned bits = T->getIntegerBitWidth();
            Value* cnt = B.CreateAnd(B.CreateIntCast(R, T, false), ConstantInt::get(T, bits - 1));
            if (op == "<<") return B.CreateShl(L, cnt);
            return uns ? B.CreateLShr(L, cnt) : B.CreateAShr(L, cnt);
        }
        L = fit_numeric(L, T, !uns);
        R = fit_numeric(R, T, !uns);
        if (op == "+") return fp ? B.CreateFAdd(L, R) : B.CreateAdd(L, R);
        if (op == "-") return fp ? B.CreateFSub(L, R) : B.CreateSub(L, R);
        if (op == "*") return fp ? B.CreateFMul(L, R) : B.CreateMul(L, R);
        if (op == "/") return fp ? B.CreateFDiv(L, R) : checked_idiv(L, R, uns, false);
        if (op == "%") return fp ? B.CreateFRem(L, R) : checked_idiv(L, R, uns, true);
        if (op == "&") return B.CreateAnd(L, R);
        if (op == "|") return B.CreateOr(L, R);
        if (op == "^") return B.CreateXor(L, R);
        if (fp) {
            if (op == "==") return B.CreateFCmpOEQ(L, R);
            if (op == "!=") return B.CreateFCmpUNE(L, R);
            if (op == "<")  return B.CreateFCmpOLT(L, R);
            if (op == "<=") return B.CreateFCmpOLE(L, R);
            if (op == ">")  return B.CreateFCmpOGT(L, R);
            if (op == ">=") return B.CreateFCmpOGE(L, R);
            return nullptr;
        }
        if (op == "==") return B.CreateICmpEQ(L, R);
        if (op == "!=") return B.CreateICmpNE(L, R);
        if (op == "<")  return uns ? B.CreateICmpULT(L, R) : B.CreateICmpSLT(L, R);
        if (op == "<=") return uns ? B.CreateICmpULE(L, R) : B.CreateICmpSLE(L, R);
        if (op == ">")  return uns ? B.CreateICmpUGT(L, R) : B.CreateICmpSGT(L, R);
        if (op == ">=") return uns ? B.CreateICmpUGE(L, R) : B.CreateICmpSGE(L, R);
        return nullptr;
    }

    // cast(x, to): int -> int wraps/extends by the SOURCE signedness; int -> float
    // rounds; float -> int truncates toward zero and saturates (NaN -> 0), via
    // LLVM's saturating conversion intrinsics; float -> float rounds.
    Value* ASTCodegen::convert_numeric(Value* v, const std::string& from_name, const std::string& to_name) {
        Type* T = xp_type(to_name);
        Type* S = v->getType();
        if (S == T) return v;
        const bool from_signed = !xs_uint(from_name);
        if (T->isFloatingPointTy()) {
            if (S->isFloatingPointTy()) return fit_numeric(v, T, true);
            if (S->isIntegerTy(1)) return B.CreateUIToFP(v, T);
            return from_signed ? B.CreateSIToFP(v, T) : B.CreateUIToFP(v, T);
        }
        if (T->isIntegerTy(1)) {
            if (S->isFloatingPointTy()) return B.CreateFCmpUNE(v, ConstantFP::get(S, 0.0));
            return B.CreateICmpNE(v, ConstantInt::get(S, 0));
        }
        if (to_name == "char" && S->isIntegerTy() && !S->isIntegerTy(1) && from_name != "char") {
            // integer -> char: anything that is not a Unicode scalar value becomes U+FFFD
            Value* w = B.CreateIntCast(v, B.getInt64Ty(), from_signed);
            Value* in_range  = B.CreateICmpULT(w, B.getInt64(0x110000));
            Value* surrogate = B.CreateAnd(B.CreateICmpUGE(w, B.getInt64(0xD800)),
                                           B.CreateICmpULE(w, B.getInt64(0xDFFF)));
            Value* ok = B.CreateAnd(in_range, B.CreateNot(surrogate));
            return B.CreateSelect(ok, B.CreateTrunc(w, T), B.getInt32(0xFFFD));
        }
        if (T->isIntegerTy()) {
            if (S->isFloatingPointTy()) {
                auto id = xs_uint(to_name) ? Intrinsic::fptoui_sat : Intrinsic::fptosi_sat;
                return B.CreateIntrinsic(id, {T, S}, {v});
            }
            if (S->isIntegerTy(1)) return B.CreateZExt(v, T);
            if (S->isIntegerTy()) return B.CreateIntCast(v, T, from_signed);
        }
        return B.CreateBitCast(v, T);
    }

    // A value about to be shown: widened to the 64-bit forms the runtime prints.
    Value* ASTCodegen::widen_for_show(Value* v, const std::string& ty, bool& is_unsigned) {
        is_unsigned = xs_uint(ty);
        Type* t = v->getType();
        if (t->isFloatTy()) return B.CreateFPExt(v, B.getDoubleTy());
        if (t->isIntegerTy() && !t->isIntegerTy(1) && !t->isIntegerTy(64))
            return is_unsigned ? B.CreateZExt(v, B.getInt64Ty()) : B.CreateSExt(v, B.getInt64Ty());
        return v;
    }

    Value* ASTCodegen::to_slot(Value* v) {
        Type* t = v->getType();
        if (t->isFloatTy())     return B.CreateZExt(B.CreateBitCast(v, B.getInt32Ty()), B.getInt64Ty());
        if (t->isIntegerTy(64)) return v;
        if (t->isIntegerTy(1))  return B.CreateZExt(v, B.getInt64Ty());
        if (t->isDoubleTy())    return B.CreateBitCast(v, B.getInt64Ty());
        if (t->isPointerTy())   return B.CreatePtrToInt(v, B.getInt64Ty());
        if (t->isIntegerTy())   return B.CreateSExtOrTrunc(v, B.getInt64Ty());
        throw std::runtime_error("enum payload of unsupported LLVM type");
    }

    // Inverse of to_slot: reinterpret a loaded i64 slot as the field's
    // declared source type.
    Value* ASTCodegen::from_slot(Value* slot, const std::string& src_type) {
        Type* want = xp_type(src_type);
        if (want->isIntegerTy(64)) return slot;
        if (want->isIntegerTy(1))  return B.CreateICmpNE(slot, B.getInt64(0));
        if (want->isFloatTy())     return B.CreateBitCast(B.CreateTrunc(slot, B.getInt32Ty()), want);
        if (want->isIntegerTy())   return B.CreateTrunc(slot, want);
        if (want->isDoubleTy())    return B.CreateBitCast(slot, B.getDoubleTy());
        if (want->isPointerTy())   return B.CreateIntToPtr(slot, want);
        // Struct-typed values never reach here: store_field/load_field
        // flatten forge payloads field by field before any scalar slot
        // conversion. Reaching this with a struct type is a compiler bug;
        // say so rather than silently reading garbage.
        throw std::runtime_error("enum payload of struct type '" + src_type +
                                 "' reached the scalar slot conversion (compiler bug)");
    }

    // ── Composite element storage (Option D: boxing) ─────────────
    // The runtime containers (XpVec / XpHTable) store ONE 8-byte slot
    // per element and their ABI is unchanged by this work. Scalars and
    // container handles fit that slot directly (to_slot/from_slot —
    // the fast path, untouched). A COMPOSITE element (an enum or forge
    // value, of any shape, including generic instantiations and
    // composites nested inside composites) does not fit, so it is
    // stored BOXED: store_element flattens the value into a freshly
    // allocated array of 8-byte words — the exact field_words_of /
    // store_field layout an enum payload uses — and stores the array's
    // pointer in the slot; load_element rebuilds the value from the
    // words with load_field. Dispatch is on the STRUCTURE of the
    // element's source type (scalar / handle / aggregate), never on a
    // specific type name, so Vec<Json>, Vec<Option<int>>, Map<str,
    // SomeForge> and every future composite take this same path.
    //
    // The box is the element's ONLY representation in the container:
    // because the words are a self-contained flattened copy, the same
    // representation serves Vec elements, Map values, and — with the
    // runtime's blob-key mode (xprt_hmap_new_blob / xprt_hset_new_
    // blob), which hashes and compares the pointed-to WORDS instead
    // of the pointer — Map keys and Set elements. A composite key can
    // therefore never be compared by pointer identity.
    //
    // Lifetime (Stage 5): a box is owned by exactly one container
    // slot and freed by destroy_element_slot when that element is
    // removed, overwritten, cleared, or the container is destroyed.
    // Clone paths box fresh copies, so no two containers share a box.
    //
    // Option B seam: store_element / load_element are the ONLY
    // conversion pair the collection dispatch calls. Replacing the
    // boxed representation with inline flattened storage later means
    // changing these two functions (and the runtime layout), not any
    // call site or any language-visible semantics.
    bool ASTCodegen::is_composite_src(const std::string& t) {
        std::string bt = base_type_name(t);
        // A closure is two words {fn, env}; a tuple is its elements
        // flattened. Both box/flatten exactly like a forge/enum.
        if (is_fn_src(bt) || is_tuple_src(bt)) return true;
        return enum_types.count(bt) || enum_decls.count(bt) ||
               forge_types.count(bt) || forge_field_types.count(bt);
    }

    FunctionCallee ASTCodegen::fn_malloc() {
        return xprt("malloc", opaque_ptr(), {B.getInt64Ty()});
    }

    // True when a value of source type `t` contains a container handle
    // anywhere inside it (itself, a forge field, or an enum payload
    // field) — the cases where a shallow word copy would alias mutable
    // state the C++ backends copy. By-value type cycles cannot occur
    // (field_words_of rejects them), and the visiting set keeps this
    // predicate total even on a program that is rejected elsewhere.
    bool ASTCodegen::type_needs_deep_clone(const std::string& t) {
        std::unordered_set<std::string> visiting;
        return type_needs_deep_clone_rec(base_type_name(t), visiting);
    }

    bool ASTCodegen::type_needs_deep_clone_rec(const std::string& bt,
                                   std::unordered_set<std::string>& visiting) {
        // Copying a closure shares its environment (shared-box capture
        // semantics): the "clone" is a refcount retain of the env.
        // Likewise str copies are independent buffers (cloned).
        if (is_fn_src(bt) || bt == "str" || bt == "string") return true;
        if (is_tuple_src(bt)) {
            for (auto& et : tuple_elem_types(bt))
                if (type_needs_deep_clone_rec(base_type_name(et), visiting)) return true;
            return false;
        }
        if (is_container_src(bt)) return true;
        // A composite stored in a container lives in a heap box that
        // exactly one container owns; cloning must box a fresh copy
        // even when every field is a scalar, or destroying both
        // containers would free the same box twice.
        if (is_composite_src(bt)) return true;
        if (!visiting.insert(bt).second) return false;
        bool r = false;
        if (auto fit = forge_field_types.find(bt); fit != forge_field_types.end())
            for (auto& ft : fit->second)
                if (type_needs_deep_clone_rec(base_type_name(ft), visiting)) { r = true; break; }
        if (!r) {
            auto dit = enum_decls.find(bt);
            if (dit != enum_decls.end() && !enum_types.count(bt)) gen_enum(*dit->second);
            if (auto eit = enum_types.find(bt); eit != enum_types.end())
                for (auto& var : eit->second.variants) {
                    for (auto& ft : var.field_types)
                        if (type_needs_deep_clone_rec(base_type_name(ft), visiting)) { r = true; break; }
                    if (r) break;
                }
        }
        visiting.erase(bt);
        return r;
    }

    // Emit `for (i64 i = 0; i < len; i++) body(i)` at the current
    // insert point, leaving the insert point in the loop-exit block.
    // The body may itself emit blocks (nested loops/switches from a
    // recursive deep clone); the increment is emitted wherever the
    // body left the insert point, which is the correct continuation.
    void ASTCodegen::emit_index_loop(Value* len, const std::function<void(Value*)>& body) {
        Function* fn = B.GetInsertBlock()->getParent();
        Value* ctr = entry_alloca(B.getInt64Ty(), "elem_i");
        B.CreateStore(B.getInt64(0), ctr);
        BasicBlock* cond_bb = BasicBlock::Create(ctx, "elem_loop_cond", fn);
        BasicBlock* body_bb = BasicBlock::Create(ctx, "elem_loop_body", fn);
        BasicBlock* end_bb  = BasicBlock::Create(ctx, "elem_loop_end", fn);
        B.CreateBr(cond_bb);
        B.SetInsertPoint(cond_bb);
        Value* i = B.CreateLoad(B.getInt64Ty(), ctr);
        B.CreateCondBr(B.CreateICmpSLT(i, len), body_bb, end_bb);
        B.SetInsertPoint(body_bb);
        body(B.CreateLoad(B.getInt64Ty(), ctr));
        Value* i2 = B.CreateLoad(B.getInt64Ty(), ctr);
        B.CreateStore(B.CreateAdd(i2, B.getInt64(1)), ctr);
        B.CreateBr(cond_bb);
        B.SetInsertPoint(end_bb);
    }

    // Key-layout descriptor for a composite value's flattened box
    // (xprt grammar: F<..> inline fields, E<..> tag+inline payload,
    // s str by content, B<inner> boxed nested composite word).
    // Nested forges/enums/tuples are flattened inline in this
    // backend, so their descriptors inline too. Recursive types
    // cannot be keys (sema XP2074 rejects containers/closures/
    // floats inside keys; a by-value cycle has no finite layout),
    // the visiting set only keeps this total.
    std::string ASTCodegen::key_descriptor(const std::string& src) {
        std::unordered_set<std::string> visiting;
        return key_descriptor_rec(src, visiting);
    }

    std::string ASTCodegen::key_descriptor_rec(const std::string& src,
                                   std::unordered_set<std::string>& visiting) {
        std::string bt = base_type_name(trim_ws(src));
        if (bt == "str" || bt == "string") return "s";
        if (is_float_key(bt)) return "f";
        if (bt == "u8" || bt == "u16" || bt == "u32" || bt == "u64" ||
            bt == "usize" || bt == "byte") return "u";
        if (is_fn_src(bt)) return "k";
        if (std::string e = vec_elem_type(bt); !e.empty())
            return "V<" + word_descriptor_rec(e, visiting) + ">";
        if (auto kv = map_kv_type(bt); !kv.first.empty())
            return "M<" + word_descriptor_rec(kv.first, visiting) + "," +
                   word_descriptor_rec(kv.second, visiting) + ">";
        if (std::string e = set_elem_type(bt); !e.empty())
            return "S<" + word_descriptor_rec(e, visiting) + ">";
        if (is_tuple_src(bt)) {
            std::string out = "F<";
            auto elems = tuple_elem_types(bt);
            for (size_t i = 0; i < elems.size(); i++) {
                if (i) out += ",";
                out += key_descriptor_rec(elems[i], visiting);
            }
            return out + ">";
        }
        if (!visiting.insert(bt).second) return "p";
        std::string out;
        if (auto fit = forge_field_types.find(bt); fit != forge_field_types.end()) {
            out = "F<";
            for (size_t i = 0; i < fit->second.size(); i++) {
                if (i) out += ",";
                out += key_descriptor_rec(fit->second[i], visiting);
            }
            out += ">";
        } else {
            auto dit = enum_decls.find(bt);
            if (dit != enum_decls.end() && !enum_types.count(bt)) gen_enum(*dit->second);
            auto eit = enum_types.find(bt);
            if (eit != enum_types.end()) {
                out = "E<";
                unsigned best = 0;
                for (size_t v = 0; v < eit->second.variants.size(); v++) {
                    if (v) out += ";";
                    auto& fts = eit->second.variants[v].field_types;
                    unsigned w = 0;
                    for (size_t i = 0; i < fts.size(); i++) {
                        if (i) out += ",";
                        out += key_descriptor_rec(fts[i], visiting);
                        w += field_words_of(fts[i]);
                    }
                    best = std::max(best, w);
                }
                // field_words_of pads a fieldless enum to tag+1 word;
                // a dummy payload word (zeroed in the box) keeps the
                // descriptor width equal to the flattened layout.
                if (best == 0 && !eit->second.variants.empty()) out += "i";
                out += ">";
            } else out = "i";
        }
        visiting.erase(bt);
        return out;
    }

    // Descriptor for one container SLOT word of type src: composites
    // sit in slots as box pointers, everything else as itself.
    std::string ASTCodegen::word_descriptor_rec(const std::string& src,
                                    std::unordered_set<std::string>& visiting) {
        std::string bt = base_type_name(trim_ws(src));
        if (is_composite_src(bt))
            return "B<" + key_descriptor_rec(bt, visiting) + ">";
        return key_descriptor_rec(bt, visiting);
    }

    // Ordering comparison (< <= > >=) on composite/container
    // values, matching the C++ backends' lexicographic operators.
    Value* ASTCodegen::cmp_value(Value* a, Value* b, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt))
            throw std::runtime_error("ordering comparison on a closure value "
                                     "is not supported (sema XP2064) in the LLVM backend");
        if (is_container_src(bt)) {
            std::unordered_set<std::string> visiting;
            std::string desc = key_descriptor_rec(bt, visiting);
            return B.CreateCall(xprt("xprt_agg_cmp", B.getInt32Ty(),
                                     {opaque_ptr(), opaque_ptr(), opaque_ptr()}),
                                {a, b, make_cstr(desc)}, "vcmp");
        }
        Value* ba = B.CreateIntToPtr(store_element_raw(a, bt), opaque_ptr());
        Value* bb = B.CreateIntToPtr(store_element_raw(b, bt), opaque_ptr());
        Value* rc = B.CreateCall(xprt("xprt_key_cmp", B.getInt32Ty(),
                                      {opaque_ptr(), opaque_ptr(), opaque_ptr()}),
                                 {ba, bb, make_cstr(key_descriptor(bt))}, "vcmp");
        B.CreateCall(xprt("free", B.getVoidTy(), {opaque_ptr()}), {ba});
        B.CreateCall(xprt("free", B.getVoidTy(), {opaque_ptr()}), {bb});
        return rc;
    }

    // A fresh Set handle with the storage mode Set<elem_src> requires
    // (blob mode for composite elements, content mode for str, plain
    // slot mode otherwise) — shared by SpawnExpr and deep_clone_value.
    Value* ASTCodegen::spawn_map_handle(const std::pair<std::string, std::string>& kv) {
        if (xphage::fntype::contains_fn_type(kv.first))
            throw std::runtime_error("Map key type '" + kv.first +
                "' contains a closure: closures cannot be Map keys (sema XP2064)");
        if (is_float_key(kv.first))
            throw std::runtime_error("Map key type '" + kv.first +
                "' is not supported (keys are int-family, bool, char, or str)");
        if (is_composite_src(kv.first))
            return B.CreateCall(
                xprt("xprt_hmap_new_blob_desc", opaque_ptr(), {opaque_ptr()}),
                {make_cstr(key_descriptor(kv.first))}, "map");
        return B.CreateCall(
            xprt("xprt_hmap_new", opaque_ptr(), {B.getInt64Ty()}),
            {B.getInt64(kv.first == "str" ? 1 : 0)}, "map");
    }

    // A default (null) container handle — a forge field the spawn
    // omitted — materialises on first mutating use and is stored
    // back into its place, matching the C++ backends where the
    // field is a real empty container. (Before this, Vec.push on
    // a default field segfaulted and Map.set silently dropped
    // the entry.) Read-only uses keep the null-as-empty runtime
    // behaviour.
    Value* ASTCodegen::materialize_container(const ASTNode& recv,
                                 const std::string& rsrc, Value* handle) {
        Place place = gen_place(recv);
        if (!place.addr) return handle;
        Function* curf = B.GetInsertBlock()->getParent();
        BasicBlock* new_bb = BasicBlock::Create(ctx, "coll_new", curf);
        BasicBlock* done_bb = BasicBlock::Create(ctx, "coll_ready", curf);
        BasicBlock* have_bb = B.GetInsertBlock();
        B.CreateCondBr(B.CreateICmpEQ(
                           handle, Constant::getNullValue(opaque_ptr())),
                       new_bb, done_bb);
        B.SetInsertPoint(new_bb);
        Value* fresh = nullptr;
        if (!vec_elem_type(rsrc).empty())
            fresh = B.CreateCall(xprt("xprt_vec_new", opaque_ptr(), {}), {}, "vec");
        else if (auto kv = map_kv_type(rsrc); !kv.first.empty())
            fresh = spawn_map_handle(kv);
        else if (std::string se = set_elem_type(rsrc); !se.empty())
            fresh = spawn_set_handle(se);
        else
            fresh = handle;
        B.CreateStore(fresh, place.addr);
        B.CreateBr(done_bb);
        B.SetInsertPoint(done_bb);
        PHINode* phi = B.CreatePHI(opaque_ptr(), 2);
        phi->addIncoming(handle, have_bb);
        phi->addIncoming(fresh, new_bb);
        return phi;
    }

    Value* ASTCodegen::spawn_set_handle(const std::string& elem_src) {
        if (xphage::fntype::contains_fn_type(elem_src))
            throw std::runtime_error("Set element type '" + elem_src +
                "' contains a closure: closures have no equality/hash, so they "
                "cannot be Set elements (sema XP2064)");
        if (is_composite_src(elem_src))
            return B.CreateCall(
                xprt("xprt_hset_new_blob_desc", opaque_ptr(), {opaque_ptr()}),
                {make_cstr(key_descriptor(elem_src))}, "set");
        return B.CreateCall(
            xprt("xprt_hset_new", opaque_ptr(), {B.getInt64Ty()}),
            {B.getInt64(elem_src == "str" ? 1 : 0)}, "set");
    }

    // Value -> the 8-byte slot a container stores for it. See the
    // section comment above. `v` is the value as gen_expr produced it;
    // composite values are NORMALISED through coerce_value before
    // boxing, so a construction expression (which gen_expr yields as
    // a pointer to a fresh alloca) and a bound variable take the
    // identical path and the pointer itself is never stored — the
    // pointer-identity hole this closes by construction.
    // The RAW conversions: value <-> stored slot with NO copying of
    // anything the value points to. A composite is flattened into /
    // rebuilt from its box as-is (its container-handle fields still
    // alias whatever they aliased in the source value); a container
    // element is the handle itself. store_element / load_element add
    // the value-semantics deep clone on top of these; clone-function
    // bodies use the raw pair plus ONE explicit deep_clone_value per
    // element, so a recursive value is cloned exactly once per level
    // (clone-on-load composed with clone-on-store would multiply the
    // work by the depth — exponential on nested values).
    Value* ASTCodegen::store_element_raw(Value* v, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_composite_src(bt)) {
            Value* val = coerce_value(v, xp_type(bt));
            unsigned W = std::max(1u, field_words_of(bt));
            auto* arr_ty = ArrayType::get(B.getInt64Ty(), W);
            Value* box = B.CreateCall(fn_malloc(), {B.getInt64((uint64_t)W * 8)}, "elem_box");
            // Zero first: store_field covers every word of the layout,
            // but a zeroed box keeps the stored form deterministic
            // even if a future layout leaves a gap word.
            B.CreateMemSet(box, B.getInt8(0), (uint64_t)W * 8, MaybeAlign(8));
            store_field(box, arr_ty, 0, bt, val);
            return B.CreatePtrToInt(box, B.getInt64Ty());
        }
        if (is_container_src(bt)) return B.CreatePtrToInt(v, B.getInt64Ty());
        return to_slot(v);
    }

    Value* ASTCodegen::load_element_raw(Value* slot, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_composite_src(bt)) {
            unsigned W = std::max(1u, field_words_of(bt));
            auto* arr_ty = ArrayType::get(B.getInt64Ty(), W);
            Value* box = slot;
            return load_field(box, arr_ty, 0, bt);
        }
        return from_slot(slot, bt);
    }

    // Value -> the slot a container stores for it: an independent
    // copy (deep_clone_value) in stored form, so the container never
    // aliases the caller's value. See the section comment above.
    // `v` is the value as gen_expr produced it; composite values are
    // NORMALISED through coerce_value before boxing, so a
    // construction expression (which gen_expr yields as a pointer to
    // a fresh alloca) and a bound variable take the identical path
    // and the pointer itself is never stored — the pointer-identity
    // hole this closes by construction.
    Value* ASTCodegen::store_element(Value* v, const std::string& src, bool fresh) {
        // A fresh call/spawn/tuple value already carries its owned
        // reference; cloning it would orphan the original. The
        // container takes ownership of the fresh value.
        if (fresh) mark_temp_transferred(v);
        // Fresh arena values inside a capsule still clone
        // (heap) before entering a container that may live
        // outside it.
        return store_element_raw(
            fresh && capsule_depth_ == 0
                ? v
                : deep_clone_value(v, src),
            src);
    }

    // Inverse of store_element: the slot a container holds -> the
    // element value, as an independent copy (deep_clone_value), so
    // mutating the result cannot reach the stored element — the C++
    // backends' by-value get.
    Value* ASTCodegen::load_element(Value* slot, const std::string& src) {
        return deep_clone_value(load_element_raw(slot, src), src);
    }

    // An independent copy of `v` with the C++ backends' observable
    // value semantics: wherever a container handle lives inside the
    // value (the value itself, a forge field, an enum's ACTIVE
    // payload), the copy holds a clone of that container, recursively,
    // so no mutation through either value can be observed through the
    // other. Scalars and str (immutable) are returned as-is; a
    // composite with no handle inside is already a pure value and is
    // returned unchanged. Applied at every element boundary (push /
    // set / get / pop / remove_at, Map set/get, Set add) and at plain
    // container parameter passing, which is where the language
    // defines copy semantics.
    //
    // The clone is performed by a per-type FUNCTION (clone_fn_for),
    // never by inlining the clone code at the call site: a recursive
    // type (Json = enum with Vec<Json> / Map<str, Json> payloads)
    // would otherwise make codegen itself recurse forever, since
    // cloning the container inlines cloning the element, which
    // inlines cloning the container... The function body is emitted
    // once per type; recursive occurrences inside it are ordinary
    // calls to the function being generated.
    Value* ASTCodegen::deep_clone_value(Value* v, const std::string& src) {
        // A copy made inside a capsule may be stored into
        // outside-capsule storage (outer slot/field/container
        // element): allocate it on the heap, never in the
        // arena bulk-released at capsule exit.
        bool heap_copy = capsule_depth_ > 0;
        if (heap_copy)
            B.CreateCall(xprt("xprt_alloc_heap_push",
                              B.getVoidTy(), {}));
        Value* r = deep_clone_value_inner(v, src);
        if (heap_copy)
            B.CreateCall(xprt("xprt_alloc_heap_pop",
                              B.getVoidTy(), {}));
        return r;
    }

    Value* ASTCodegen::deep_clone_value_inner(Value* v, const std::string& src) {
        std::string bt = base_type_name(src);
        if (bt == "str" || bt == "string") {
            // Value semantics: a str copy is an independent buffer
            // (like std::string on the C++ backends), never a shared
            // retain — that is what makes the in-place append fast
            // path (xprt_str_append_assign) sound.
            if (v->getType()->isPointerTy())
                return B.CreateCall(
                    xprt("xprt_str_clone", xpstr_ptr_ty(), {xpstr_ptr_ty()}), {v});
            return v;
        }
        if (is_fn_src(bt)) {
            Value* cv = coerce_value(v, closure_ty());
            B.CreateCall(xprt("xprt_env_retain", B.getVoidTy(), {opaque_ptr()}),
                         {B.CreateExtractValue(cv, {1})});
            return cv;
        }
        if (is_container_src(bt) || (is_composite_src(bt) && type_needs_deep_clone(bt))) {
            if (v->getType()->isPointerTy() && !is_container_src(bt))
                v = coerce_value(v, xp_type(bt));   // alloca pointer -> struct value
            return B.CreateCall(clone_fn_for(bt), {v}, "dclone");
        }
        return v;
    }

    // The clone function for a container/composite source type,
    // emitted on first use. The declaration is registered BEFORE the
    // body is generated, so a recursive type's body can call the
    // function it is part of. Builder position is saved/restored:
    // this runs in the middle of generating some other function.
    Function* ASTCodegen::clone_fn_for(const std::string& src) {
        std::string bt = base_type_name(src);
        auto it = clone_fns_.find(bt);
        if (it != clone_fns_.end()) return it->second;
        Type* ty = xp_type(bt);
        auto* ft = FunctionType::get(ty, {ty}, false);
        Function* fn = Function::Create(ft, Function::InternalLinkage,
                                        "__xpclone_" + sanitize_id(bt), &M);
        clone_fns_[bt] = fn;
        auto saved_ip = B.saveIP();
        BasicBlock* entry = BasicBlock::Create(ctx, "entry", fn);
        B.SetInsertPoint(entry);
        Value* res = emit_clone_body(fn->getArg(0), bt);
        B.CreateRet(res);
        // No verifyFunction here (see gen_pulse).
        B.restoreIP(saved_ip);
        return fn;
    }

#endif // ENABLE_LLVM
