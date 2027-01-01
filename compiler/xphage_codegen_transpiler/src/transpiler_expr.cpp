// xphage_codegen_transpiler — AST expression/statement emission (split from transpiler.cpp, structural refactor 2026-12-22)
#include "transpiler_detail.hpp"

namespace xphage::codegen_transpiler {

    // ── nexus → abstract C++ struct ───────────────────────────
    std::string ASTTranspiler::emit_nexus(const ASTNode& n) {
        // A nexus is a compile-time contract: bounds are checked by the
        // semantic analyzer and every call on a bounded type parameter is
        // statically dispatched on the concrete type after monomorphization.
        // No C++ type is generated for it. (The abstract struct that used
        // to be emitted here was dead code that could not even compile for
        // `Self`-typed or generic signatures, and read each method's return
        // type from the wrong AST field, so every method came out `void`.)
        return "// nexus " + n.value + " (compile-time contract; statically dispatched)\n";
    }

    // ── extern "ABI" pulse name(params) -> ret  → FFI declaration ──
    // Produces a C++ `extern "ABI" { ret name(params); }` block.
    // No definition is emitted — the symbol is resolved at link
    // time against whatever object/library provides it (a C
    // library, a Rust `cdylib`/`staticlib` exporting functions as
    // `#[no_mangle] extern "C" fn ...`, or any other ABI-compatible
    // binary). The build script / xphage.pkg is responsible for
    // passing the matching `-l<name>` or object file to the linker.
    std::string ASTTranspiler::emit_extern(const ASTNode& n) {
        std::ostringstream s;
        // `str` cannot cross an extern "C" boundary as std::string —
        // it has no defined C ABI (layout is implementation-defined
        // and differs between standard library versions/vendors).
        // The C-ABI-correct mapping is `const char*` for parameters
        // and return values alike; call sites add .c_str() / wrap
        // the result back into std::string (see CallExpr handling).
        if (fntype::contains_fn_type(n.extra2))
            throw std::runtime_error("extern pulse `" + n.value +
                "` returns a closure: closures have no C ABI return "
                "(only a `pulse() -> int` parameter crosses, as a task box)");
        std::string ret = n.extra2 == "str" ? "const char*"
                         : n.extra2.empty()  ? "void"
                         : cpp_type(n.extra2);
        std::string abi = n.extra.empty() ? "C" : n.extra;
        // The C++-visible name is `_xp_extern_<symbol>` and an asm
        // label binds it to the real external symbol (see
        // extern_cpp_name): declaring e.g. `labs`/`getenv` under
        // their real names at XPhage widths conflicts with the
        // libc declarations in the headers generated code includes.
        s << "extern \"" << abi << "\" " << ret << " "
          << extern_cpp_name(n.value) << "(";
        bool first = true;
        for (auto& param : n.children) {
            if (!param) continue;
            if (!first) s << ", ";
            if (fntype::contains_fn_type(param->extra) &&
                !fntype::is_c_callback_type(param->extra))
                throw std::runtime_error("extern pulse `" + n.value +
                    "` takes a closure parameter of type `" + param->extra +
                    "`: only `pulse() -> int` crosses an extern boundary "
                    "(as a task box); wrap other shapes in a plain pulse");
            std::string t = param->extra == "str" ? "const char*"
                           : fntype::is_c_callback_type(param->extra) ? "void*"
                           : param->extra.empty()  ? "auto"
                           : cpp_type(param->extra);
            s << t;
            first = false;
        }
        s << ")" << extern_asm_label(n.value) << ";";
        return s.str();
    }

    // ── realm Name { decl* } → C++ namespace ──────────────────
    // Maps directly to C++ namespaces — name resolution (Name::x)
    // is handled natively by the C++ compiler, no extra work needed.
    std::string ASTTranspiler::emit_realm(const ASTNode& n) {
        std::ostringstream s;
        std::string rname = cpp_name(n.value);
        s << "namespace " << rname << " {\n";
        realm_stack_.push_back(n.value);
        // Forward-declare the realm's forges/enums and flux globals
        // before any pass: a forge field default may name a realm
        // flux (live-global closure capture), and the flux's
        // Flux<T> may name a realm forge. Definitions stay in
        // their passes below (flux without `static`, matching the
        // extern declaration's linkage).
        for (auto& child : n.children) {
            if (!child || child->value.empty()) continue;
            if (child->kind == NodeKind::ForgeDecl ||
                child->kind == NodeKind::EnumDecl)
                s << "struct " << cpp_name(child->value) << ";\n";
        }
        for (auto& child : n.children) {
            if (!child || child->kind != NodeKind::FluxDecl) continue;
            s << emit_flux_extern_decl(*child);
        }
        // Declaration order inside a realm must not decide whether
        // the program compiles: an aggregate flux needs its forge
        // type, a flux initializer may call a realm pulse, and a
        // pulse body may read the flux. Emit in passes — const/atom,
        // types, pulse signatures, flux, then bodies/impls —
        // preserving source order within each pass.
        auto pass_of = [](NodeKind k) {
            switch (k) {
                case NodeKind::ConstDecl: case NodeKind::AtomDecl: return 0;
                case NodeKind::ForgeDecl: case NodeKind::NexusDecl:
                case NodeKind::EnumDecl: case NodeKind::RealmDecl: return 1;
                case NodeKind::FluxDecl: return 3;
                default: return 4;
            }
        };
        for (int pass = 0; pass <= 4; pass++)
        for (auto& child : n.children) {
            if (!child) continue;
            if (pass == 2) {
                // Pulse signatures only (bodies in pass 4).
                if ((child->kind == NodeKind::PulseDecl ||
                     child->kind == NodeKind::AsyncPulseDecl)) {
                    bool has_body = false;
                    for (auto& c : child->children)
                        if (c && c->kind == NodeKind::Block) { has_body = true; break; }
                    if (has_body) s << emit_pulse_signature(*child) << ";\n";
                }
                continue;
            }
            if (pass_of(child->kind) != pass) continue;
            if (!child) continue;
            switch (child->kind) {
                case NodeKind::ForgeDecl:
                case NodeKind::NexusDecl:
                case NodeKind::EnumDecl:
                    s << emit_node(*child) << "\n";
                    break;
                case NodeKind::PulseDecl:
                case NodeKind::AsyncPulseDecl: {
                    bool has_body = false;
                    for (auto& c : child->children)
                        if (c && c->kind == NodeKind::Block) { has_body = true; break; }
                    if (has_body) s << emit_pulse(*child) << "\n";
                    else          s << emit_pulse_signature(*child) << ";\n";
                    break;
                }
                case NodeKind::ConstDecl:
                    s << emit_const_decl(*child) << "\n";
                    break;
                case NodeKind::AtomDecl:
                    s << "static " << emit_var_decl(*child, true) << "\n";
                    break;
                case NodeKind::FluxDecl:
                    global_scope_ = true;
                    s << emit_flux_decl(*child) << "\n";
                    global_scope_ = false;
                    break;
                case NodeKind::ImplDecl:
                    s << emit_impl(*child) << "\n";
                    break;
                case NodeKind::RealmDecl:
                    s << emit_realm(*child) << "\n"; // nested realm
                    break;
                case NodeKind::LinkStmt:
                case NodeKind::UseDecl:
                    break; // metadata only inside realm
                default:
                    // Rare: stray statement directly inside realm body
                    s << emit_stmt(*child) << "\n";
                    break;
            }
        }
        realm_stack_.pop_back();
        s << "} // namespace " << rname << "\n";
        return s.str();
    }

    // ── use Realm::member / use Realm::* → C++ using ──────────
    std::string ASTTranspiler::emit_use(const ASTNode& n) {
        std::string path = n.value;
        bool is_wildcard = (path.size() >= 3 && path.substr(path.size()-3) == "::*");
        std::string core = is_wildcard ? path.substr(0, path.size()-3) : path;

        if (core.find("::") == std::string::npos && !is_wildcard) {
            return "// use " + path + " (no qualified path)";
        }

        // Sanitize each segment so reserved-keyword names (e.g. Util::double)
        // match the renaming applied by cpp_name() elsewhere
        std::vector<std::string> parts;
        size_t pos = 0, prev = 0;
        while ((pos = core.find("::", prev)) != std::string::npos) {
            parts.push_back(core.substr(prev, pos - prev));
            prev = pos + 2;
        }
        parts.push_back(core.substr(prev));
        std::string sanitized;
        for (size_t i = 0; i < parts.size(); i++) {
            if (i > 0) sanitized += "::";
            sanitized += cpp_name(parts[i]);
        }

        if (is_wildcard) return "using namespace " + sanitized + ";";
        return "using " + sanitized + ";";
    }

    // ── impl Nexus for Forge ──────────────────────────────────
    std::string ASTTranspiler::emit_impl(const ASTNode& n) {
        // We generate the methods as forge member functions
        // This requires the forge to already have the struct defined
        std::ostringstream s;
        for (auto& method : n.children) {
            if (!method) continue;
            std::string ret = method->extra2.empty() ? "void" : cpp_type(method->extra2);
            s << ret << " " << cpp_type(n.extra) << "::" << cpp_name(method->value) << "(";
            bool first = true;
            for (auto& param : method->children) {
                if (!param || param->kind != NodeKind::FieldDecl) continue;
                // An explicit `self` first parameter (now parseable —
                // see parse_field_decl's SELF handling) must NOT
                // become a real C++ parameter here: this method is
                // emitted as a genuine out-of-line member function
                // definition (Type::method(...)), where the receiver
                // is C++'s own implicit `this`, not a declared
                // parameter. Skipping it mirrors the identical skip
                // in ir_lower.cpp's ImplDecl case (which handles it
                // differently — injecting its own separate implicit
                // self parameter — because XIL emits plain free
                // functions rather than real C++ member functions;
                // both paths arrive at "exactly one self, however the
                // method was written").
                if (param->value == "self") continue;
                if (!first) s << ", ";
                std::string t = param->extra.empty() ? "auto" : cpp_type(param->extra);
                s << t << " " << cpp_name(param->value);
                first = false;
            }
            // Must match the in-struct declaration in emit_forge:
            // `const` for real methods (callable on a `ref`
            // receiver), never for associated functions.
            s << ")" << (impl_member_is_assoc(*method) ? "" : " const")
              << " ";
            const ASTNode* body = nullptr;
            bool has_self = false;
            for (auto& child : method->children) {
                if (child && child->kind == NodeKind::Block) body = child.get();
                if (child && child->kind == NodeKind::FieldDecl && child->value == "self") has_self = true;
            }
            if (body) {
                std::vector<std::pair<std::string, std::pair<bool, std::string>>> saved_types;
                auto register_type = [&](const std::string& name, const std::string& type) {
                    if (name.empty() || type.empty() || type == "auto") return;
                    auto prev = var_types_.find(name);
                    saved_types.push_back({name, {prev != var_types_.end(),
                        prev != var_types_.end() ? prev->second : std::string()}});
                    var_types_[name] = strip_ownership(type);
                };
                register_type("self", n.extra);
                for (auto& param : method->children)
                    if (param && param->kind == NodeKind::FieldDecl && param->value != "self")
                        register_type(param->value, param->extra);
                rename_scopes_.emplace_back();
                rename_shadow("self");
                for (auto& param : method->children)
                    if (param && param->kind == NodeKind::FieldDecl)
                        rename_shadow(param->value);
                // If the method declared an explicit `self` parameter
                // (skipped above as a real C++ parameter — the
                // receiver is implicit `this` instead), any reference
                // to `self` inside the body needs something to
                // resolve to. Rather than rewrite every Identifier
                // "self" at emission time throughout emit_expr (which
                // would need to know it's inside a method body
                // specifically), inject a `self` alias for the
                // implicit `this` right after the opening brace —
                // self.value then just works as ordinary member
                // access on the alias, same as any other reference
                // type.
                // Methods are emitted here, not through emit_pulse, so the
                // enclosing return type that `?` needs must be set here too.
                const std::string saved_method_ret = cur_fn_ret_xp_;
                const bool saved_method_main = cur_fn_is_main_;
                cur_fn_ret_xp_ = method->extra2;
                cur_fn_is_main_ = false;
                std::string block_text = emit_block(*body);
                rename_scopes_.pop_back();
                for (auto& sp : saved_types) {
                    if (sp.second.first) var_types_[sp.first] = sp.second.second;
                    else var_types_.erase(sp.first);
                }
                cur_fn_ret_xp_ = saved_method_ret;
                cur_fn_is_main_ = saved_method_main;
                // The receiver is `this` for EVERY impl method, however it
                // was written: with an explicit `self` parameter, or — as
                // in the language book — with none.
                has_self = true;
                if (has_self) {
                    size_t brace = block_text.find('{');
                    if (brace != std::string::npos) {
                        // Methods are `const` in C++ so they can be
                        // called on a `ref` receiver (`const T&`),
                        // but XPhage mutability is sema's call, not
                        // C++ const's: a mutating method must still
                        // mutate the real receiver (not a copy), and
                        // calling one through a read-only `ref` is
                        // already XP3003 before codegen. So the
                        // `self` alias strips the C++ const back off;
                        // every self-field store / mutating call in
                        // the body goes through this alias (bare
                        // field names are not in scope in a method).
                        block_text.insert(brace + 1,
                            "\n    auto& self = const_cast<" +
                            cpp_type(n.extra) + "&>(*this);");
                    }
                }
                s << block_text;
            } else {
                s << "{}";
            }
            s << "\n";
        }
        return s.str();
    }

    // ── absorb "event" { body } → EventBus handler ────────────
    std::string ASTTranspiler::emit_absorb(const ASTNode& n) {
        std::ostringstream s;
        s << "// absorb \"" << n.value << "\" registered at init\n";
        s << "static int _absorb_" << sanitize_id(n.value) << "_reg = [](){\n";
        s << "    EventBus::global().on(\"" << escape_str(n.value) << "\", "
          << "[](const std::unordered_map<std::string,std::string>& _evt) ";
        if (!n.children.empty() && n.children[0]) {
            // Emit block body
            s << "{\n";
            indent_level_++;
            for (auto& child : n.children[0]->children) {
                if (!child) continue;
                s << std::string((indent_level_) * 4, ' ') << emit_stmt(*child) << "\n";
            }
            indent_level_--;
            s << "    }";
        } else {
            s << "{}";
        }
        s << ");\n    return 0;\n}();\n";
        return s.str();
    }

    // ── Block { stmts } ──────────────────────────────────────
    std::string ASTTranspiler::emit_block(const ASTNode& n) {
        std::ostringstream s;
        s << "{\n";
        indent_level_++;
        rename_scopes_.emplace_back();
        for (auto& child : n.children) {
            if (!child) continue;
            emit_line_directive(s, *child);
            s << indent() << emit_stmt(*child) << "\n";
        }
        rename_scopes_.pop_back();
        indent_level_--;
        s << indent() << "}";
        return s.str();
    }

    // ── Capsule block (Lysogen Phase 2) ───────────────────────
    // A scoped block whose first declaration is the arena guard:
    // every exit path runs the guard destructor, so the arena
    // is bulk-released exactly at the capsule boundary.
    std::string ASTTranspiler::emit_capsule(const ASTNode& n) {
        std::ostringstream s;
        s << "{\n";
        indent_level_++;
        s << indent() << "_xp_capsule_guard _xp_capsule_"
          << capsule_counter_++ << ";";
        if (!n.value.empty()) s << "  // capsule " << n.value;
        s << "\n";
        if (!n.children.empty() && n.children[0]) {
            rename_scopes_.emplace_back();
            for (auto& child : n.children[0]->children) {
                if (!child) continue;
                emit_line_directive(s, *child);
                s << indent() << emit_stmt(*child) << "\n";
            }
            rename_scopes_.pop_back();
        }
        indent_level_--;
        s << indent() << "}";
        return s.str();
    }

    // ── Source Map: #line directives ──────────────────────────
    // Emits a `#line N "file"` directive immediately before a
    // statement, when that statement carries real source-location
    // info (span.file non-empty, span.line > 0). This is the
    // mechanism that makes a downstream C++ compiler error (from
    // the generated _gen.cpp) report the *original* XPhage source
    // file and line instead of the generated file's — g++/clang
    // both honor #line natively, so no custom error-translation
    // logic is needed on our side; we just need to emit accurate
    // directives and the C++ compiler does the rest.
    //
    // Nodes synthesized internally (stdlib runtime functions,
    // implicit wrappers, etc.) have no real source position
    // (span.line == 0) and are deliberately skipped — emitting
    // `#line 0` would be actively misleading, and leaving the
    // previous directive in effect for synthesized code is exactly
    // the not-actively-wrong behavior we want (synthesized code
    // "inherits" whatever real location came before it, which is
    // close enough and never less accurate than line 0 would be).
    void ASTTranspiler::emit_line_directive(std::ostringstream& s, const ASTNode& n) {
        if (n.span.line == 0 || n.span.file.empty()) return;
        // #line points at the line the directive describes, i.e.
        // the *next* line of output — which is exactly this
        // statement, since the directive is emitted right before it.
        s << "#line " << n.span.line << " \"" << escape_str(n.span.file) << "\"\n";
    }

    // ── Statement dispatch ────────────────────────────────────
    std::string ASTTranspiler::emit_stmt(const ASTNode& n) {
        switch (n.kind) {
            case NodeKind::BeamStmt:    return emit_beam(n);
            case NodeKind::BypassStmt:  return emit_bypass(n);
            case NodeKind::QuantumStmt: return emit_quantum(n);
            case NodeKind::ScanStmt:    return emit_scan(n);
            case NodeKind::ChronosStmt: return emit_chronos(n);
            case NodeKind::EtherStmt:   return "// ether: net call — link with net stdlib";
            case NodeKind::AtomDecl:    return emit_var_decl(n, true);
            case NodeKind::ShadowDecl:  return emit_var_decl(n, false);
            case NodeKind::TupleDestructure: return emit_tuple_destructure(n);
            case NodeKind::ConstDecl:   return emit_const_decl(n);
            case NodeKind::FluxDecl: {
                // A flux declared inside a block is a LOCAL Flux<T>,
                // not the module global its name may share: register
                // an identity rename so is_flux_ref still appends
                // `.value`, while is_live_global treats it as a real
                // (snapshot) closure capture. The initializer is
                // emitted first, so it still reads any outer binding.
                std::string decl = emit_flux_decl(n);
                if (!rename_scopes_.empty() && !n.value.empty()) {
                    rename_scopes_.back()[n.value] = cpp_name(n.value);
                    if (!n.extra.empty())
                        var_types_[n.value] = strip_ownership(n.extra);
                }
                return decl;
            }
            case NodeKind::GlobalDecl:  return "// global " + n.value + " already declared";
            case NodeKind::IfStmt:      return emit_if(n);
            case NodeKind::WhileStmt:   return emit_while(n);
            case NodeKind::ForStmt:     return emit_for(n);
            case NodeKind::ReturnStmt:  return emit_return(n);
            case NodeKind::BreakStmt:   return "break;";
            case NodeKind::ContinueStmt:return "continue;";
            case NodeKind::ProbeStmt:   return emit_probe(n);
            case NodeKind::EmitStmt:    return emit_emit(n);
            case NodeKind::AbsorbStmt:  return emit_absorb(n);
            case NodeKind::VortexStmt:  return emit_vortex(n);
            case NodeKind::YieldStmt:   return emit_yield(n);
            case NodeKind::ExprStmt: {
                if (n.children.empty()) return ";";
                return emit_expr(n.children[0]) + ";";
            }
            case NodeKind::Block:       return emit_block(n);
            case NodeKind::LinkStmt:    return "// ~link \"" + n.value + "\"";
            case NodeKind::PulseDecl:
            case NodeKind::AsyncPulseDecl: return emit_pulse(n);
            case NodeKind::ForgeDecl:   return emit_forge(n);
            case NodeKind::EnumDecl:    return emit_enum(n);
            case NodeKind::NexusDecl:   return emit_nexus(n);
            case NodeKind::ImplDecl:    return emit_impl(n);
            case NodeKind::UseDecl:     return emit_use(n);
            case NodeKind::RealmDecl:   return emit_realm(n);
            case NodeKind::ExternDecl:  return emit_extern(n);
            case NodeKind::UnsafeBlock: return n.children.empty() ? "{}" : emit_block(*n.children[0]);
            case NodeKind::CapsuleBlock: return emit_capsule(n);
            default:
                return "/* unknown stmt kind " + std::to_string((int)n.kind) + " */;";
        }
    }

    // ── Variable declarations ─────────────────────────────────
    std::string ASTTranspiler::emit_var_decl(const ASTNode& n, bool is_const) {
        // atom (is_const == true) maps to XPhage's own
        // "no-reassignment" convention, not to C++ const-correctness
        // — those are different things. A struct value with impl
        // methods that mutate self (e.g. the language book's
        // `from_json` example, which assigns self.title/self.content/
        // self.author) needs a non-const receiver to call such a
        // method on at all; XPhage has no separate "atom of a type
        // whose methods might mutate" restriction the way Rust's
        // `mut` split enforces, so emitting a real C++ `const` here
        // would reject perfectly valid XPhage programs (a `const
        // struct` can't call a non-const member function, C++ error,
        // not an XPhage-level one) rather than just prevent
        // reassignment the way `atom` is actually meant to. Only
        // scalar/string atoms (never spawn-constructed) still get
        // `const` — for those, "no reassignment" and "no mutation"
        // coincide, so the stricter C++ mapping doesn't cost anything
        // real.
        bool spawn_constructed = !n.children.empty() && n.children[0] &&
                                  n.children[0]->kind == NodeKind::SpawnExpr;
        // `const` only when the value is PROVABLY a scalar/string. The old
        // rule exempted just a direct `spawn`; an atom initialized from a call
        // that returns a struct (`atom c = box.rebox(9)`, `atom t = make_todo()`)
        // kept a C++ `const` and then rejected every method call on it. The
        // no-reassignment guarantee does not depend on C++ const at all —
        // the semantic analyzer already rejects it (XP2030).
        auto is_scalar_type = [&](const std::string& t) {
            return t == "int" || t == "float" || t == "bool" || t == "str" || t == "char" ||
                   t == "i8" || t == "i16" || t == "i32" || t == "isize" ||
                   t == "u8" || t == "u16" || t == "u32" || t == "u64" || t == "usize" || t == "f32";
        };
        bool known_scalar = false;
        if (!n.extra.empty()) {
            known_scalar = is_scalar_type(strip_ownership(n.extra));
        } else if (!n.children.empty() && n.children[0] && !spawn_constructed) {
            known_scalar = is_scalar_type(strip_ownership(init_type_of(*n.children[0])));
        }
        std::string type_kw = (is_const && !spawn_constructed && known_scalar) ? "const " : "";
        // A closure binding with no annotation still needs its real
        // std::function type (auto would deduce it too, but the
        // explicit type is what later assignments check against).
        std::string declared = n.extra;
        if (declared.empty() && !n.children.empty() && n.children[0]) {
            std::string it = init_type_of(*n.children[0]);
            if (fntype::is_fn_type(it)) declared = it;
        }
        std::string type = declared.empty() ? "auto" : cpp_type(declared);
        // Emit the initializer BEFORE registering the new local: in
        // `shadow n = n + 1` inside a closure, the initializer reads
        // the captured outer `n`; only afterwards does the local
        // shadow it.
        std::string init;
        if (!n.children.empty() && n.children[0])
            init = " = " + emit_expr(n.children[0]);
        if (!declared.empty()) {
            var_types_[n.value] = strip_ownership(declared);
        } else if (spawn_constructed && n.children[0]) {
            var_types_[n.value] = n.children[0]->value;
        } else if (!n.children.empty() && n.children[0]) {
            std::string it = init_type_of(*n.children[0]);
            if (!it.empty()) var_types_[n.value] = strip_ownership(it);
        }
        rename_shadow(n.value);
        return type_kw + type + " " + cpp_name(n.value) + init + ";";
    }

    // atom (lo, hi) = min_max(numbers) — evaluate the initializer
    // once into a hidden temp (so a side-effecting initializer, e.g.
    // a function call, only runs once), then bind each name via
    // std::get<N>(temp). Uses a real C++ statement sequence (not
    // structured bindings — `auto [lo, hi] = ...` — since this
    // backend's statement-emission model produces a single string per
    // statement and structured bindings can't easily be threaded
    // through the same "is this atom or shadow" const-handling
    // emit_var_decl already does; a temp + individual std::get bindings
    // achieves the identical result and stays consistent with how
    // every other declaration form in this file is emitted).
    std::string ASTTranspiler::emit_tuple_destructure(const ASTNode& n) {
        if (n.children.empty()) return "/* empty tuple destructure */";
        size_t init_idx = n.children.size() - 1;
        std::ostringstream s;
        std::string tmp = "_xp_tup_" + std::to_string(reinterpret_cast<uintptr_t>(&n));
        std::string init_type = init_type_of(*n.children[init_idx]);
        s << "auto " << tmp << " = " << emit_expr(n.children[init_idx]) << ";";
        bool is_atom = (n.value == "atom");
        std::vector<std::string> elems;
        {
            std::string t = strip_ownership(init_type);
            if (t.size() >= 2 && t.front() == '(' && t.back() == ')')
                elems = fntype::split_top_level(t.substr(1, t.size() - 2));
        }
        for (size_t i = 0; i < init_idx; i++) {
            if (!n.children[i]) continue;
            s << " " << (is_atom ? "const " : "") << "auto " << cpp_name(n.children[i]->value)
              << " = std::get<" << i << ">(" << tmp << ");";
            if (i < elems.size()) var_types_[n.children[i]->value] = strip_ownership(elems[i]);
            rename_shadow(n.children[i]->value);
        }
        return s.str();
    }

    std::string ASTTranspiler::emit_const_decl(const ASTNode& n) {
        std::string type = n.extra.empty() ? "auto" : cpp_type(n.extra);
        std::string decl = "constexpr " + type + " " + cpp_name(n.value);
        if (!n.children.empty()) decl += " = " + emit_expr(n.children[0]);
        return decl + ";";
    }

    std::string ASTTranspiler::emit_flux_decl(const ASTNode& n) {
        std::string type = n.extra.empty() ? "auto" : cpp_type(n.extra);
        std::string decl = "Flux<" + type + "> " + cpp_name(n.value);
        if (!n.children.empty()) decl += "{" + emit_expr(n.children[0]) + "}";
        return decl + ";";
    }

    // Forward declaration for a module/realm flux global, emitted
    // before the Types section so forge field defaults (and the
    // closures in them, which resolve globals live) can name it
    // while its definition stays deferred. Empty when the flux
    // has no declared type to declare.
    std::string ASTTranspiler::emit_flux_extern_decl(const ASTNode& n) {
        if (n.extra.empty() || n.value.empty()) return "";
        return "extern Flux<" + cpp_type(strip_ownership(n.extra)) + "> " +
               cpp_name(n.value) + ";\n";
    }

    // ── beam → std::cout ─────────────────────────────────────
    std::string ASTTranspiler::emit_beam(const ASTNode& n) {
        if (n.children.empty()) return "std::cout << std::endl;";
        return "std::cout << _xp_show(" + emit_expr(n.children[0]) + ") << std::endl;";
    }

    // ── bypass → std::system ─────────────────────────────────
    std::string ASTTranspiler::emit_bypass(const ASTNode& n) {
        if (n.children.empty()) return "// bypass: no cmd";
        return "std::system(static_cast<std::string>(" + emit_expr(n.children[0]) + ").c_str());";
    }

    // ── quantum → std::thread ────────────────────────────────
    std::string ASTTranspiler::emit_quantum(const ASTNode& n) {
        std::ostringstream s;
        s << "std::thread([&]() ";
        if (!n.children.empty() && n.children[0] && n.children[0]->kind == NodeKind::Block) {
            s << emit_block(*n.children[0]);
        } else if (!n.value.empty()) {
            s << "{ std::cout << \"[quantum] \" << \"" << escape_str(n.value) << "\" << std::endl; }";
        } else {
            s << "{}";
        }
        s << ").detach();";
        return s.str();
    }

    // ── scan → std::cin ───────────────────────────────────────
    std::string ASTTranspiler::emit_scan(const ASTNode& n) {
        if (n.value.empty()) return "// scan: no variable";
        return "std::cin >> " + ident_cpp(n.value) + ";";
    }

    // ── chronos → std::this_thread::sleep_for ────────────────
    std::string ASTTranspiler::emit_chronos(const ASTNode& n) {
        std::string dur = n.children.empty() ? "0" : emit_expr(n.children[0]);
        return "std::this_thread::sleep_for(std::chrono::milliseconds(" + dur + "));";
    }

    // ── if / elif / else ─────────────────────────────────────
    std::string ASTTranspiler::emit_if(const ASTNode& n) {
        if (n.children.size() < 2) return "// malformed if";
        std::ostringstream s;
        s << "if (" << emit_expr(n.children[0]) << ") ";
        s << emit_block(*n.children[1]);
        for (size_t i = 2; i < n.children.size(); i++) {
            auto& child = n.children[i];
            if (!child) continue;
            if (child->kind == NodeKind::ElifStmt) {
                s << " else if (" << emit_expr(child->children[0]) << ") ";
                s << emit_block(*child->children[1]);
            } else if (child->kind == NodeKind::ElseStmt) {
                s << " else ";
                s << emit_block(*child->children[0]);
            }
        }
        return s.str();
    }

    // ── while ────────────────────────────────────────────────
    std::string ASTTranspiler::emit_while(const ASTNode& n) {
        if (n.children.size() < 2) return "// malformed while";
        return "while (" + emit_expr(n.children[0]) + ") " + emit_block(*n.children[1]);
    }

    // ── for var in iterable ───────────────────────────────────
    std::string ASTTranspiler::emit_for(const ASTNode& n) {
        if (n.children.size() < 2) return "// malformed for";
        std::string loop_var = cpp_name(n.value);
        auto& iterable = n.children[0];
        // Iterable first (it may read a captured variable the loop
        // variable shadows), then the loop variable shadows captures
        // for the body. var_types_ likewise, restored afterwards.
        std::string iter_type = resolve_var_type(*iterable);
        auto saved_type = var_types_.find(n.value);
        std::pair<bool, std::string> saved = {
            saved_type != var_types_.end(),
            saved_type != var_types_.end() ? saved_type->second : std::string()};
        std::string head;
        if (iterable && iterable->kind == NodeKind::RangeExpr) {
            std::string start = emit_expr(iterable->children[0]);
            std::string end   = emit_expr(iterable->children[1]);
            auto vt = n.attrs.find("var_ty");
            std::string vtype = vt != n.attrs.end() ? cpp_type(vt->second) : "long long";
            head = "for (" + vtype + " " + loop_var + " = " + start + "; " +
                   loop_var + " < " + end + "; ++" + loop_var + ") ";
            var_types_[n.value] = vt != n.attrs.end() ? vt->second : "int";
        } else {
            // Snapshot semantics, matching XIL/LLVM: the iterable is
            // copied once before iteration, so mutating the original
            // Vec inside the body does not affect the iteration (and
            // cannot invalidate iterators). Elements are copies too;
            // a closure element still shares its environment.
            std::string snap = "_xp_for_snap_" +
                std::to_string(reinterpret_cast<uintptr_t>(&n));
            // recv_expr, not emit_expr: a flux Vec's stored value
            // is `<name>.value`; iterating the Flux<T> wrapper
            // itself has no begin/end.
            head = "{ auto " + snap + " = " + recv_expr(*iterable) +
                   "; for (auto " + loop_var + " : " + snap + ") ";
            auto args = coll_args(iter_type);
            if (iter_type.compare(0, 4, "Vec<") == 0 && args.size() == 1)
                var_types_[n.value] = args[0];
        }
        rename_scopes_.emplace_back();
        rename_shadow(n.value);
        std::string body = emit_block(*n.children[1]);
        rename_scopes_.pop_back();
        if (saved.first) var_types_[n.value] = saved.second;
        else var_types_.erase(n.value);
        if (!(iterable && iterable->kind == NodeKind::RangeExpr))
            return head + body + " }";
        return head + body;
    }

    // ── return ────────────────────────────────────────────────
    std::string ASTTranspiler::emit_return(const ASTNode& n) {
        if (!n.children.empty())
            return "return " + emit_expr(n.children[0]) + ";";
        // Bare `return`: allowed everywhere, with one meaning on
        // every backend. In main it exits 0 (C++ main returns int
        // whatever XPhage declared, so a plain `return;` there was
        // a C++ compile error); in a void pulse it is `return;`;
        // in a value pulse it returns the type's default value
        // (0 / 0.0 / false / "" / empty container), matching the
        // XIL emitter's `return {};` and LLVM's null value for the
        // return type. Spelled through a value-initialised local
        // because neither `return T{};` nor `return T();` is valid
        // C++ for a multi-word type (`long long`, XPhage's int).
        if (cur_fn_is_main_) return "return 0;";
        if (cur_fn_ret_xp_.empty() || cur_fn_ret_xp_ == "void" ||
            cur_fn_ret_xp_ == "auto")
            return "return;";
        return "return []{ " + cpp_type(cur_fn_ret_xp_) +
               " _xp_default{}; return _xp_default; }();";
    }

    // ── probe → if/else chain ────────────────────────────────
    std::string ASTTranspiler::emit_probe(const ASTNode& n) {
        if (n.children.empty()) return "// probe: no subject";
        std::string subj = emit_expr(n.children[0]);
        std::string tmp = "_probe_" + std::to_string(reinterpret_cast<uintptr_t>(&n));
        std::ostringstream s;
        s << "{ auto " << tmp << " = " << subj << ";\n";
        bool first = true;
        for (size_t i = 1; i < n.children.size(); i++) {
            auto& arm = n.children[i];
            if (!arm || arm->kind != NodeKind::ProbeArm) continue;
            // Probe bindings registered in var_types_ for this arm's
            // body emission (restored after it): without this, a
            // binding whose payload is a Vec/Map/Set got a correct
            // C++ `auto` declaration but method calls on it
            // (.len()/.get()/...) were emitted raw, because the
            // method dispatch resolves receivers through var_types_.
            std::vector<std::pair<std::string, std::pair<bool, std::string>>> saved_bindings;
            std::vector<std::string> arm_bindings;
            s << indent();
            if (!first) s << "else ";
            // An enum-qualified pattern ("EnumName.Variant", optionally
            // with a binding for a data-carrying variant — see
            // parse_probe_stmt) needs a tag comparison against the
            // subject's concrete enum representation, not the plain
            // value-equality check a literal/identifier pattern uses.
            // Detected the same way MemberExpr/CallExpr detect
            // variant-construction: checking whether the pattern's
            // prefix (before the first '.') names a known enum.
            size_t dot = arm->value.rfind('.');
            std::string enum_name = (dot == std::string::npos) ? "" : arm->value.substr(0, dot);
            bool is_enum_pattern = !enum_name.empty() && enum_decls_.count(enum_name) > 0;
            if (is_enum_pattern) {
                std::string variant_name = arm->value.substr(dot + 1);
                std::string cpp_enum = cpp_type(enum_name);
                std::string cpp_variant = cpp_name(variant_name);
                s << "if (" << tmp << ".xp_tag == " << cpp_enum << "::XpTag::" << cpp_variant << ") {\n";
                indent_level_++;
                auto bit = arm->attrs.find("bindings");
                if (bit != arm->attrs.end() && !bit->second.empty()) {
                    // Bind every named payload field. A single-field
                    // variant stores its value directly as the variant
                    // alternative; a multi-field variant (`Point(int,
                    // int)`) stores a std::tuple (see emit_enum), so field
                    // j is std::get<j> of that tuple. Previously only the
                    // FIRST name was bound, and to the whole alternative,
                    // so `diverge Msg.Point(x, y)` bound x to the tuple
                    // and never declared y ("'y' was not declared").
                    // Real C++ scoping here (unlike the XIL path's
                    // goto-based control flow) lets each local be
                    // declared directly inside the if block.
                    std::vector<std::string> bnames;
                    {
                        const std::string& joined = bit->second;
                        size_t start = 0;
                        while (start <= joined.size()) {
                            size_t comma = joined.find(',', start);
                            std::string nm = joined.substr(
                                start, comma == std::string::npos ? std::string::npos : comma - start);
                            if (!nm.empty()) bnames.push_back(nm);
                            if (comma == std::string::npos) break;
                            start = comma + 1;
                        }
                    }
                    // Find the variant's index within its enum decl (which
                    // std::variant alternative), and how many payload
                    // fields it declares.
                    auto eit = enum_decls_.find(enum_name);
                    size_t idx = 0;
                    size_t nfields = 0;
                    if (eit != enum_decls_.end()) {
                        size_t k = 0;
                        for (auto& v : eit->second->children) {
                            if (v && v->kind == NodeKind::EnumVariant) {
                                if (v->value == variant_name) { idx = k; nfields = v->children.size(); break; }
                                k++;
                            }
                        }
                    }
                    if (nfields > 1) {
                        for (size_t bj = 0; bj < bnames.size() && bj < nfields; bj++) {
                            s << indent() << "auto " << cpp_name(bnames[bj]) << " = std::get<" << bj
                              << ">(std::get<" << idx << ">(" << tmp << ".payload));\n";
                        }
                    } else if (!bnames.empty()) {
                        s << indent() << "auto " << cpp_name(bnames[0]) << " = std::get<" << idx
                          << ">(" << tmp << ".payload);\n";
                    }
                    arm_bindings = bnames;
                    // Register each binding's payload type (the
                    // variant field's declared type) for the arm
                    // body; restored after the body is emitted.
                    if (eit != enum_decls_.end()) {
                        for (auto& v : eit->second->children) {
                            if (!v || v->kind != NodeKind::EnumVariant || v->value != variant_name) continue;
                            for (size_t bj = 0; bj < bnames.size() && bj < v->children.size(); bj++) {
                                if (!v->children[bj] || v->children[bj]->extra.empty()) continue;
                                auto prev = var_types_.find(bnames[bj]);
                                saved_bindings.push_back({bnames[bj],
                                    {prev != var_types_.end(),
                                     prev != var_types_.end() ? prev->second : std::string()}});
                                var_types_[bnames[bj]] = strip_ownership(v->children[bj]->extra);
                            }
                            break;
                        }
                    }
                }
            } else if (arm->value == "_") {
                s << "{ // wildcard\n";
                indent_level_++;
            } else {
                s << "if (" << tmp << " == ";
                // string vs number
                bool is_str = !arm->value.empty() &&
                    (arm->value.front() == '"' || isalpha(arm->value.front()) || arm->value.front() == '_');
                if (is_str && arm->value != "true" && arm->value != "false")
                    s << "std::string(\"" << escape_str(arm->value) << "\")";
                else
                    s << arm->value;
                s << ") {\n";
                indent_level_++;
            }
            rename_scopes_.emplace_back();
            for (auto& bn : arm_bindings) rename_shadow(bn);
            if (!arm->children.empty()) {
                if (arm->children[0]->kind == NodeKind::Block)
                    s << indent() << emit_block(*arm->children[0]) << "\n";
                else
                    s << indent() << emit_expr(arm->children[0]) << ";\n";
            }
            rename_scopes_.pop_back();
            for (auto& sb : saved_bindings) {
                if (sb.second.first) var_types_[sb.first] = sb.second.second;
                else var_types_.erase(sb.first);
            }
            indent_level_--;
            s << indent() << "}\n";
            first = false;
            // First-match semantics (the IR backends' probe
            // lowering): a wildcard arm matches everything, so
            // arms after it are unreachable. Emitting them as
            // further `else` branches produced invalid C++
            // ("else without a previous if") — found by the
            // Phase 7 formal-core differential test, which
            // generates wildcard arms in any position.
            if (arm->value == "_") break;
        }
        s << indent() << "}";
        return s.str();
    }

    // ── emit → EventBus::global().emit(...) ───────────────────
    std::string ASTTranspiler::emit_emit(const ASTNode& n) {
        std::ostringstream s;
        s << "EventBus::global().emit(\"" << escape_str(n.value) << "\", {";
        bool first = true;
        for (auto& [k, v] : n.attrs) {
            if (!first) s << ", ";
            s << "{\"" << escape_str(k) << "\", " << v << "}";
            first = false;
        }
        s << "});";
        return s.str();
    }

    // ── vortex → try/catch/finally ───────────────────────────
    // Without a finally block this is the plain C++ try/catch it
    // always was. With one, the cleanup block becomes a
    // capture-by-reference lambda held by an RAII guard for the
    // whole statement (see _xp_finally_guard in the preamble):
    // the guard is declared before the try, so its destructor
    // runs after the catch block and on break/continue/return/
    // exception exits alike. The lambda is emitted first, in the
    // enclosing rename scope, so names in the finally block
    // resolve to the outer bindings — never to a try/catch-local
    // shadow of the same name.
    std::string ASTTranspiler::emit_vortex(const ASTNode& n) {
        const ASTNode* catch_block = nullptr;
        const ASTNode* finally_block = nullptr;
        for (size_t i = 1; i < n.children.size(); i++) {
            if (!n.children[i]) continue;
            if (n.children[i]->kind == NodeKind::FinallyStmt) {
                if (!n.children[i]->children.empty())
                    finally_block = n.children[i]->children[0].get();
            } else {
                catch_block = n.children[i].get();
            }
        }
        std::ostringstream s;
        if (finally_block) {
            std::string id = std::to_string(finally_counter_++);
            s << "{\n";
            indent_level_++;
            s << indent() << "auto _xp_finally_fn_" << id << " = [&]() ";
            s << emit_block(*finally_block);
            s << ";\n";
            s << indent() << "_xp_finally_guard<decltype(_xp_finally_fn_" << id
              << ")> _xp_finally_guard_" << id << "{_xp_finally_fn_" << id << "};\n";
            s << indent();
        }
        if (!catch_block && !finally_block) {
            // A bare `vortex { ... }` is just a block; C++ `try`
            // without a handler is ill-formed, so emit the block.
            if (!n.children.empty()) s << emit_block(*n.children[0]);
            return s.str();
        }
        s << "try ";
        if (!n.children.empty()) s << emit_block(*n.children[0]);
        if (catch_block) {
            std::string evar = n.value.empty() ? "_ex_" : n.value;
            s << " catch (const std::exception& " << evar << ") ";
            rename_scopes_.emplace_back();
            rename_shadow(evar);
            s << emit_block(*catch_block);
            rename_scopes_.pop_back();
        } else if (finally_block) {
            // C++ has no try/finally: a catch-all that rethrows
            // keeps the guard ordering (cleanup, then propagation)
            // identical to the catch case.
            s << " catch (...) { throw; }";
        }
        if (finally_block) {
            s << "\n";
            indent_level_--;
            s << indent() << "}";
        }
        return s.str();
    }

    // ── yield → co_yield (requires coroutine support) ────────
    std::string ASTTranspiler::emit_yield(const ASTNode& n) {
        if (n.children.empty()) return "co_return;";
        return "co_yield " + emit_expr(n.children[0]) + ";";
    }

    // A named pulse used as a closure value. Plain/realm pulses
    // convert from their function pointer; an associated function
    // is a C++ member function, so it gets a forwarding lambda.
    std::string ASTTranspiler::emit_pulse_value(const ASTNode& n) {
        std::string fn_type = n.attrs.at("pulse_value");
        std::string name = n.attrs.count("pulse_name") ? n.attrs.at("pulse_name") : n.value;
        std::vector<std::string> parts;
        size_t pos = 0, prev = 0;
        while ((pos = name.find("::", prev)) != std::string::npos) {
            parts.push_back(name.substr(prev, pos - prev));
            prev = pos + 2;
        }
        parts.push_back(name.substr(prev));
        std::string qualified;
        for (size_t i = 0; i < parts.size(); i++) {
            if (i) qualified += "::";
            qualified += cpp_name(parts[i]);
        }
        bool assoc = n.attrs.count("pulse_kind") && n.attrs.at("pulse_kind") == "assoc";
        if (assoc && parts.size() >= 2) {
            // Assoc functions are hoisted to free functions
            // Type__fn (Realm::Type__fn), not C++ members.
            qualified.clear();
            for (size_t i = 0; i + 2 < parts.size(); i++) {
                if (i) qualified += "::";
                qualified += cpp_name(parts[i]);
            }
            if (!qualified.empty()) qualified += "::";
            qualified += cpp_name(parts[parts.size() - 2]) + "__" +
                         cpp_name(parts.back());
            return cpp_type(fn_type) + "(&" + qualified + ")";
        }
        if (!assoc)
            return cpp_type(fn_type) + "(&" + qualified + ")";
        std::vector<std::string> ps;
        std::string r;
        fntype::split_fn_type(fn_type, ps, r);
        std::string sig, args;
        for (size_t i = 0; i < ps.size(); i++) {
            if (i) { sig += ", "; args += ", "; }
            sig += cpp_type(ps[i]) + " _xp_a" + std::to_string(i);
            args += "_xp_a" + std::to_string(i);
        }
        return cpp_type(fn_type) + "([](" + sig + ") -> " + cpp_type(r) +
               " { return " + qualified + "(" + args + "); })";
    }

    // Call through a closure value, with the empty-closure guard:
    // a default-constructed closure (bare `return`, forge field
    // default) panics with a named message instead of throwing
    // std::bad_function_call. The callee is evaluated once.
    std::string ASTTranspiler::emit_closure_call(const std::string& callee_expr,
                                  const std::vector<std::string>& args) {
        std::string joined;
        for (size_t i = 0; i < args.size(); i++) {
            if (i) joined += ", ";
            joined += args[i];
        }
        return "[&]{ auto&& _xp_f = (" + callee_expr +
               "); if (!_xp_f) panic(\"called an empty closure "
               "(it was never assigned a value)\"); return _xp_f(" + joined + "); }()";
    }

    // ── Expression emission ───────────────────────────────────
    std::string ASTTranspiler::emit_expr(const ASTNodePtr& n) {
        if (!n) return "/* null expr */";
        return emit_expr_node(*n);
    }

    std::string ASTTranspiler::emit_expr_node(const ASTNode& n) {
        switch (n.kind) {
            case NodeKind::CharLit:
                return "static_cast<char32_t>(" + n.value + ")";
            case NodeKind::IntLit: {
                auto t = n.attrs.find("ty");
                if (t == n.attrs.end()) {
                    // An unsuffixed literal is the language's `int`, which is 64-bit.
                    // Emitted bare, C++ gives it type `int` (32-bit), and since
                    // `shadow n = 0` becomes `auto n = 0;` the variable itself was a
                    // 32-bit int that silently wrapped past 2^31 (only on this
                    // backend; XIL and LLVM were already 64-bit). `LL` makes `auto`
                    // deduce long long; a value past i64's max needs `ULL`.
                    unsigned long long uv = std::strtoull(n.value.c_str(), nullptr, 0);
                    bool past_i64 = uv > 9223372036854775807ULL;
                    return n.value + (past_i64 ? "ULL" : "LL");
                }
                // Extended numeric literal: exact text, never through
                // a binary float / 64-bit integer (a bigint literal
                // may exceed u64, a decimal literal keeps its scale).
                if (t->second == "bigint")
                    return "_xp_bigint::parse(\"" + n.value + "\")";
                if (t->second == "decimal")
                    return "_xp_decimal::parse(\"" + n.value + "\")";
                // a typed literal is an exact value of its type (ULL: values past i64's max)
                return "static_cast<" + cpp_type(t->second) + ">(" + n.value + "ULL)";
            }
            case NodeKind::FloatLit: {
                auto t = n.attrs.find("ty");
                if (t == n.attrs.end()) return n.value;
                if (t->second == "decimal")
                    return "_xp_decimal::parse(\"" + n.value + "\")";
                return "static_cast<" + cpp_type(t->second) + ">(" + n.value + ")";
            }
            case NodeKind::BoolLit:   return n.value;
            case NodeKind::NullLit:   return "nullptr";
            case NodeKind::StringLit:
                return xp_cpp_string_literal(n.value);
            case NodeKind::FStringLit:
                return emit_fstring(n.value, &n.children);
            case NodeKind::Identifier:
                if (n.attrs.count("pulse_value")) return emit_pulse_value(n);
                // An extern name used as a value refers to the
                // `_xp_extern_` alias declaration (emit_extern) --
                // unless a local/parameter/global of the same name
                // shadows it (core's pow_int(base, exp) beside
                // libm exp is the case that bit).
                if (extern_str_params_.count(n.value) &&
                    !var_types_.count(n.value) &&
                    !global_types_.count(n.value))
                    return extern_cpp_name(n.value);
                return ident_cpp(n.value);
            case NodeKind::PathExpr: {
                if (n.attrs.count("pulse_value")) return emit_pulse_value(n);
                // Realm::Enum::Variant (fieldless construction).
                {
                    size_t cc = n.value.rfind("::");
                    if (cc != std::string::npos &&
                        enum_decls_.count(n.value.substr(0, cc)))
                        return cpp_type(n.value.substr(0, cc)) + "::make_" +
                               cpp_name(n.value.substr(cc + 2)) + "()";
                }
                // Realm::member — sanitize each segment independently
                // so it matches any C++-reserved-keyword renaming
                // applied to the realm/namespace declaration itself.
                std::vector<std::string> parts;
                size_t pos = 0, prev = 0;
                while ((pos = n.value.find("::", prev)) != std::string::npos) {
                    parts.push_back(n.value.substr(prev, pos - prev));
                    prev = pos + 2;
                }
                parts.push_back(n.value.substr(prev));
                std::string out;
                for (size_t i = 0; i < parts.size(); i++) {
                    if (i > 0) out += "::";
                    out += cpp_name(parts[i]);
                }
                return out;
            }

            case NodeKind::BinaryOp: {
                if (n.children.size() < 2) return "/* bad binop */";
                std::string op = n.value;
                // and/or → &&/||
                if (op == "and") op = "&&";
                if (op == "or")  op = "||";
                if (op == "not") return "!(" + emit_expr(n.children[0]) + ")";
                // Typed (sized) operands: the numeric typer recorded the type both
                // sides share. Arithmetic wraps at that width (narrow types are
                // promoted to int by C++, so the result is cast back); shifts mask
                // the count. Comparisons need nothing beyond the operands' own types.
                {
                    auto ot = n.attrs.find("opty");
                    if (ot != n.attrs.end()) {
                        std::string C = cpp_type(ot->second);
                        std::string l = emit_expr(n.children[0]), r = emit_expr(n.children[1]);
                        if (ot->second == "bigint" && (op == "<<" || op == ">>"))
                            return "(" + l + " " + op + " (long long)(" + r + "))";
                        if (op == "<<") return "_xp_shl<" + C + ">(" + l + ", " + r + ")";
                        if (op == ">>") return "_xp_shr<" + C + ">(" + l + ", " + r + ")";
                        if (op == "/" || op == "%") {
                            // Extended types carry their own zero
                            // check (and SIMD float lanes keep IEEE
                            // division), so emit the operator itself.
                            if (ot->second == "decimal" || ot->second == "bigint" ||
                                ot->second == "f32x4" || ot->second == "f64x2" ||
                                ot->second == "i32x4" || ot->second == "i64x2")
                                return "(" + l + " " + op + " " + r + ")";
                            return "_xp_" + std::string(op == "/" ? "idiv" : "imod") +
                                   "<" + C + ">(" + l + ", " + r + ")";
                        }
                        if (op == "+" || op == "-" || op == "*" ||
                            op == "&" || op == "|" || op == "^")
                            return "static_cast<" + C + ">(" + l + " " + op + " " + r + ")";
                        return "(" + l + " " + op + " " + r + ")";
                    }
                }
                if (op == "/" || op == "%")
                    return "_xp_" + std::string(op == "/" ? "div" : "mod") + "(" +
                           emit_expr(n.children[0]) + ", " + emit_expr(n.children[1]) + ")";
                // Bitwise operators pass through directly
                // << >> ^ & | are valid C++ operators
                return "(" + emit_expr(n.children[0]) + " " + op + " " + emit_expr(n.children[1]) + ")";
            }

            case NodeKind::UnaryOp:
                if (n.children.empty()) return n.value;
                {
                    auto t = n.attrs.find("ty");
                    if (t != n.attrs.end() && (n.value == "-" || n.value == "~"))
                        return "static_cast<" + cpp_type(t->second) + ">(" + n.value +
                               emit_expr(n.children[0]) + ")";
                }
                if (n.value == "~") return "(~" + emit_expr(n.children[0]) + ")";
                return "(" + n.value + emit_expr(n.children[0]) + ")";

            case NodeKind::AssignExpr: {
                if (n.children.size() < 2) return "/* bad assign */";
                std::string op = n.value; // =, +=, -=, *=, /=
                // String append fast path: `s = s + rhs` (pure
                // rhs, same place) emits `s += rhs` so the
                // std::string grows amortized instead of copying
                // whole every iteration. `s += rhs` already emits
                // the C++ compound form below. The purity rule
                // matches the other backends (the general form
                // reads s before evaluating rhs).
                const ASTNode* append_rhs_node = nullptr;
                if (op == "=" && n.children[0] && n.children[1]) {
                    const ASTNode& r = *n.children[1];
                    std::function<bool(const ASTNode&)> pure =
                        [&](const ASTNode& e) -> bool {
                        if (e.kind == NodeKind::CallExpr ||
                            e.kind == NodeKind::AssignExpr ||
                            e.kind == NodeKind::ProcExpr ||
                            e.kind == NodeKind::AwaitExpr)
                            return false;
                        for (auto& c : e.children)
                            if (c && !pure(*c)) return false;
                        return true;
                    };
                    std::function<bool(const ASTNode&, const ASTNode&)> same =
                        [&](const ASTNode& a, const ASTNode& b) -> bool {
                        if (a.kind != b.kind) return false;
                        if (a.kind == NodeKind::Identifier)
                            return a.value == b.value;
                        if (a.kind == NodeKind::MemberExpr)
                            return a.value == b.value &&
                                   a.children.size() == 1 &&
                                   b.children.size() == 1 &&
                                   a.children[0] && b.children[0] &&
                                   same(*a.children[0], *b.children[0]);
                        if (a.kind == NodeKind::IndexExpr)
                            return a.children.size() == 2 &&
                                   b.children.size() == 2 &&
                                   a.children[0] && b.children[0] &&
                                   a.children[1] && b.children[1] &&
                                   same(*a.children[0], *b.children[0]) &&
                                   a.children[1]->kind ==
                                       b.children[1]->kind &&
                                   a.children[1]->value ==
                                       b.children[1]->value &&
                                   (a.children[1]->kind ==
                                        NodeKind::Identifier ||
                                    a.children[1]->kind ==
                                        NodeKind::IntLit);
                        return false;
                    };
                    if (r.kind == NodeKind::BinaryOp && r.value == "+" &&
                        r.children.size() == 2 && r.children[0] &&
                        r.children[1] &&
                        same(*n.children[0], *r.children[0]) &&
                        pure(*r.children[1]) &&
                        (strip_ownership(resolve_var_type(*n.children[0])) ==
                             "str" ||
                         strip_ownership(resolve_var_type(*r.children[1])) ==
                             "str" ||
                         r.children[1]->kind == NodeKind::StringLit))
                        append_rhs_node = r.children[1].get();
                }
                {
                    auto ot = n.attrs.find("opty");
                    if (ot != n.attrs.end() && (op == "<<=" || op == ">>=")) {
                        std::string lhs = emit_expr(n.children[0]);
                        return lhs + " = _xp_" + (op == "<<=" ? "shl" : "shr") + "<" + cpp_type(ot->second) +
                               ">(" + lhs + ", " + emit_expr(n.children[1]) + ")";
                    }
                }
                // `v[i] = x` on a SIMD lane vector: lanes are values,
                // so write back a with_lane copy (receiver once).
                if (n.children[0] && n.children[0]->kind == NodeKind::IndexExpr &&
                    n.children[0]->children.size() >= 2) {
                    auto& idx = n.children[0];
                    std::string rvt = resolve_var_type(*idx->children[0]);
                    if (rvt.rfind("_xp_", 0) == 0) rvt = rvt.substr(4);
                    if (rvt != "f32x4" && rvt != "f64x2" && rvt != "i32x4" && rvt != "i64x2") {
                        auto ait = idx->children[0]->attrs.find("ty");
                        if (ait != idx->children[0]->attrs.end()) rvt = ait->second;
                    }
                    if (rvt == "f32x4" || rvt == "f64x2" || rvt == "i32x4" || rvt == "i64x2") {
                        std::string recv = recv_expr(*idx->children[0]);
                        std::string at = emit_expr(idx->children[1]);
                        std::string rhs = emit_expr(n.children[1]);
                        std::string val = op == "=" ? rhs
                            : (op == "/=" || op == "%=")
                                ? "_xp_" + std::string(op == "/=" ? "div" : "mod") +
                                      "(_xp_v.lane(_xp_i), " + rhs + ")"
                                : "(_xp_v.lane(_xp_i) " + op.substr(0, op.size() - 1) +
                                      " (" + rhs + "))";
                        return "[&]{ auto&& _xp_v = (" + recv + "); auto _xp_i = (long long)(" +
                               at + "); _xp_v = _xp_v.with_lane(_xp_i, " + val +
                               "); return _xp_v.lane(_xp_i); }()";
                    }
                }
                // `v[i] = x`: the bounds-checked get returns a copy,
                // so index assignment needs its own emission that
                // writes through a reference (receiver/index once).
                if (n.children[0] && n.children[0]->kind == NodeKind::IndexExpr &&
                    n.children[0]->children.size() >= 2) {
                    auto& idx = n.children[0];
                    std::string rvt = resolve_var_type(*idx->children[0]);
                    if (rvt.compare(0, 4, "Vec<") == 0) {
                        std::string recv = recv_expr(*idx->children[0]);
                        std::string at = emit_expr(idx->children[1]);
                        std::string rhs = append_rhs_node
                            ? emit_expr_node(*append_rhs_node)
                            : emit_expr(n.children[1]);
                        std::string store = append_rhs_node
                            ? "_xp_v[(size_t)_xp_i] += _xp_rhs;"
                            : op == "="
                            ? "_xp_v[(size_t)_xp_i] = _xp_rhs;"
                            : (op == "/=" || op == "%=")
                                ? "_xp_v[(size_t)_xp_i] = _xp_" +
                                  std::string(op == "/=" ? "div" : "mod") +
                                  "(_xp_v[(size_t)_xp_i], _xp_rhs);"
                                : "_xp_v[(size_t)_xp_i] " + op + " _xp_rhs;";
                        return "[&]{ auto&& _xp_v = (" + recv +
                               "); auto _xp_i = (long long)(" + at +
                               "); if (_xp_i < 0 || _xp_i >= (long long)_xp_v.size())"
                               " panic(\"Vec.set: index out of range\");"
                               " auto _xp_rhs = (" + rhs + "); " + store +
                               " return _xp_v[(size_t)_xp_i]; }()";
                    }
                }
                if (op == "/=" || op == "%=") {
                    std::string lhs = emit_expr(n.children[0]);
                    std::string lt = resolve_var_type(*n.children[0]);
                    if (lt.rfind("_xp_", 0) == 0) lt = lt.substr(4);
                    auto ait = n.children[0]->attrs.find("ty");
                    if (ait != n.children[0]->attrs.end()) lt = ait->second;
                    if (lt == "decimal" || lt == "bigint" || lt == "f32x4" ||
                        lt == "f64x2" || lt == "i32x4" || lt == "i64x2")
                        return lhs + " = (" + lhs + " " + op.substr(0, 1) + " " +
                               emit_expr(n.children[1]) + ")";
                    return lhs + " = _xp_" + (op == "/=" ? "div" : "mod") + "(" + lhs +
                           ", " + emit_expr(n.children[1]) + ")";
                }
                if (append_rhs_node)
                    return recv_expr(*n.children[0]) + " += " +
                           emit_expr_node(*append_rhs_node);
                // Compound assignment writes the stored value
                // (Flux<T> has no operator+=); a plain whole
                // assignment writes the Flux itself so observers
                // are notified.
                if (op != "=")
                    return recv_expr(*n.children[0]) + " " + op + " " +
                           emit_expr(n.children[1]);
                return emit_expr(n.children[0]) + " " + op + " " + emit_expr(n.children[1]);
            }

            case NodeKind::CallExpr: {
                // Extended numeric construction: decimal("1.20"),
                // bigint("123..."), f32x4(a, b, c, d) / f32x4(splat).
                if (!n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::Identifier &&
                    (n.children[0]->value == "decimal" || n.children[0]->value == "bigint" ||
                     n.children[0]->value == "f32x4" || n.children[0]->value == "f64x2" ||
                     n.children[0]->value == "i32x4" || n.children[0]->value == "i64x2") &&
                    !var_types_.count(n.children[0]->value)) {
                    std::ostringstream cargs;
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (i > 1) cargs << ", ";
                        cargs << emit_expr(n.children[i]);
                    }
                    return cpp_type(n.children[0]->value) + "(" + cargs.str() + ")";
                }
                // A MemberExpr callee (`obj.method(...)`) names a METHOD, so it
                // must not receive the field rename (see colliding_fields_).
                callee_member_ = (!n.children.empty() && n.children[0] &&
                                  n.children[0]->kind == NodeKind::MemberExpr)
                                     ? n.children[0].get() : nullptr;
                // A forge FIELD holding a closure is called through
                // the field (with its possible __f rename), not as a
                // method — unless a real method of that name exists,
                // which wins (sema's rule too).
                if (callee_member_ && !n.children[0]->children.empty() &&
                    n.children[0]->children[0]) {
                    std::string field_type = resolve_var_type(*n.children[0]);
                    std::string obj_type = resolve_var_type(*n.children[0]->children[0]);
                    std::string bare = strip_ownership(obj_type);
                    size_t lt = bare.find('<');
                    if (lt != std::string::npos) bare = bare.substr(0, lt);
                    size_t cc = bare.rfind("::");
                    if (cc != std::string::npos) bare = bare.substr(cc + 2);
                    bool has_method = false;
                    std::string full_recv = strip_ownership(obj_type);
                    { size_t lt2 = full_recv.find('<');
                      if (lt2 != std::string::npos) full_recv = full_recv.substr(0, lt2); }
                    auto mit = impl_methods_.find(full_recv);
                    if (mit == impl_methods_.end()) mit = impl_methods_.find(bare);
                    if (mit != impl_methods_.end())
                        for (auto* m : mit->second)
                            if (m && m->value == n.children[0]->value) has_method = true;
                    if (fntype::is_fn_type(field_type) && !has_method)
                        callee_member_ = nullptr;
                }
                // `EnumName.Variant(args...)` (a data-carrying variant
                // construction, e.g. `Status.Error("msg")`) — the
                // callee is a MemberExpr whose own left side is a bare
                // Identifier matching a known enum name. Checked here
                // (before the generic callee-lowering logic below,
                // which assumes an Identifier callee) since only
                // CallExpr — not MemberExpr alone — knows whether a
                // "(" followed, which is exactly the difference
                // between "construct with these arguments" and
                // "construct with no arguments" (see MemberExpr's own
                // enum check above for the no-argument case).
                if (!n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::MemberExpr &&
                    !n.children[0]->children.empty() &&
                    (n.children[0]->children[0]->kind == NodeKind::Identifier ||
                     n.children[0]->children[0]->kind == NodeKind::PathExpr) &&
                    enum_decls_.count(n.children[0]->children[0]->value)) {
                    std::string enum_name = cpp_type(n.children[0]->children[0]->value);
                    std::string variant_name = cpp_name(n.children[0]->value);
                    std::ostringstream args;
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (i > 1) args << ", ";
                        args << emit_expr(n.children[i]);
                    }
                    return enum_name + "::make_" + variant_name + "(" + args.str() + ")";
                }
                // Realm::Enum::Variant(args...) — path-spelled
                // construction outside the realm.
                if (!n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::PathExpr) {
                    size_t cc = n.children[0]->value.rfind("::");
                    if (cc != std::string::npos &&
                        enum_decls_.count(n.children[0]->value.substr(0, cc))) {
                        std::string enum_name =
                            cpp_type(n.children[0]->value.substr(0, cc));
                        std::string variant_name =
                            cpp_name(n.children[0]->value.substr(cc + 2));
                        std::ostringstream args;
                        for (size_t i = 1; i < n.children.size(); i++) {
                            if (i > 1) args << ", ";
                            args << emit_expr(n.children[i]);
                        }
                        return enum_name + "::make_" + variant_name +
                               "(" + args.str() + ")";
                    }
                }
                // obj.method(args...) where obj is a tracked local
                // variable whose declared type is a builtin
                // Vec<T>/Map<K,V>/Set<T> (see var_types_ above). No
                // real "push"/"get"/"set"/"len"/"pop"/... method
                // exists on std::vector/map/set under those names, so
                // this must be mapped to the real STL member before
                // falling through to the generic callee-emission logic
                // below (which would otherwise emit e.g. `v.push(10)`
                // verbatim — syntactically valid-looking C++, but
                // std::vector has no such member). Mirrors the
                // XIL backend's identical mapping in emit_instr's
                // "$coll:" Call handling — kept as a separate,
                // independent implementation (rather than factored
                // into one shared table) since the two backends
                // construct their output as different data shapes
                // (a string expression here vs. an IR Call instruction
                // there) and the mapping itself is small enough that
                // duplicating it is clearer than threading a shared
                // helper through two very differently-shaped emitters.
                if (!n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::MemberExpr &&
                    !n.children[0]->children.empty() &&
                    n.children[0]->children[0]) {
                    // resolve_var_type recurses through MemberExpr
                    // chains (obj.field.method()), not just a bare
                    // Identifier — this is what makes `b.items.push(x)`
                    // resolvable, not just `atom v = spawn Vec<int>
                    // {}; v.push(x)`. Unlike the XIL backend, no
                    // pointer/copy concern exists here at all: this
                    // backend is purely expression-based, so
                    // emit_expr(...) on the receiver naturally produces
                    // the real field-access expression (`b.items`) —
                    // `b.items.push_back(x)` operates on the real
                    // field directly, with nothing to copy.
                    std::string vt = resolve_var_type(*n.children[0]->children[0]);
                    if (!vt.empty()) {
                        std::string kind = vt.compare(0, 4, "Vec<") == 0 ? "Vec"
                                          : vt.compare(0, 4, "Map<") == 0 ? "Map"
                                          : vt.compare(0, 4, "Set<") == 0 ? "Set" : "";
                        if (!kind.empty()) {
                            std::string recv = recv_expr(*n.children[0]->children[0]);
                            std::string method = n.children[0]->value;
                            std::ostringstream cargs;
                            for (size_t i = 1; i < n.children.size(); i++) {
                                if (i > 1) cargs << ", ";
                                cargs << emit_expr(n.children[i]);
                            }
                            if (kind == "Vec") {
                                if (method == "push") return recv + ".push_back(" + cargs.str() + ")";
                                if (method == "get" || method == "at")
                                    // Bounds contract, identical on every
                                    // backend: panic with this exact
                                    // message — never std::vector::at's
                                    // std::out_of_range abort (what .at()
                                    // produced here before) and never a
                                    // silent default (what LLVM returned).
                                    // The (long long) cast keeps a negative
                                    // index negative instead of wrapping
                                    // it to a huge size_t.
                                    return "[&]{ auto _xp_i = (long long)(" + emit_expr(n.children[1]) +
                                           "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                           " panic(\"Vec.get: index out of range\");" +
                                           " return " + recv + "[(size_t)_xp_i]; }()";
                                if (method == "set" && n.children.size() == 3)
                                    return "[&]{ auto _xp_i = (long long)(" + emit_expr(n.children[1]) +
                                           "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                           " panic(\"Vec.set: index out of range\");" +
                                           " auto _xp_pv = " + emit_expr(n.children[2]) + ";" +
                                           " " + recv + "[(size_t)_xp_i] = _xp_pv; return _xp_pv; }()";
                                if (method == "len" || method == "size")  return "((long long)" + recv + ".size())";
                                if (method == "pop")
                                    // An empty pop was a segfault here
                                    // (.back() on an empty vector); the
                                    // contract on every backend is now
                                    // this panic message.
                                    return "[&]{ if (" + recv + ".empty()) panic(\"Vec.pop: empty Vec\");" +
                                           " auto _xp_pv = " + recv + ".back(); " +
                                           recv + ".pop_back(); return _xp_pv; }()";
                                if (method == "clear")    return recv + ".clear()";
                                if (method == "reserve" && n.children.size() == 2)
                                    // Capacity only, never length; a
                                    // non-positive request is a no-op
                                    // on every backend (never a huge
                                    // size_t wrap).
                                    return "[&]{ auto _xp_n = (long long)(" + emit_expr(n.children[1]) +
                                           "); if (_xp_n > 0) " + recv + ".reserve((size_t)_xp_n); }()";
                                if (method == "is_empty") return "(" + recv + ".empty())";
                                if (method == "first")
                                    return "[&]{ if (" + recv + ".empty()) panic(\"Vec.first: empty Vec\");" +
                                           " return " + recv + ".front(); }()";
                                if (method == "last")
                                    return "[&]{ if (" + recv + ".empty()) panic(\"Vec.last: empty Vec\");" +
                                           " return " + recv + ".back(); }()";
                                if (method == "remove_at" && n.children.size() == 2)
                                    return "[&]{ auto _xp_i = (long long)(" + emit_expr(n.children[1]) +
                                           "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                           " panic(\"Vec.remove_at: index out of range\");" +
                                           " auto _xp_pv = " + recv + "[(size_t)_xp_i]; " +
                                           recv + ".erase(" + recv + ".begin() + _xp_i); return _xp_pv; }()";
                            } else if (kind == "Map") {
                                auto kv = coll_args(vt);
                                if (kv.size() == 2 && is_float_key(kv[0]))
                                    throw std::runtime_error("Map key type '" + kv[0] +
                                        "' is not supported (keys are int-family, bool, char, or str)");
                                if (method == "set" && n.children.size() == 3)
                                    // Parenthesised key: an f-string key emits
                                    // `[&]{...}()`, and `m[[&]{...}()]` parses
                                    // as a C++ attribute, not a subscript.
                                    return recv + "[(" + emit_expr(n.children[1]) + ")] = " + emit_expr(n.children[2]);
                                // Map.get's contract on every backend: a
                                // missing key is a panic with this exact
                                // message (the runtime panics identically
                                // on LLVM), never std::map::at's
                                // std::out_of_range abort and never a
                                // silent default.
                                // Bind the receiver ONCE: splicing `recv`
                                // twice evaluates it twice, and when it
                                // is a temporary (rows.get(0).get(k))
                                // the iterator and the end() came from
                                // two different temporaries -- dangling
                                // iterator, wrong value, no error.
                                if (method == "get")
                                    return "[&]{ auto&& _xp_m = " + recv + "; auto _xp_it = _xp_m.find(" + cargs.str() +
                                           "); if (_xp_it == _xp_m.end()) panic(\"Map.get: key not present\");" +
                                           " return _xp_it->second; }()";
                                if (method == "get_or" && n.children.size() == 3)
                                    return "[&]{ auto&& _xp_m = " + recv + "; auto _xp_it = _xp_m.find(" + emit_expr(n.children[1]) +
                                           "); return _xp_it == _xp_m.end() ? (" +
                                           emit_expr(n.children[2]) + ") : _xp_it->second; }()";
                                // Parenthesized: this string is spliced
                                // directly into a larger expression by
                                // the caller (e.g. `beam m.has(k)` →
                                // `std::cout << <this> << std::endl`),
                                // and unparenthesized `x.count(k) > 0`
                                // binds looser than `<<` in C++, so
                                // `std::cout << x.count(k) > 0` would
                                // parse as `(std::cout << x.count(k)) >
                                // 0` — a real bug caught by testing.
                                if (method == "has")    return "(" + recv + ".count(" + cargs.str() + ") > 0)";
                                if (method == "remove") return recv + ".erase(" + cargs.str() + ")";
                                if (method == "len" || method == "size")    return "((long long)" + recv + ".size())";
                                if (method == "clear")    return recv + ".clear()";
                                if (method == "is_empty") return "(" + recv + ".empty())";
                                if ((method == "keys" || method == "values") && kv.size() == 2) {
                                    // Enumeration snapshot in
                                    // insertion order (_xp_map dense
                                    // entries), matching every other
                                    // backend; sorted order is the
                                    // explicit collections helpers.
                                    std::string et = cpp_type(method == "keys" ? kv[0] : kv[1]);
                                    std::string part = method == "keys" ? "first" : "second";
                                    return "[&]{ _xp_vec<" + et + "> _xp_vs; _xp_vs.reserve(" +
                                           recv + ".size()); for (const auto& _xp_p : " + recv +
                                           ") _xp_vs.push_back(_xp_p." + part + "); return _xp_vs; }()";
                                }
                            } else if (kind == "Set") {
                                auto sa = coll_args(vt);
                                if (sa.size() == 1 && is_float_key(sa[0]))
                                    throw std::runtime_error("Set element type '" + sa[0] +
                                        "' is not supported (elements are int-family, bool, char, or str)");
                                // .second — see the XIL backend's
                                // identical comment on Set::add just
                                // below in this file.
                                if (method == "add")    return recv + ".insert(" + cargs.str() + ").second";
                                if (method == "has")    return "(" + recv + ".count(" + cargs.str() + ") > 0)";
                                if (method == "remove") return recv + ".erase(" + cargs.str() + ")";
                                if (method == "len" || method == "size")    return "((long long)" + recv + ".size())";
                                if (method == "clear")    return recv + ".clear()";
                                if (method == "is_empty") return "(" + recv + ".empty())";
                                if (method == "to_vec" && sa.size() == 1)
                                    return "_xp_vec<" + cpp_type(sa[0]) + ">(" +
                                           recv + ".begin(), " + recv + ".end())";
                            }
                            // Unrecognized method name for this kind —
                            // fall through to generic emission below
                            // rather than guessing.
                        }
                    }
                }
                // Call through a closure value (variable, field, Vec
                // element, immediate lambda, returned closure).
                if (!n.children.empty() && n.children[0]) {
                    // A real method wins over a same-named closure field.
                    bool member_has_method = false;
                    if (n.children[0]->kind == NodeKind::MemberExpr &&
                        !n.children[0]->children.empty() && n.children[0]->children[0]) {
                        std::string obj_type = resolve_var_type(*n.children[0]->children[0]);
                        std::string bare = strip_ownership(obj_type);
                        size_t lt = bare.find('<');
                        if (lt != std::string::npos) bare = bare.substr(0, lt);
                        size_t cc = bare.rfind("::");
                        if (cc != std::string::npos) bare = bare.substr(cc + 2);
                        std::string full_recv = strip_ownership(obj_type);
                        { size_t lt2 = full_recv.find('<');
                          if (lt2 != std::string::npos) full_recv = full_recv.substr(0, lt2); }
                        auto mit = impl_methods_.find(full_recv);
                        if (mit == impl_methods_.end()) mit = impl_methods_.find(bare);
                        if (mit != impl_methods_.end())
                            for (auto* m : mit->second)
                                if (m && m->value == n.children[0]->value)
                                    member_has_method = true;
                    }
                    std::string callee_type = member_has_method ? ""
                        : resolve_var_type(*n.children[0]);
                    bool ident_closure = n.children[0]->kind == NodeKind::Identifier &&
                        var_types_.count(n.children[0]->value) &&
                        fntype::is_fn_type(var_types_[n.children[0]->value]);
                    if (ident_closure || fntype::is_fn_type(callee_type)) {
                        // A named pulse callee also resolves to a
                        // function type via pulse_value only when used
                        // as a value; a direct call has no such attr.
                        if (!(n.children[0]->kind == NodeKind::Identifier &&
                              !ident_closure)) {
                            std::vector<std::string> args;
                            for (size_t i = 1; i < n.children.size(); i++)
                                args.push_back(emit_expr(n.children[i]));
                            return emit_closure_call(emit_expr(n.children[0]), args);
                        }
                    }
                }
                std::string callee_name;
                bool callee_is_identifier = n.children.size() > 0 && n.children[0] &&
                                             n.children[0]->kind == NodeKind::Identifier;
                if (callee_is_identifier) callee_name = n.children[0]->value;

                // xp_agg_box/unbox/box_free: compiler intrinsics
                // behind EchoAgg<T> (library/task/task.xh). Their
                // declared bodies panic and are never called; the
                // box is a heap copy named by an int handle, unbox
                // copies out (wait-twice independence), box_free
                // destroys the boxed original. T for unbox is the
                // declared return type; for box_free it is the
                // witness argument's tracked type.
                if (callee_is_identifier && n.children.size() >= 2 &&
                    (callee_name.rfind("xp_agg_box__", 0) == 0 ||
                     callee_name.rfind("xp_agg_unbox__", 0) == 0 ||
                     callee_name.rfind("xp_agg_box_free__", 0) == 0)) {
                    std::string arg0 = emit_expr(n.children[1]);
                    if (callee_name.rfind("xp_agg_box_free__", 0) == 0 &&
                        n.children.size() >= 3) {
                        std::string wt = resolve_var_type(*n.children[2]);
                        return "(delete reinterpret_cast<" + cpp_type(wt) +
                               "*>(" + arg0 + "), 0LL)";
                    }
                    if (callee_name.rfind("xp_agg_unbox__", 0) == 0) {
                        auto rit = fn_ret_xp_.find(callee_name);
                        std::string rt = rit != fn_ret_xp_.end() ? rit->second : "";
                        return "(*reinterpret_cast<" + cpp_type(rt) +
                               "*>(" + arg0 + "))";
                    }
                    return "reinterpret_cast<long long>(new auto(" + arg0 + "))";
                }

                // Calling an extern "C" function whose signature uses
                // `str` (mapped to const char* in the declaration —
                // see emit_extern) needs adaptation at the call site:
                // each str-typed argument gets .c_str() appended, and
                // a str-typed return value gets wrapped back into
                // std::string(...) so the result behaves like any
                // other XPhage string afterward (supports += , .size(),
                // comparison, etc. the same as a value that never
                // crossed an FFI boundary).
                auto extern_params_it = extern_str_params_.find(callee_name);
                bool is_extern_call = callee_is_identifier && extern_params_it != extern_str_params_.end();
                bool wrap_return = is_extern_call && extern_str_return_.count(callee_name) > 0;

                if (n.children.empty()) {
                    std::string call = (is_extern_call
                        ? extern_cpp_name(n.value) : n.value) + "()";
                    return wrap_return ? "std::string(" + call + ")" : call;
                }
                std::ostringstream s;
                if (callee_is_identifier) {
                    // The declaration was emitted through cpp_name
                    // (reserved-word / `abs` renaming), so the call
                    // must be too — this used to emit the raw name,
                    // which for `abs` would have called libc++'s
                    // ::abs instead of the renamed xp_abs pulse.
                    // Extern calls use the `_xp_extern_` alias bound
                    // to the real symbol by asm label (emit_extern).
                    s << (is_extern_call ? extern_cpp_name(callee_name)
                                         : ident_cpp(callee_name));
                } else {
                    s << emit_expr(n.children[0]);
                }
                s << "(";
                for (size_t i = 1; i < n.children.size(); i++) {
                    if (i > 1) s << ", ";
                    std::string arg = emit_expr(n.children[i]);
                    size_t param_idx = i - 1;
                    bool needs_cstr = is_extern_call &&
                        param_idx < extern_params_it->second.size() &&
                        extern_params_it->second[param_idx];
                    auto closure_it = extern_closure_params_.find(callee_name);
                    bool needs_box = is_extern_call &&
                        closure_it != extern_closure_params_.end() &&
                        param_idx < closure_it->second.size() &&
                        closure_it->second[param_idx];
                    if (needs_box) s << "_xp_task_box(" << arg << ")";
                    else s << arg << (needs_cstr ? ".c_str()" : "");
                }
                s << ")";
                return wrap_return ? "std::string(" + s.str() + ")" : s.str();
            }

            case NodeKind::IndexExpr: {
                if (n.children.size() < 2) return "/* bad index */";
                // `v[i]` is exactly `v.get(i)` for a Vec receiver,
                // with the same bounds-checked emission — the raw
                // C++ [] this used to emit was an unchecked read
                // (a negative index read arbitrary memory). A
                // receiver of some other known type is a hard error
                // (sema XP2059 normally catches it first); an
                // unresolvable receiver keeps the legacy emission.
                {
                    std::string rvt = resolve_var_type(*n.children[0]);
                    if (rvt == "_xp_f32x4" || rvt == "_xp_f64x2" ||
                        rvt == "_xp_i32x4" || rvt == "_xp_i64x2")
                        rvt = rvt.substr(4);
                    if (rvt != "f32x4" && rvt != "f64x2" && rvt != "i32x4" && rvt != "i64x2") {
                        auto ait = n.children[0]->attrs.find("ty");
                        if (ait != n.children[0]->attrs.end() &&
                            (ait->second == "f32x4" || ait->second == "f64x2" ||
                             ait->second == "i32x4" || ait->second == "i64x2"))
                            rvt = ait->second;
                    }
                    if (rvt.compare(0, 4, "Vec<") == 0) {
                        std::string recv = recv_expr(*n.children[0]);
                        return "[&]{ auto _xp_i = (long long)(" + emit_expr(n.children[1]) +
                               "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                               " panic(\"Vec.get: index out of range\");" +
                               " return " + recv + "[(size_t)_xp_i]; }()";
                    }
                    if (rvt == "f32x4" || rvt == "f64x2" || rvt == "i32x4" || rvt == "i64x2")
                        return recv_expr(*n.children[0]) + ".lane(" +
                               emit_expr(n.children[1]) + ")";
                    if (!rvt.empty() && rvt != "auto")
                        throw std::runtime_error("[] indexing is only supported on Vec "
                                                 "and SIMD lane vectors (use .get(i) / .lane(i)); "
                                                 "for str use byte_at/char_at/slice — receiver type '" +
                                                 rvt + "'");
                }
                return emit_expr(n.children[0]) + "[(" + emit_expr(n.children[1]) + ")]";
            }

            case NodeKind::MemberExpr: {
                if (n.children.empty()) return "." + cpp_name(n.value);
                // `EnumName.Variant` (no payload, e.g. `Status.Ok`) is
                // enum-variant construction, not member/field access —
                // recognized by checking whether the left side is a
                // bare Identifier matching a name in enum_decls_ (see
                // that member's own comment). Previously this always
                // emitted plain C++ member access (`Status.Ok`, which
                // doesn't compile — Status is a type, not a value with
                // an "Ok" member) since enum support didn't exist on
                // this backend at all.
                if ((n.children[0]->kind == NodeKind::Identifier ||
                     n.children[0]->kind == NodeKind::PathExpr) &&
                    enum_decls_.count(n.children[0]->value)) {
                    return cpp_type(n.children[0]->value) + "::make_" + cpp_name(n.value) + "()";
                }
                // Tuple positional access: point.0, point.1 — n.value
                // is a purely-numeric index (see parse_member's
                // NUMBER_INT handling), which needs std::get<N>(obj)
                // rather than obj.field syntax (a std::tuple<...> has
                // no named members at all).
                bool is_index = !n.value.empty() &&
                    std::all_of(n.value.begin(), n.value.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (is_index) {
                    return "std::get<" + n.value + ">(" + emit_expr(n.children[0]) + ")";
                }
                if (&n == callee_member_)
                    return recv_expr(*n.children[0]) + "." + cpp_name(n.value);   // a method name
                return recv_expr(*n.children[0]) + "." + field_name(n.value);
            }

            case NodeKind::PipelineExpr: {
                // expr |> func  →  func(expr); a closure target goes
                // through the empty-closure guard like any call.
                if (n.children.size() < 2) return "/* bad pipeline */";
                std::string target_type = resolve_var_type(*n.children[1]);
                bool ident_closure = n.children[1]->kind == NodeKind::Identifier &&
                    var_types_.count(n.children[1]->value) &&
                    fntype::is_fn_type(var_types_[n.children[1]->value]);
                if (ident_closure || fntype::is_fn_type(target_type))
                    return emit_closure_call(emit_expr(n.children[1]),
                                             {emit_expr(n.children[0])});
                return "(" + emit_expr(n.children[1]) + ")(" + emit_expr(n.children[0]) + ")";
            }

            case NodeKind::RangeExpr: {
                // Ranges as vectors in expression context
                if (n.children.size() < 2) return "/* bad range */";
                return "[&]{ _xp_vec<long long> _r_; for(long long _i_=" +
                       emit_expr(n.children[0]) + ";_i_<" + emit_expr(n.children[1]) +
                       ";++_i_) _r_.push_back(_i_); return _r_; }()";
            }

            case NodeKind::LambdaExpr: {
                // Closure value: captures snapshot BY VALUE into a
                // heap environment shared by every copy of the
                // std::function (see sema's capture contract).
                //   std::function<Ret(P...)>(
                //     [_xp_env = make_shared<tuple<C...>>(cap...)]
                //     (P... p) -> Ret { body with cap -> get<i>(*_xp_env) })
                auto ft = n.attrs.find("fn_type");
                if (ft == n.attrs.end())
                    throw std::runtime_error(
                        "closure reached the transpiler without a signature "
                        "(semantic analysis should have annotated or rejected it)");
                std::vector<std::string> param_types;
                std::string ret_type;
                fntype::split_fn_type(ft->second, param_types, ret_type);
                auto all_captures = fntype::parse_captures(
                    n.attrs.count("captures") ? n.attrs.at("captures") : "");
                // Module-level globals are live, not captured (see
                // is_live_global): drop them from the env so the
                // body resolves the name to the global itself —
                // with `.value` dereference for flux via
                // recv_expr/is_flux_ref — instead of a snapshot
                // slot. Their types are registered below so method
                // dispatch inside the body still resolves.
                std::vector<std::pair<std::string, std::string>> captures;
                std::vector<std::pair<std::string, std::string>> live_globals;
                for (auto& c : all_captures) {
                    if (is_live_global(c.first)) live_globals.push_back(c);
                    else captures.push_back(c);
                }
                // Capture values are read in the OUTER context, before
                // the inner rename scope exists.
                std::vector<std::string> capture_values;
                for (auto& c : captures) capture_values.push_back(ident_cpp(c.first));

                std::vector<const ASTNode*> params;
                for (size_t i = 0; i + 1 < n.children.size(); i++)
                    if (n.children[i] && n.children[i]->kind == NodeKind::FieldDecl)
                        params.push_back(n.children[i].get());

                auto saved_var_types = var_types_;
                const std::string saved_ret = cur_fn_ret_xp_;
                const bool saved_main = cur_fn_is_main_;
                cur_fn_ret_xp_ = ret_type;
                cur_fn_is_main_ = false;
                rename_scopes_.emplace_back();
                for (size_t i = 0; i < captures.size(); i++) {
                    rename_scopes_.back()[captures[i].first] =
                        "std::get<" + std::to_string(i) + ">(*_xp_env)";
                    var_types_[captures[i].first] = strip_ownership(captures[i].second);
                }
                for (auto& g : live_globals) {
                    bool found = false;
                    std::string gt = global_type_of(g.first, &found);
                    var_types_[g.first] = strip_ownership(
                        found && !gt.empty() ? gt : g.second);
                }
                for (size_t i = 0; i < params.size(); i++) {
                    rename_shadow(params[i]->value);
                    if (i < param_types.size())
                        var_types_[params[i]->value] = strip_ownership(param_types[i]);
                }
                std::string body_text;
                if (!n.children.empty()) {
                    auto& body = n.children.back();
                    if (body->kind == NodeKind::Block) {
                        body_text = emit_block(*body);
                        // Value-returning closure must not fall off
                        // the end (same guard as emit_pulse).
                        if (ret_type != "void" && !body->children.empty() &&
                            body->children.back() &&
                            body->children.back()->kind != NodeKind::ReturnStmt) {
                            size_t close = body_text.rfind('}');
                            if (close != std::string::npos)
                                body_text.insert(close, indent(1) +
                                    "panic(\"reached the end of a closure without "
                                    "returning a value\");\n");
                        }
                    } else if (ret_type == "void") {
                        body_text = "{ " + emit_expr(body) + "; }";
                    } else {
                        body_text = "{ return " + emit_expr(body) + "; }";
                    }
                } else {
                    body_text = "{}";
                }
                rename_scopes_.pop_back();
                cur_fn_ret_xp_ = saved_ret;
                cur_fn_is_main_ = saved_main;
                var_types_ = saved_var_types;

                std::ostringstream out;
                out << cpp_type(ft->second) << "([_xp_env = std::make_shared<std::tuple<";
                for (size_t i = 0; i < captures.size(); i++) {
                    if (i) out << ", ";
                    // Snapshot semantics: the env owns a copy, so a
                    // captured `ref`/`mut_ref`/`own` binding must not
                    // become a C++ reference member aliasing (or
                    // dangling into) the caller's storage.
                    out << cpp_type(strip_ownership(captures[i].second));
                }
                out << ">>(";
                for (size_t i = 0; i < capture_values.size(); i++) {
                    if (i) out << ", ";
                    out << capture_values[i];
                }
                out << ")](";
                for (size_t i = 0; i < params.size(); i++) {
                    if (i) out << ", ";
                    std::string t = i < param_types.size() ? cpp_type(param_types[i]) : "auto";
                    out << t << " " << cpp_name(params[i]->value);
                }
                out << ") -> " << cpp_type(ret_type) << " " << body_text << ")";
                return out.str();
            }

            case NodeKind::ProcExpr: {
                // proc "cmd" → capture output of system command via popen
                std::string cmd = n.children.empty() ? "" : emit_expr(n.children[0]);
                return "[&]{ std::string _out_; char _buf_[256];"
                       " FILE* _fp_ = popen(static_cast<std::string>(" + cmd + ").c_str(), \"r\");"
                       " if(_fp_){ while(fgets(_buf_,sizeof(_buf_),_fp_)) _out_+=_buf_; pclose(_fp_); }"
                       " if(!_out_.empty()&&_out_.back()=='\\n') _out_.pop_back();"
                       " return _out_; }()";
            }

            case NodeKind::EnvExpr: {
                std::string var = n.value;
                return "[&]{ const char* _e_=std::getenv(\"" + escape_str(var) + "\");"
                       " return _e_ ? std::string(_e_) : std::string(\"\"); }()";
            }

            case NodeKind::GlobExpr: {
                std::string pat = n.children.empty() ? "" : emit_expr(n.children[0]);
                return "[&]{ _xp_vec<std::string> _g_;"
                       " for(auto& p: std::filesystem::recursive_directory_iterator(\".\"))"
                       "   _g_.push_back(p.path().string());"
                       " return _g_; }()";
            }

            case NodeKind::SpawnExpr: {
                // spawn TypeName { field: val } — C++17 lambda init
                // (designated initializers are C++20-only)
                std::ostringstream s;
                std::string sname = cpp_type(n.value); // handles Realm::Type per-segment too
                s << (global_scope_ ? "[]{ " : "[&]{ ") << sname << " _xp_s_{}; ";
                for (auto& child : n.children) {
                    if (!child) continue;
                    std::string fname = child->attrs.count("field")
                                        ? field_name(child->attrs.at("field")) : "_f_";
                    s << "_xp_s_." << fname << "=" << emit_expr_node(*child) << "; ";
                }
                s << "return _xp_s_; }()";
                return s.str();
            }

            case NodeKind::TupleExpr: {
                // (e0, e1, ...) — a tuple literal/construction.
                std::ostringstream s;
                s << "std::make_tuple(";
                for (size_t i = 0; i < n.children.size(); i++) {
                    if (i) s << ", ";
                    if (n.children[i]) s << emit_expr_node(*n.children[i]);
                }
                s << ")";
                return s.str();
            }

            case NodeKind::CastExpr: {
                if (n.children.empty()) return "/* cast */";
                {
                    auto from = n.attrs.find("from");
                    const std::string& to = n.extra;
                    // integer -> char: anything that is not a Unicode scalar value is U+FFFD
                    if (to == "char" && (from == n.attrs.end() || from->second != "char"))
                        return "_xp_to_char(static_cast<uint64_t>(" + emit_expr(n.children[0]) + "))";
                    bool to_int = to == "int" || to == "i8" || to == "i16" || to == "i32" || to == "isize" ||
                                  to == "u8" || to == "u16" || to == "u32" || to == "u64" || to == "usize";
                    if (to_int && from != n.attrs.end() && (from->second == "float" || from->second == "f32"))
                        return "_xp_f2i<" + cpp_type(to) + ">(" + emit_expr(n.children[0]) + ")";
                    // Raw-pointer casts: static_cast cannot convert
                    // pointer<->integer or between unrelated pointers.
                    bool to_ptr = !to.empty() && to[0] == '*';
                    bool from_ptr = from != n.attrs.end() && !from->second.empty() && from->second[0] == '*';
                    if (to_ptr || from_ptr)
                        return "reinterpret_cast<" + cpp_type(to) + ">(" + emit_expr(n.children[0]) + ")";
                }
                return "static_cast<" + cpp_type(n.extra) + ">(" + emit_expr(n.children[0]) + ")";
            }

            case NodeKind::TypeofExpr: {
                if (n.children.empty()) return "decltype(void)";
                return "decltype(" + emit_expr(n.children[0]) + ")";
            }

            case NodeKind::SizeofExpr:
                return "sizeof(" + cpp_type(n.extra) + ")";

            case NodeKind::AwaitExpr: {
                if (n.children.empty()) return "/* await */";
                return emit_expr(n.children[0]) + ".get()";
            }

            case NodeKind::PropagateExpr: {
                // `expr?` — unwrap the success value, or RETURN the failure
                // from the enclosing pulse at once (book §5.6).
                //
                // Emitted as a GNU statement-expression `({ ... })` because
                // the early `return` must leave the ENCLOSING function while
                // the whole thing still sits inside an ordinary expression
                // (`atom x = f()? + g()?`, `h(f()?)`, `a && f()?`). Hoisting
                // it into separate statements would evaluate operands
                // unconditionally and break short-circuiting; a lambda would
                // make `return` leave the lambda instead. GCC and Clang (the
                // only compilers this backend targets) both accept it under
                // -std=c++17.
                //
                // The failure is rebuilt in the FUNCTION's return type, so the
                // error payload is carried through unchanged; the
                // static_asserts turn the two ways this can go wrong (operand
                // is not the same kind of enum as the function's return type,
                // or the error types differ) into readable messages instead
                // of a template error. Semantic analysis already rejects the
                // statically-visible cases with proper diagnostics.
                if (n.children.empty()) return "/* ? */";
                std::string operand = emit_expr(n.children[0]);
                auto rit = enum_decls_.find(cur_fn_ret_xp_);
                int kind = rit != enum_decls_.end() ? enum_try_kind(*rit->second) : 0;
                if (kind == 0) {
                    throw std::runtime_error(
                        "`?` used in a pulse whose return type `" + cur_fn_ret_xp_ +
                        "` is not a Result-like or Option-like enum");
                }
                const std::string id  = std::to_string(xq_counter_++);
                const std::string q   = "_xq" + id;
                const std::string T   = "_XQ" + id;
                const std::string RET = cpp_type(cur_fn_ret_xp_);
                std::ostringstream o;
                o << "({ auto " << q << " = " << operand << "; "
                  << "using " << T << " = std::decay_t<decltype(" << q << ")>; "
                  << "static_assert(" << T << "::_xp_kind == " << kind << ", \"`?` needs an operand of the same kind as this pulse's return type ("
                  << (kind == 1 ? "a Result: Ok/Err" : "an Option: Some/None") << ")\"); ";
                if (kind == 1) {
                    o << "static_assert(std::is_same_v<std::variant_alternative_t<" << T << "::idx_Err, " << T << "::payload_t>, "
                      << "std::variant_alternative_t<" << RET << "::idx_Err, " << RET << "::payload_t>>, "
                      << "\"`?` cannot convert the error type: the operand's error type differs from this pulse's\"); "
                      << "if (" << q << ".xp_tag == " << T << "::XpTag::Err) return " << RET
                      << "::make_Err(std::get<" << T << "::idx_Err>(" << q << ".payload)); "
                      << "std::get<" << T << "::idx_Ok>(std::move(" << q << ".payload)); })";
                } else {
                    o << "if (" << q << ".xp_tag == " << T << "::XpTag::None) return " << RET << "::make_None(); "
                      << "std::get<" << T << "::idx_Some>(std::move(" << q << ".payload)); })";
                }
                return o.str();
            }

            case NodeKind::WeaveExpr: {
                // weave() is a modifier chain — in standalone expression context just return string
                return "\"/* weave modifier */\"";
            }

            default:
                return "/* expr kind=" + std::to_string((int)n.kind) + " */";
        }
    }

    std::string ASTTranspiler::sanitize_id(const std::string& s) {
        std::string out;
        for (char c : s) {
            out += (isalnum(c) ? c : '_');
        }
        return out;
    }

} // namespace xphage::codegen_transpiler
