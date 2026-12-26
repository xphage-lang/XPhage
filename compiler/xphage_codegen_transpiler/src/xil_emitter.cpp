// xphage_codegen_transpiler — XIL function emitter (split from transpiler.cpp, structural refactor 2026-12-22)
#include "xil_detail.hpp"
#include "transpiler_detail.hpp"

namespace xphage::codegen_transpiler {
namespace detail {

    XILFunctionEmitter::XILFunctionEmitter(const IRFunction& fn,
                        const StructRegistry& structs,
                        const GlobalRegistry& globals,
                        const FunctionRegistry& funcs,
                        const EnumRegistry& enums)
        : fn_(fn), structs_(structs), globals_(globals), funcs_(funcs), enums_(enums) {}

    std::string XILFunctionEmitter::emit() {
        {
            std::unordered_set<std::string> reserved;
            for (auto& prm : fn_.params) reserved.insert(prm.name);
            for (auto& cap : fntype::parse_captures(fn_.captures))
                reserved.insert(cap.first);
            auto consider = [&](const std::string& nm) {
                bool generated = nm.size() > 1 && nm[0] == 'r' &&
                    std::all_of(nm.begin() + 1, nm.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (nm.compare(0, 3, "_q_") == 0) generated = true;
                if (generated && reserved.count(nm) &&
                    !reg_rename_.count(nm)) {
                    std::string renamed = nm + "_reg";
                    while (reserved.count(renamed)) renamed += "_";
                    reg_rename_[nm] = renamed;
                }
            };
            for (auto& blk : fn_.blocks)
                for (auto& ins : blk.instrs) {
                    if (!ins.dest.empty()) consider(strip_pct(ins.dest));
                    for (auto& op : ins.operands)
                        if (is_percent_ref(op)) consider(strip_pct(op));
                }
        }
        infer_all_register_types();

        std::ostringstream s;
        std::string ret = xil_cpp_type(fn_.ret_type, fn_.ret_type_name);
        if (ret.empty()) ret = "void";
        // C++'s ::main must return int regardless of what XPhage's
        // `main` pulse declares as its return type (XPhage source
        // typically doesn't even declare one, so this fell through to
        // "void" or Auto's empty-string fallback and produced
        // `long long main()`/`void main()` — both illegal for the
        // real entry point). Every other function keeps its inferred
        // return type untouched.
        if (fn_.name == "main") ret = "int";
        s << (fn_.is_async ? "/*async*/ " : "") << ret << " "
          << xil_cpp_name(fn_.name) << "(";
        if (fn_.name == "main") {
            // The entry point receives the process arguments so the
            // prologue below can capture them into the xprt runtime
            // for os_argc/os_arg/os_args. The IR main carries no
            // parameters of its own; these are the C entry-point
            // parameters, not language-level ones, and they carry
            // the reserved _xp_entry_* names so a user global (or
            // top-level variable) named argc/argv is not shadowed
            // by them inside main (xil_cpp_name renames a user
            // identifier spelled _xp_entry_* itself).
            s << "int _xp_entry_argc, char** _xp_entry_argv";
        } else {
            bool first = true;
            for (auto& p : fn_.params) {
                if (!first) s << ", ";
                std::string pt = xil_cpp_type(p.type, p.type_name);
                if (pt.empty()) pt = "auto&&"; // last-resort: forwarding, never freezes to int
                s << pt << " " << xil_cpp_name(p.name);
                first = false;
            }
        }
        s << ") {\n";
        if (fn_.name == "main") {
            // Capture the process arguments before any user code
            // (and before the hoisted register declarations below,
            // which are uninitialised and safe to jump over).
            s << "    xprt_args_init(_xp_entry_argc, _xp_entry_argv);\n";
        }

        // Phase 2a: hoist all register declarations to the top of
        // the function body, in first-seen order, each given its
        // pre-declaration-pass type. A goto (from a lowered
        // if/while/for/probe) can jump over this block freely since
        // nothing here has an initializer yet — only a bare
        // default-constructed declaration.
        //
        // A register whose type inference never resolved anything
        // (still the RegType{} default "auto", unresolved) AND that
        // is never read as an operand anywhere in the function is a
        // pure discard — e.g. the destination of a Call whose result
        // is never used, such as a bare `do_something()` statement or
        // (see ir_lower.cpp's CallExpr "$coll:" lowering) `v.push(x)`/
        // `v.set(i, x)`, both of which allocate a dest register
        // unconditionally per this file's general Call-lowering
        // convention even though nothing downstream ever reads it.
        // `auto x{};` is invalid C++ (direct-list-init of auto needs
        // exactly one element), so — since nothing reads it anyway —
        // skip declaring it at all rather than guessing a type that
        // was never inferable in the first place. A register that IS
        // read somewhere still gets its (possibly-"auto", best-effort)
        // declaration as before; this only prunes genuinely-dead ones.
        std::unordered_set<std::string>& used_as_operand = used_as_operand_;
        for (auto& blk : fn_.blocks) {
            for (auto& ins : blk.instrs) {
                for (auto& op : ins.operands) used_as_operand.insert(strip_pct(op));
            }
        }
        for (auto& reg : declare_order_) {
            // Function parameters already have a declaration (as a
            // parameter); don't shadow them with a second local.
            if (is_param(reg)) continue;
            // A module-level global (flux or otherwise) with this
            // exact name already exists at file scope — declaring a
            // same-named local here would shadow it, silently
            // disconnecting every read/write in this function from
            // the real global (see is_global's comment for the
            // concrete bug this caused with `flux` state inside
            // absorb handlers).
            if (is_global(reg) && !is_capture(reg)) continue;
            if (is_capture(reg)) continue;  // bound to env slot below
            auto& rt = reg_types_[reg];
            if (!rt.resolved && !used_as_operand.count(reg)) continue;
            // A register is value storage: a `ref T` return type
            // must not declare it `const T&` (unassignable, and
            // the binding copies under value semantics anyway).
            std::string storage_type = rt.cpp_type;
            if (is_ref_reg(reg)) {
                // Pointer storage for a ref/mut_ref register
                // (see is_ref_reg): `const T&` -> `const T*`.
                storage_type.pop_back();
                while (!storage_type.empty() && storage_type.back() == ' ')
                    storage_type.pop_back();
                storage_type += "*";
            }
            s << "    " << storage_type << " " << cpp_reg(reg) << "{};\n";
        }
        // Lifted closure body: bind each capture name as a
        // reference to its environment slot, so reads, writes,
        // compound assignment and method calls on a captured value
        // all operate on the shared environment — and a capture
        // shadows a same-named global, as it should. Declared
        // before the first label; no goto targets a point before
        // this, so no jump crosses a reference initialization.
        if (!fn_.captures.empty() && !fn_.params.empty()) {
            auto caps = fntype::parse_captures(fn_.captures);
            for (size_t i = 0; i < caps.size(); i++) {
                s << "    auto& " << xil_cpp_name(caps[i].first)
                  << " = std::get<" << i << ">(*"
                  << xil_cpp_name(fn_.params[0].name) << ");\n";
            }
        }

        // Phase 2b: emit every instruction as a plain statement
        // (assignment instead of declaration for anything with a
        // dest register).
        for (auto& blk : fn_.blocks) {
            s << blk.label << ":;\n"; // ';' — a label can't be the
                                       // last thing before a '}' or
                                       // immediately before a
                                       // declaration in C++.
            for (auto& ins : blk.instrs) {
                emit_instr(ins, s);
            }
        }

        // Same guard as the AST path: a value-returning pulse must not fall
        // off its end (undefined behaviour plus a -Wreturn-type warning in
        // every build). Normally unreachable — every path returns or panics —
        // but the C++ compiler cannot prove that across the goto-style
        // blocks. C++'s own `main` is exempt: falling off its end is
        // defined (it returns 0).
        bool ends_with_ret = false;
        if (!fn_.blocks.empty() && !fn_.blocks.back().instrs.empty())
            ends_with_ret = fn_.blocks.back().instrs.back().op == IROpcode::Ret;
        if (ret != "void" && fn_.name != "main" && !ends_with_ret) {
            s << "    panic(\"reached the end of pulse '" << fn_.name
              << "' without returning a value\");\n";
        }
        s << "}\n\n";
        return s.str();
    }

    std::string XILFunctionEmitter::cpp_reg(const std::string& name) const {
        auto it = reg_rename_.find(name);
        return it != reg_rename_.end() ? it->second : xil_cpp_name(name);
    }

    bool XILFunctionEmitter::is_capture(const std::string& reg) const {
        for (auto& cap : fntype::parse_captures(fn_.captures))
            if (cap.first == reg) return true;
        return false;
    }

    bool XILFunctionEmitter::is_param(const std::string& reg) const {
        for (auto& p : fn_.params) if (p.name == reg) return true;
        return false;
    }

    // A non-parameter register whose inferred type is a reference
    // (`const T&` / `T&` — the result of a ref/mut_ref-returning
    // call, or a binding initialised from one) is stored as a
    // POINTER (`const T*` / `T*`): hoisted declarations cannot
    // initialise a C++ reference, and value storage would copy
    // the referent — returning that copy as a ref dangles, and
    // mutations through a mut_ref binding would be lost. Uses
    // dereference (ref()), assignments take the address.
    bool XILFunctionEmitter::is_ref_reg(const std::string& reg) const {
        if (is_param(reg) || is_capture(reg) || is_global(reg)) return false;
        auto it = reg_types_.find(reg);
        return it != reg_types_.end() && !it->second.cpp_type.empty() &&
               it->second.cpp_type.back() == '&';
    }

    // A register name that collides with a module-level global (most
    // commonly a `flux` variable, since flux globals and ordinary
    // local registers share the same IR-level naming — both are just
    // "%name") must NOT get a local hoisted declaration. Without this
    // check, `absorb "purchase" { event_count = event_count + 1 }`
    // silently declared a brand-new local `long long event_count{}`
    // inside the handler function that shadowed the real
    // `Flux<long long> event_count` global — the handler updated its
    // own throwaway local instead of the real reactive state, and
    // `main()`'s subsequent read of the global saw it unchanged.
    bool XILFunctionEmitter::is_global(const std::string& reg) const {
        return globals_.types.find(reg) != globals_.types.end();
    }

    void XILFunctionEmitter::note_register(const std::string& dest) {
        if (dest.empty()) return;
        std::string name = strip_pct(dest);
        if (reg_types_.find(name) == reg_types_.end()) {
            reg_types_[name] = RegType{};
            declare_order_.push_back(name);
        }
    }

    void XILFunctionEmitter::set_reg_type(const std::string& dest, const std::string& cpp_type,
                       const std::string& struct_name) {
        if (dest.empty()) return;
        std::string name = strip_pct(dest);
        note_register(name);
        // Once resolved to something concrete, don't let a later,
        // weaker guess (e.g. a fallback auto) downgrade it.
        if (!reg_types_[name].resolved && !cpp_type.empty()) {
            reg_types_[name].cpp_type = cpp_type;
            reg_types_[name].resolved = true;
            if (!struct_name.empty()) reg_struct_name_[name] = struct_name;
        }
    }

    // Look up the field registry for a struct type, walking through
    // a value's already-known type when possible.
    const IRParam* XILFunctionEmitter::find_field(const std::string& struct_type, const std::string& field) const {
        auto it = structs_.fields.find(struct_type);
        if (it == structs_.fields.end()) return nullptr;
        auto fit = it->second.find(field);
        if (fit == it->second.end()) return nullptr;
        return &fit->second;
    }

    // Infer the C++ type (and, for structs, the concrete type name)
    // of an arbitrary operand — a register reference, a global
    // reference, or a literal. This is the heart of the type-
    // inference chain from log §22: Alloca -> Store initializer ->
    // Call return type -> GEP field type -> global registry ->
    // literal shape -> fallback auto.
    std::pair<std::string,std::string> XILFunctionEmitter::infer_operand_type(const std::string& v) {
        if (v.empty()) return {"", ""};
        if (is_percent_ref(v)) {
            std::string name = strip_pct(v);
            // Already-resolved local register?
            auto rit = reg_types_.find(name);
            if (rit != reg_types_.end() && rit->second.resolved) {
                std::string sn;
                auto sit = reg_struct_name_.find(name);
                if (sit != reg_struct_name_.end()) sn = sit->second;
                return {rit->second.cpp_type, sn};
            }
            // Global? (globals also use '%' references at use-sites —
            // log §16: a prior version only checked non-'%' operands
            // here and silently mis-typed every global reference.)
            auto git = globals_.types.find(name);
            if (git != globals_.types.end()) {
                std::string ct = xil_cpp_type(git->second.first, git->second.second);
                return {ct.empty() ? "auto" : ct, git->second.second};
            }
            return {"", ""}; // unresolved (e.g. forward reference) — caller falls back
        }
        {
            size_t at = v.find('@');
            if (at != std::string::npos && at > 0) {
                std::string cpp = xil_sized_cpp(v.substr(at + 1));
                if (!cpp.empty()) return {cpp, ""};
            }
        }
        if (looks_like_string_literal(v)) return {"std::string", ""};
        if (looks_like_bool_literal(v))   return {"bool", ""};
        if (looks_like_float_literal(v))  return {"double", ""};
        // Bare numeric literal defaults to integer.
        bool all_digits = !v.empty() &&
            std::all_of(v.begin(), v.end(), [](unsigned char c){
                return std::isdigit(c) || c == '-' || c == '+';
            });
        if (all_digits) return {"long long", ""};
        return {"", ""};
    }

    // Phase 1: walk every instruction once, without emitting
    // anything, to build reg_types_ before any C++ text is written.
    void XILFunctionEmitter::infer_all_register_types() {
        // Seed with parameter types so param references resolve
        // immediately (and so GEP on `self`/params works).
        for (auto& p : fn_.params) {
            reg_types_[p.name] = RegType{ xil_cpp_type(p.type, p.type_name).empty()
                                             ? "auto" : xil_cpp_type(p.type, p.type_name),
                                           true };
            // A pointer-typed param with a concrete receiver type
            // name (the implicit `self` parameter every impl method
            // gets — see ir_lower.cpp's ImplDecl lowering, which
            // gives self IRType::Ptr + type_name = the receiver
            // type) still needs a reg_struct_name_ entry the same way
            // a Struct-typed param does — this is what lets a later
            // `self.field` GEP resolve which field "field" even is
            // (find_field looks up reg_struct_name_, not the param's
            // raw IRType). Previously only IRType::Struct params got
            // this, so any GEP on self inside a method body silently
            // failed to resolve at all — the exact bug that made
            // `self.value` (and therefore every impl method
            // touching self's own fields) never work through XIL.
            if ((p.type == IRType::Struct || p.type == IRType::Ptr ||
                 p.type == IRType::Func) && !p.type_name.empty() &&
                p.type_name.compare(0, 5, "$env:") != 0)
                // `mut_ref Rng` / `ref Rng` / `own Rng`: the qualifier is how the value is
                // passed; field access and method dispatch need the struct itself.
                reg_struct_name_[p.name] = xil_strip_ownership(p.type_name);
        }
        // Lifted closure body: captures are bound to environment
        // slots (references, declared in emit()). Seed their types
        // so field/method/collection dispatch on a captured value
        // resolves exactly as it would on a local.
        for (auto& cap : fntype::parse_captures(fn_.captures)) {
            reg_types_[cap.first] =
                RegType{xil_cpp_type_from_string(cap.second), true};
            reg_struct_name_[cap.first] = cap.second;
        }

        // Multiple passes: a Store can reference a register defined
        // later in program order than where its type first becomes
        // knowable (rare, but cheap to guard against) — and GEP
        // field-type resolution can itself depend on another
        // register's struct type having been resolved first. Fixed-
        // point iterate a small, bounded number of times rather than
        // assuming a single linear pass always converges.
        for (int pass = 0; pass < 3; pass++) {
            for (auto& blk : fn_.blocks) {
                for (auto& ins : blk.instrs) {
                    infer_instr(ins);
                }
            }
        }
    }

    void XILFunctionEmitter::infer_instr(const IRInstr& ins) {
        switch (ins.op) {
            case IROpcode::Alloca: {
                // extra carries either an explicit XPhage type
                // string, "flux:<type>", or "struct:<TypeName>" (from
                // SpawnExpr lowering — see ir_lower.cpp).
                note_register(ins.dest);
                std::string extra = ins.extra;
                std::string flux_prefix = "flux:";
                std::string struct_prefix = "struct:";
                if (extra.compare(0, struct_prefix.size(), struct_prefix) == 0) {
                    std::string sname = extra.substr(struct_prefix.size());
                    // sname may be realm-qualified (e.g.
                    // "Geometry::Vector2") — must be mangled through
                    // xil_cpp_name the same way the struct's own
                    // declaration is, or the hoisted local declaration
                    // ends up using literal "::" in a fresh type name
                    // ("Geometry::Vector2 v{};"), which is not valid
                    // C++ syntax (only legal for referring to an
                    // *already*-declared nested member, and even then
                    // not for a variable declaration's type).
                    //
                    // sname may ALSO be a builtin-collection instance
                    // ("Vec<int>", "Map<int, str>", ...) — monomorphize.cpp
                    // deliberately leaves these bracket-structured rather
                    // than flat-mangled (see its own comment on why), so
                    // xil_cpp_type's IRType::Struct case is what actually
                    // recognizes and maps them to std::vector<...>/
                    // std::map<...>/std::set<...>; xil_cpp_name alone would
                    // just pass "Vec<int>" through as a literal (invalid)
                    // C++ type name, exactly like it does for an ordinary
                    // struct name. Route through xil_cpp_type so both
                    // shapes are handled correctly from this one call site.
                    set_reg_type(ins.dest, sname.empty() ? "auto" : xil_cpp_type(IRType::Struct, sname), sname);
                    return;
                }
                if (extra.compare(0, flux_prefix.size(), flux_prefix) == 0) {
                    extra = extra.substr(flux_prefix.size());
                }
                if (fntype::is_fn_type(extra)) {
                    set_reg_type(ins.dest, xil_fn_cpp_type(extra),
                                 fntype::canonical(extra));
                    return;
                }
                if (!extra.empty() && extra != "auto") {
                    IRType t = extra == "int" || extra == "long long" ? IRType::I64
                             : extra == "float" || extra == "double"  ? IRType::F64
                             : extra == "bool"                        ? IRType::Bool
                             : extra == "str" || extra == "string"    ? IRType::String
                             : IRType::Struct;
                    std::string ct = xil_cpp_type(t, t == IRType::Struct ? extra : "");
                    set_reg_type(ins.dest, ct, t == IRType::Struct ? extra : "");
                }
                // Untyped Alloca (bare `atom name = ...`, no explicit
                // type): defer to whatever its initializing Store
                // teaches us (handled in the Store case below via a
                // second/third pass) rather than defaulting to int —
                // this was log §6's exact bug.
                return;
            }
            case IROpcode::Store: {
                // operands: {value, destination}; extra: context tag
                if (ins.operands.size() < 2) return;
                const std::string& val = ins.operands[0];
                const std::string& dst = ins.operands[1];
                if (!is_percent_ref(dst)) return;
                std::string dname = strip_pct(dst);
                // Only teach an *untyped* destination from its
                // initializer — an explicitly-typed Alloca (int, str,
                // etc.) must not be overridden by e.g. a later
                // reassignment of a different shape.
                auto it = reg_types_.find(dname);
                bool already_resolved = (it != reg_types_.end() && it->second.resolved);
                if (already_resolved) return;
                auto [ct, sn] = infer_operand_type(val);
                if (!ct.empty()) set_reg_type(dst, ct, sn);
                return;
            }
            case IROpcode::Call: {
                note_register(ins.dest);
                std::string callee = strip_pct(ins.extra);
                {
                    static const std::unordered_map<std::string, std::string> kStrIntrinsics = {
                        {"xp_str_len", "long long"}, {"xp_str_byte_at", "uint8_t"},
                        {"xp_str_char_at", "char32_t"}, {"xp_str_char_len_at", "long long"},
                        {"xp_str_slice", "std::string"}};
                    auto ki = kStrIntrinsics.find(callee);
                    if (ki != kStrIntrinsics.end()) { set_reg_type(ins.dest, ki->second); return; }
                }
                if (callee == "$str_append_at" ||
                    callee == "$str_append_at_ptr") {
                    set_reg_type(ins.dest, "std::string", "str");
                    return;
                }
                if (callee == "$cast") {
                    std::string t = xil_sized_cpp(ins.ty);
                    if (t.empty()) t = ins.ty == "int" ? "long long" : ins.ty == "float" ? "double"
                                      : ins.ty == "bool" ? "bool" : xil_cpp_type_from_string(ins.ty);
                    set_reg_type(ins.dest, t);
                    return;
                }
                bool is_coll_ptr = callee.compare(0, 9, "$collptr:") == 0;
                if (callee.compare(0, 6, "$coll:") == 0 || is_coll_ptr) {
                    // Type of a Vec/Map/Set method call's result —
                    // needed so a chained use (e.g. `v.get(i)` passed
                    // straight into another call) has a known C++ type
                    // to work with. Mirrors the method-to-STL-op
                    // mapping in the emission-pass Call case below;
                    // kept independent (rather than factored into one
                    // shared table) since inference only needs the
                    // *type* of each op's result, not its C++ spelling.
                    // "$collptr:" (receiver is a GEPAddr pointer, see
                    // ir_lower.cpp) behaves identically here to
                    // "$coll:" — infer_operand_type's struct-name
                    // result already reflects the pointee's type
                    // (GEPAddr's own inference case sets it that way),
                    // regardless of the pointer's own "T*" cpp_type —
                    // only the emission side needs to know about the
                    // pointer, to dereference it.
                    std::string method = callee.substr(is_coll_ptr ? 9 : 6);
                    if (ins.operands.empty()) return;
                    auto [recv_ct, recv_struct_raw] = infer_operand_type(ins.operands[0]);
                    const std::string recv_struct = xil_strip_ownership(recv_struct_raw);
                    if (recv_struct.compare(0, 4, "Vec<") == 0) {
                        std::string elem = recv_struct.substr(4, recv_struct.size() - 5);
                        if (method == "get" || method == "at" || method == "get_unchecked" || method == "at_unchecked" || method == "pop" || method == "remove_at" || method == "first" || method == "last") {
                            set_reg_type(ins.dest, xil_cpp_type_from_string(elem), elem);
                        } else if ((method == "len" || method == "size")) {
                            set_reg_type(ins.dest, "long long");
                        } else if (method == "is_empty") {
                            set_reg_type(ins.dest, "bool");
                        } else if (method == "set") {
                            // set returns the stored value (an
                            // assignment expression in emission), so a
                            // bound result needs the element type.
                            set_reg_type(ins.dest, xil_cpp_type_from_string(elem), elem);
                        }
                    } else if (recv_struct.compare(0, 4, "Map<") == 0) {
                        std::string inner = recv_struct.substr(4, recv_struct.size() - 5);
                        std::vector<std::string> kv =
                            fntype::split_top_level(inner);
                        if ((method == "get" || method == "get_or" || method == "set") && kv.size() == 2) {
                            set_reg_type(ins.dest, xil_cpp_type_from_string(kv[1]), kv[1]);
                        } else if (method == "has" || method == "is_empty") {
                            set_reg_type(ins.dest, "bool");
                        } else if ((method == "len" || method == "size" || method == "remove")) {
                            // remove MUST be typed: without a case here
                            // its dest register was declared `auto r{};`
                            // and every program beaming a Map/Set
                            // remove() result failed to compile.
                            set_reg_type(ins.dest, "long long");
                        } else if (method == "keys" && kv.size() == 2) {
                            set_reg_type(ins.dest, "_xp_vec<" + xil_cpp_type_from_string(kv[0]) + ">",
                                         "Vec<" + kv[0] + ">");
                        } else if (method == "values" && kv.size() == 2) {
                            set_reg_type(ins.dest, "_xp_vec<" + xil_cpp_type_from_string(kv[1]) + ">",
                                         "Vec<" + kv[1] + ">");
                        }
                    } else if (recv_struct.compare(0, 4, "Set<") == 0) {
                        std::string elem = recv_struct.substr(4, recv_struct.size() - 5);
                        if (method == "has" || method == "is_empty") set_reg_type(ins.dest, "bool");
                        else if ((method == "len" || method == "size" || method == "remove"))
                            set_reg_type(ins.dest, "long long");
                        else if (method == "add") set_reg_type(ins.dest, "bool");
                        else if (method == "to_vec")
                            set_reg_type(ins.dest, "_xp_vec<" + xil_cpp_type_from_string(elem) + ">",
                                         "Vec<" + elem + ">");
                    }
                    return;
                }
                auto fit = funcs_.rets.find(callee);
                if (fit != funcs_.rets.end()) {
                    std::string ct = xil_cpp_type(fit->second.first, fit->second.second);
                    if (!ct.empty() && ct != "void")
                        set_reg_type(ins.dest, ct, fit->second.second);
                } else if (callee == "fstring_format") {
                    set_reg_type(ins.dest, "std::string");
                } else if (callee == "iter_has_next") {
                    set_reg_type(ins.dest, "bool");
                } else if (callee == "xp_to_string") {
                    set_reg_type(ins.dest, "std::string");
                }
                return;
            }
            case IROpcode::GEP: {
                // operands: {object}; extra: field name, OR a
                // purely-numeric tuple positional index ("0", "1")
                note_register(ins.dest);
                if (ins.operands.empty()) return;
                std::string obj = ins.operands[0];
                // Record the lvalue mapping unconditionally (even
                // before the object's struct type is resolvable) so a
                // Store that targets this register can always find
                // its way back to `obj.field`, regardless of which
                // inference pass first resolves the type.
                if (!ins.dest.empty())
                    gep_lvalue_[strip_pct(ins.dest)] = {obj, ins.extra};
                auto [obj_ct, obj_struct] = infer_operand_type(obj);
                bool is_index = !ins.extra.empty() &&
                    std::all_of(ins.extra.begin(), ins.extra.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (is_index) {
                    // Tuple positional access — obj_struct carries the
                    // raw "(T, U, ...)" type string for a
                    // tuple-typed value (map_type classifies a tuple
                    // as IRType::Struct with this string preserved
                    // verbatim as type_name, same as everywhere else
                    // a composite type is threaded through this
                    // file). Parse out the Nth element's type
                    // directly, the same bracket-depth-aware split
                    // xil_cpp_type's own tuple handling uses.
                    if (obj_struct.size() >= 2 && obj_struct.front() == '(' && obj_struct.back() == ')') {
                        std::string inner = obj_struct.substr(1, obj_struct.size() - 2);
                        std::vector<std::string> elems =
                            fntype::split_top_level(inner);
                        size_t idx = static_cast<size_t>(std::stoul(ins.extra));
                        if (idx < elems.size()) {
                            std::string e = elems[idx];
                            while (!e.empty() && e.front() == ' ') e.erase(0, 1);
                            IRType et = e == "int" ? IRType::I64 : e == "float" ? IRType::F64
                                      : e == "bool" ? IRType::Bool : e == "str" ? IRType::String
                                      : IRType::Struct;
                            std::string ct = xil_cpp_type(et, et == IRType::Struct ? e : "");
                            if (!ct.empty()) set_reg_type(ins.dest, ct, et == IRType::Struct ? e : "");
                        }
                    }
                    return;
                }
                (void)obj_ct;
                if (obj_struct.empty()) return; // object's struct type not known yet
                const IRParam* field = find_field(obj_struct, ins.extra);
                if (!field) return;
                std::string ct = xil_cpp_type(field->type, field->type_name);
                if (!ct.empty()) set_reg_type(ins.dest, ct, field->type_name);
                return;
            }
            case IROpcode::GEPAddr: {
                // Pointer-to-field-type, without ever materializing
                // the field's own value into a separate register —
                // see GEPAddr's own comment in ir.hpp. Field-type
                // resolution mirrors GEP's own case just above;
                // wrapping the result type in "*" mirrors AddrOf's own
                // case just below.
                note_register(ins.dest);
                if (ins.operands.empty()) return;
                auto [obj_ct2, obj_struct2] = infer_operand_type(ins.operands[0]);
                (void)obj_ct2;
                if (obj_struct2.empty()) return;
                // Tuple positional index (`pair.0.len()`,
                // `pair.0[0]`): pointer to the Nth element type,
                // mirroring GEP's is_index case above. Without it
                // the register stayed untyped (`auto r{};`) and the
                // collection call on it was emitted raw.
                bool is_index2 = !ins.extra.empty() &&
                    std::all_of(ins.extra.begin(), ins.extra.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (is_index2) {
                    if (obj_struct2.size() >= 2 && obj_struct2.front() == '(' &&
                        obj_struct2.back() == ')') {
                        auto elems = fntype::split_top_level(
                            obj_struct2.substr(1, obj_struct2.size() - 2));
                        size_t idx = static_cast<size_t>(std::stoul(ins.extra));
                        if (idx < elems.size()) {
                            std::string e = elems[idx];
                            while (!e.empty() && e.front() == ' ') e.erase(0, 1);
                            IRType et = e == "int" ? IRType::I64 : e == "float" ? IRType::F64
                                      : e == "bool" ? IRType::Bool : e == "str" ? IRType::String
                                      : IRType::Struct;
                            std::string ct = xil_cpp_type(et, et == IRType::Struct ? e : "");
                            if (!ct.empty())
                                set_reg_type(ins.dest, ct + "*",
                                             et == IRType::Struct ? e : "");
                        }
                    }
                    return;
                }
                const IRParam* field2 = find_field(obj_struct2, ins.extra);
                if (!field2) return;
                std::string ct2 = xil_cpp_type(field2->type, field2->type_name);
                // A field of a `ref` parameter is const in C++:
                // &p.field has type const Field*. Declaring the
                // register Field* made every read-only collection
                // method through a ref forge field (p.v.get(i))
                // fail C++ compilation. Mutating methods there are
                // XP3003 in sema, so the const pointer is only ever
                // read through.
                std::string base_name = strip_pct(ins.operands[0]);
                for (auto& prm : fn_.params) {
                    if (prm.name == base_name &&
                        prm.type_name.compare(0, 4, "ref ") == 0) {
                        ct2 = "const " + ct2;
                        break;
                    }
                }
                if (!ct2.empty()) set_reg_type(ins.dest, ct2 + "*", field2->type_name);
                return;
            }
            case IROpcode::AddrOf: {
                // Pointer-to-T from a T-typed value register — used
                // by method-call lowering to build the implicit self
                // argument. The struct name (3rd set_reg_type arg)
                // matters here too: a later self->field access inside
                // the callee (via GEP, once resolved as Ptr-typed)
                // needs it, the same as any other struct-typed
                // register.
                note_register(ins.dest);
                if (ins.operands.empty()) return;
                auto [ct, sn] = infer_operand_type(ins.operands[0]);
                if (!ct.empty()) {
                    // A `ref T` / `mut_ref T` operand's C++ type is a
                    // reference (`const T&` / `T&`), so its address is
                    // `const T*` / `T*` — appending "*" to the
                    // reference spelling declared the invalid
                    // `const T&*` (non-mutating method on a `ref`
                    // receiver). Convert the reference to a pointer
                    // instead, keeping the const a `ref` carries.
                    std::string pt = ct;
                    if (pt.back() == '&') {
                        pt.pop_back();
                        while (!pt.empty() && pt.back() == ' ')
                            pt.pop_back();
                    }
                    set_reg_type(ins.dest, pt + "*", sn);
                }
                return;
            }
            case IROpcode::Spawn: {
                // extra distinguishes what kind of construction this
                // is: "tuple" (a TupleExpr — element types inferred
                // from each operand), or "EnumName::VariantName" (see
                // ir_lower.cpp's CallExpr/MemberExpr enum-construction
                // lowering) — the register's real C++ type is the
                // *enum* (Status), not the qualified variant path
                // itself.
                note_register(ins.dest);
                if (ins.extra == "tuple") {
                    std::string tup = "std::tuple<";
                    // The XPhage tuple type string "(T, U, ...)"
                    // must ride along as the register's struct
                    // name: a later positional GEP (`(h, 7).0`)
                    // reads the element type out of it (see the
                    // GEP index case).  Without it the element
                    // register never resolved and was declared
                    // `auto rN{};` — invalid C++ that only the
                    // XIL leg of CI caught (tuple-literal
                    // element access, region_closure_tuple_elem).
                    std::string xp_tup = "(";
                    bool all_known = true;
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) { tup += ", "; xp_tup += ", "; }
                        auto [ct, sn] = infer_operand_type(ins.operands[i]);
                        if (ct.empty()) { all_known = false; break; }
                        tup += ct;
                        // Element XPhage type: the struct/type
                        // name when known, else the scalar
                        // spelling the GEP index case maps back.
                        xp_tup += !sn.empty() ? sn
                            : ct == "long long"   ? "int"
                            : ct == "double"      ? "float"
                            : ct == "bool"        ? "bool"
                            : ct == "std::string" ? "str"
                            : ct;
                    }
                    tup += ">";
                    xp_tup += ")";
                    if (all_known) set_reg_type(ins.dest, tup, xp_tup);
                    return;
                }
                // Realm-qualified enum extra is
                // "Geometry::Shape::Square": enum name is all
                // but the last segment.
                size_t sep = ins.extra.rfind("::");
                std::string enum_name = (sep == std::string::npos) ? ins.extra
                                                                     : ins.extra.substr(0, sep);
                if (enums_.decls.count(enum_name)) {
                    set_reg_type(ins.dest, xil_cpp_name(enum_name), enum_name);
                }
                return;
            }
            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod: {
                note_register(ins.dest);
                if (ins.operands.size() < 2) return;
                if (!ins.ty.empty() && !xil_sized_cpp(ins.ty).empty()) {
                    set_reg_type(ins.dest, xil_sized_cpp(ins.ty));
                    return;
                }
                auto [lt, ls] = infer_operand_type(ins.operands[0]);
                auto [rt, rs] = infer_operand_type(ins.operands[1]);
                (void)ls; (void)rs;
                // Arithmetic on any float operand promotes to double;
                // otherwise integer; string '+' (concatenation) stays
                // std::string.
                if (lt == "std::string" || rt == "std::string") set_reg_type(ins.dest, "std::string");
                else if (lt == "double" || rt == "double")      set_reg_type(ins.dest, "double");
                else if (!lt.empty() || !rt.empty())            set_reg_type(ins.dest, "long long");
                return;
            }
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
            case IROpcode::And: case IROpcode::Or:
                note_register(ins.dest);
                set_reg_type(ins.dest, "bool");
                return;
            case IROpcode::Not: {
                // Logical "!x" is always bool; bitwise "~x" (tagged
                // via extra=="bitwise" — see ir_lower.cpp's UnaryOp
                // case) preserves its operand's numeric type instead
                // — ~5 on an int should stay an int, not collapse to
                // bool the way a bare "not" case would have. This
                // split only matters once ~ is distinguishable from !
                // at all, which it wasn't before the UnaryOp fix.
                note_register(ins.dest);
                if (!ins.ty.empty() && !xil_sized_cpp(ins.ty).empty()) {
                    set_reg_type(ins.dest, xil_sized_cpp(ins.ty));
                    return;
                }
                if (ins.extra == "bitwise" && !ins.operands.empty()) {
                    auto [ct, sn] = infer_operand_type(ins.operands[0]);
                    if (!ct.empty()) { set_reg_type(ins.dest, ct, sn); return; }
                }
                set_reg_type(ins.dest, "bool");
                return;
            }
            case IROpcode::Await:
                note_register(ins.dest);
                return; // resolved opportunistically like any other register; no
                        // special-case type available without future<T> tracking
            case IROpcode::Absorb:
                // EventBus::on() returns void (see the inline
                // EventBus class in the prelude) — Absorb's dest
                // register is never actually a meaningful value, it
                // exists only because every IR instruction with a
                // side effect happens to be modeled with a dest slot
                // in this IR. Emission (below) does not assign
                // through it; the type only needs to be something
                // legal to default-construct so the hoisted
                // declaration compiles, even though it's unused.
                note_register(ins.dest);
                set_reg_type(ins.dest, "bool");
                return;
            case IROpcode::EnumMatch: {
                // Tag-comparison result, always bool.
                note_register(ins.dest);
                set_reg_type(ins.dest, "bool");
                // If this pattern binds a payload value (e.g. `msg` in
                // `diverge Status.Error(msg) -> ...`), the binding
                // needs its own hoisted declaration — like every other
                // local — because a goto from an *earlier* arm's "no
                // match, skip to end" branch can jump past this arm
                // entirely, and C++ forbids a goto crossing a
                // variable's initialization. Declaring the binding
                // inline at the point of use (the first version of
                // this code) compiled fine for a single-arm probe but
                // broke the moment a second, later arm's fallthrough
                // goto needed to jump over it. Registering it here so
                // it's hoisted uninitialized (like every other
                // register) fixes this the same way it's already
                // fixed for everything else.
                if (ins.operands.size() > 1 && !ins.operands[1].empty()) {
                    size_t sep = ins.extra.find('.');
                    std::string enum_name = (sep == std::string::npos) ? "" : ins.extra.substr(0, sep);
                    std::string variant_name = (sep == std::string::npos) ? ins.extra : ins.extra.substr(sep + 1);
                    auto vit = enums_.variant_index.find(enum_name + "::" + variant_name);
                    auto eit = enums_.decls.find(enum_name);
                    if (vit != enums_.variant_index.end() && eit != enums_.decls.end()) {
                        auto& variant = eit->second.variants[vit->second];
                        // Which payload field this binding takes: the
                        // optional third operand ir_lower's ProbeStmt
                        // lowering emits (absent — field 0 — for the
                        // single-binding EnumMatch `?` emits).
                        size_t field_idx = 0;
                        if (ins.operands.size() > 2 && !ins.operands[2].empty() &&
                            std::isdigit((unsigned char)ins.operands[2][0]))
                            field_idx = (size_t)std::stoul(ins.operands[2]);
                        if (field_idx < variant.payload.size()) {
                            std::string ct = xil_cpp_type(variant.payload[field_idx].type, variant.payload[field_idx].type_name);
                            // Must also pass type_name (the third
                            // arg) when the payload is itself a
                            // struct — e.g. Option<User>.Some's
                            // payload is a real `User` value, and a
                            // later `user.name` field access (GEP)
                            // needs reg_struct_name_["user"] = "User"
                            // to resolve which field "name" even is.
                            // Omitting this (the original version of
                            // this line) left the binding with a
                            // correct *type* (User) but no struct
                            // registry entry, so the GEP on it later
                            // silently fell back to unresolved auto —
                            // this didn't surface with Status's str/
                            // int payloads earlier since neither of
                            // those is IRType::Struct, only Option<T>
                            // instantiated with a struct type argument
                            // (User) exercised this path at all.
                            set_reg_type(ins.operands[1], ct.empty() ? "auto" : ct,
                                         variant.payload[field_idx].type_name);
                        }
                    }
                }
                return;
            }
            case IROpcode::MakeClosure: {
                // extra = "<lifted fn>\n<fn type>\n<captures>"
                note_register(ins.dest);
                size_t nl1 = ins.extra.find('\n');
                size_t nl2 = nl1 == std::string::npos
                                 ? std::string::npos
                                 : ins.extra.find('\n', nl1 + 1);
                if (nl1 != std::string::npos) {
                    std::string fn_type = ins.extra.substr(
                        nl1 + 1, nl2 == std::string::npos
                                     ? std::string::npos
                                     : nl2 - nl1 - 1);
                    set_reg_type(ins.dest, xil_fn_cpp_type(fn_type),
                                 fntype::canonical(fn_type));
                }
                return;
            }
            case IROpcode::CallClosure: {
                // extra = the closure's function type
                note_register(ins.dest);
                std::vector<std::string> ps;
                std::string r;
                if (fntype::split_fn_type(ins.extra, ps, r) && r != "void")
                    set_reg_type(ins.dest, xil_cpp_type_from_string(r),
                                 fntype::strip_qualifiers(r));
                return;
            }
            case IROpcode::Load: {
                // *ptr — capturing `self` snapshots the receiver.
                // A raw-pointer operand (*mut int) loads its pointee
                // type instead of the pointer type itself.
                note_register(ins.dest);
                if (!ins.dest.empty() && !ins.operands.empty())
                    deref_lvalue_[strip_pct(ins.dest)] = ins.operands[0];
                if (!ins.operands.empty()) {
                    auto [ct, sn] = infer_operand_type(ins.operands[0]);
                    (void)ct;
                    std::string pointee = sn;
                    if (sn.compare(0, 5, "*mut ") == 0) pointee = sn.substr(5);
                    else if (sn.compare(0, 7, "*const ") == 0) pointee = sn.substr(7);
                    if (!pointee.empty())
                        set_reg_type(ins.dest,
                                     xil_cpp_type_from_string(pointee), pointee);
                }
                return;
            }
            default:
                note_register(ins.dest);
                return;
        }
    }

    // ── Phase 2: instruction -> C++ statement ──────────────────
    std::string XILFunctionEmitter::ref(const std::string& v, bool flux_value) {
        // Render an operand for use inside an expression: strip the
        // '%' SSA marker for registers/globals, pass literals through
        // unchanged. A flux global's value lives in `.value` (its
        // storage is Flux<T>); reading/mutating through the Flux
        // wrapper itself has no push/field/index members. The one
        // exception is a plain whole assignment, which writes the
        // Flux so observers are notified (flux_value=false there).
        if (is_percent_ref(v)) {
            std::string name = strip_pct(v);
            if (is_ref_reg(name)) return "(*" + cpp_reg(name) + ")";
            if (flux_value && globals_.flux.count(name) &&
                !is_param(name) && !is_capture(name))
                return cpp_reg(name) + ".value";
            return cpp_reg(name);
        }
        std::string typed;
        if (xil_typed_literal(v, typed)) return typed;
        // A bare integer literal needs a suffix, mirroring the AST
        // emitter's IntLit rule: without one, a value past i64's max
        // (e.g. the 9223372036854775808 in `0 - 9223372036854775808`,
        // the lowered form of the minimum int) is an unsigned constant
        // in C++ and g++ WARNS about it -- and the warning text lands
        // in the program's output, since the driver merges the C++
        // compiler's stderr into it.
        if (!v.empty()) {
            size_t i = (v[0] == '-' || v[0] == '+') ? 1 : 0;
            bool digits = i < v.size();
            for (size_t k = i; k < v.size() && digits; k++)
                digits = std::isdigit((unsigned char)v[k]) != 0;
            if (digits) {
                unsigned long long uv = std::strtoull(v.c_str() + i, nullptr, 10);
                return v + (uv > 9223372036854775807ULL ? "ULL" : "LL");
            }
        }
        return v;
    }

    // The real lvalue expression for an operand produced by GEP
    // (a field access), recursing through nested field accesses:
    // a.b.v, not the scratch register that read a copy of it.
    // Returns "" when the operand is not a field access.
    std::string XILFunctionEmitter::lvalue_expr(const std::string& v, int depth) {
        if (depth > 32 || !is_percent_ref(v)) return "";
        auto dit = deref_lvalue_.find(strip_pct(v));
        if (dit != deref_lvalue_.end()) {
            std::string inner = lvalue_expr(dit->second, depth + 1);
            if (inner.empty()) inner = ref(dit->second);
            return "*" + inner;
        }
        auto it = gep_lvalue_.find(strip_pct(v));
        if (it == gep_lvalue_.end()) return "";
        std::string obj = it->second.first;
        std::string field = it->second.second;
        std::string obj_expr = lvalue_expr(obj, depth + 1);
        bool obj_is_ptr = false;
        if (obj_expr.empty()) {
            obj_expr = ref(obj);
            std::string obj_name = strip_pct(obj);
            auto rit = reg_types_.find(obj_name);
            if (rit != reg_types_.end() && !rit->second.cpp_type.empty() &&
                rit->second.cpp_type.back() == '*')
                obj_is_ptr = true;
            else if (is_param(obj_name)) {
                for (auto& prm : fn_.params)
                    if (prm.name == obj_name && prm.type == IRType::Ptr)
                        obj_is_ptr = true;
            }
        }
        bool numeric = !field.empty() &&
            std::all_of(field.begin(), field.end(),
                        [](unsigned char c){ return std::isdigit(c); });
        if (numeric) return "std::get<" + field + ">(" + obj_expr + ")";
        return obj_expr + (obj_is_ptr ? "->" : ".") + xil_cpp_name(field);
    }

    // Argument rendering for a ref/mut_ref parameter: bind to the
    // real field when the argument is a field access.
    std::string XILFunctionEmitter::ref_arg(const std::string& v, bool borrowed) {
        if (borrowed) {
            std::string lv = lvalue_expr(v);
            if (!lv.empty()) return lv;
        }
        return ref(v);
    }

    void XILFunctionEmitter::emit_instr(const IRInstr& ins, std::ostringstream& s) {
        auto d = [&]() -> std::string { return cpp_reg(strip_pct(ins.dest)); };
        // True if ins.dest actually got a hoisted declaration in
        // emit()'s forward-declare pass — i.e. it's resolved to a
        // real type, or (unresolved) still read as an operand
        // somewhere. False means the register was pruned as a pure
        // discard (see emit()'s comment) and assigning to d() would
        // be a use of an undeclared identifier.
        auto dest_declared = [&]() -> bool {
            if (ins.dest.empty()) return false;
            std::string name = strip_pct(ins.dest);
            auto it = reg_types_.find(name);
            if (it == reg_types_.end()) return false;
            return it->second.resolved || used_as_operand_.count(name) > 0;
        };
        switch (ins.op) {
            case IROpcode::Alloca:
                // Declaration already hoisted in phase 2a; nothing to
                // emit here unless there's no initializing Store at
                // all, which is fine — it's already default-{}-init'd.
                return;

            case IROpcode::Store: {
                if (ins.operands.size() < 2) return;
                // `x op= v`: ir_lower records the operator in `extra`; the emitter used
                // to ignore it, so `x += 5` stored 5 (a silent wrong answer). A typed
                // shift goes through the masking helper; every other compound operator
                // is the C++ one (which also narrows to a sized left-hand side).
                static const std::unordered_set<std::string> kCompound = {
                    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="};
                auto assign_text = [&](const std::string& lhs, const std::string& rhs) -> std::string {
                    // String append fast path (ir_lower): in-place
                    // += on the std::string, amortized growth.
                    if (ins.extra == "str_append") return lhs + " += " + rhs;
                    if (!kCompound.count(ins.extra)) return lhs + " = " + rhs;
                    std::string sized = xil_sized_cpp(ins.ty);
                    if (!sized.empty() && (ins.extra == "<<=" || ins.extra == ">>="))
                        return lhs + " = _xp_" + (ins.extra == "<<=" ? "shl" : "shr") + "<" + sized + ">(" + lhs + ", " + rhs + ")";
                    return lhs + " " + ins.extra + " " + rhs;
                };
                std::string dst = ins.operands[1];
                // If the Store's destination is actually a
                // GEP-produced field reference (see gep_lvalue_
                // above), write through to the real struct member
                // (`obj.field = val`) instead of assigning to the
                // scratch register the GEP's read happened to use —
                // that scratch register is not the struct at all.
                std::string dst_name = is_percent_ref(dst) ? strip_pct(dst) : dst;
                // `self = value` lowers the destination to the
                // %self pointer place, and `*p = value` to the
                // Load register naming *p: both write through the
                // pointer, never into a snapshot register.
                {
                    std::string through;
                    auto dit = deref_lvalue_.find(dst_name);
                    if (dit != deref_lvalue_.end())
                        through = "*" + ref(dit->second);
                    else if (dst_name == "self" && is_param(dst_name)) {
                        for (auto& prm : fn_.params)
                            if (prm.name == dst_name && prm.type == IRType::Ptr)
                                through = "*self";
                    }
                    if (!through.empty()) {
                        s << "    " << assign_text(through,
                                                   ref(ins.operands[0])) << ";\n";
                        return;
                    }
                }
                auto git = gep_lvalue_.find(dst_name);
                if (git != gep_lvalue_.end()) {
                    // lvalue_expr recurses through nested field
                    // accesses (w.inner.n, self.inner.items): the
                    // one-level spelling wrote into the scratch
                    // copy the inner GEP read, silently losing
                    // every nested field store on this backend.
                    std::string lhs_text = lvalue_expr(dst);
                    s << "    " << assign_text(lhs_text,
                                         ref(ins.operands[0])) << ";\n";
                    return;
                }
                if (is_ref_reg(dst_name)) {
                    // Ref/mut_ref binding: a ref-typed source
                    // rebinds the pointer; a value source assigns
                    // through it (compound always through).
                    std::string src_name = is_percent_ref(ins.operands[0])
                        ? strip_pct(ins.operands[0]) : "";
                    bool src_is_ref = is_ref_reg(src_name) ||
                        (is_param(src_name) && [&] {
                            for (auto& prm : fn_.params)
                                if (prm.name == src_name)
                                    return prm.type_name.compare(0, 4, "ref ") == 0 ||
                                           prm.type_name.compare(0, 8, "mut_ref ") == 0;
                            return false;
                        }());
                    if (src_is_ref && !kCompound.count(ins.extra) &&
                        ins.extra != "str_append")
                        s << "    " << cpp_reg(dst_name) << " = &"
                          << ref(ins.operands[0]) << ";\n";
                    else
                        s << "    " << assign_text(ref(dst),
                                                   ref(ins.operands[0])) << ";\n";
                    return;
                }
                {
                    bool plain_whole = !kCompound.count(ins.extra) &&
                                       ins.extra != "str_append" &&
                                       ins.extra != "global_init";
                    s << "    " << assign_text(ref(dst, !plain_whole),
                                               ref(ins.operands[0])) << ";\n";
                }
                return;
            }

            case IROpcode::AddrOf: {
                if (ins.operands.empty()) return;
                s << "    " << d() << " = &" << ref_arg(ins.operands[0], true)
                  << ";\n";
                return;
            }

            case IROpcode::Call: {
                std::string callee = strip_pct(ins.extra);
                if (callee == "$cast") {
                    if (ins.operands.empty()) return;
                    std::string to = xil_sized_cpp(ins.ty);
                    if (to.empty()) to = ins.ty == "int" ? "long long" : ins.ty == "float" ? "double"
                                        : ins.ty == "bool" ? "bool" : xil_cpp_type_from_string(ins.ty);
                    if (ins.ty == "char" && ins.from_ty != "char")
                        s << "    " << d() << " = _xp_to_char(static_cast<uint64_t>(" << ref(ins.operands[0]) << "));\n";
                    else
                    // float -> integer truncates toward zero and saturates (NaN -> 0)
                    if (xil_is_int_name(ins.ty) && xil_is_float_name(ins.from_ty))
                        s << "    " << d() << " = _xp_f2i<" << to << ">(" << ref(ins.operands[0]) << ");\n";
                    else if ((!ins.ty.empty() && ins.ty[0] == '*') ||
                             (!ins.from_ty.empty() && ins.from_ty[0] == '*'))
                        // Raw-pointer cast (see the AST emission).
                        s << "    " << d() << " = reinterpret_cast<" << to << ">(" << ref(ins.operands[0]) << ");\n";
                    else
                        s << "    " << d() << " = static_cast<" << to << ">(" << ref(ins.operands[0]) << ");\n";
                    return;
                }
                // obj.method(args...) on a builtin Vec<T>/Map<K,V>/
                // Set<T> — tagged by ir_lower.cpp's CallExpr lowering
                // with a "$coll:" extra prefix (see its own comment),
                // or "$collptr:" when the receiver came from GEPAddr
                // (a struct-field receiver, e.g. `b.items.push(x)` —
                // see ir_lower.cpp's own comment on why this needs a
                // pointer rather than lower_expr's usual value-copy).
                // operands[0] is the receiver itself for "$coll:" (not
                // &receiver — unlike a real impl method call below,
                // STL container methods are called directly on the
                // object), or a pointer to it for "$collptr:" (needing
                // "->"/"(*recv)." dereference — see recv construction
                // below), the rest are the call's real arguments.
                // Handled as its own branch, before the generic
                // extern/math/free-function dispatch below, since this
                // needs genuine C++ member-call syntax (obj.method(...))
                // rather than a free function call — a shape none of
                // the branches below produce.
                if (callee == "$str_append_at" ||
                    callee == "$str_append_at_ptr") {
                    // v[i] += rhs / v[i] = v[i] + rhs: append in
                    // place on the element (bounds-checked with
                    // the Vec.set panic contract).
                    if (ins.operands.size() != 3) return;
                    std::string recv = callee == "$str_append_at_ptr"
                        ? ("(*" + ref(ins.operands[0]) + ")")
                        : ref(ins.operands[0]);
                    std::string call_expr =
                        "[&]{ auto _xp_i = (long long)(" + ref(ins.operands[1]) +
                        "); if (_xp_i < 0 || _xp_i >= (long long)" + recv +
                        ".size()) panic(\"Vec.set: index out of range\"); " +
                        recv + "[(size_t)_xp_i] += " + ref(ins.operands[2]) +
                        "; return " + recv + "[(size_t)_xp_i]; }()";
                    if (dest_declared())
                        s << "    " << d() << " = " << call_expr << ";\n";
                    else
                        s << "    " << call_expr << ";\n";
                    return;
                }
                bool is_coll_ptr = callee.compare(0, 9, "$collptr:") == 0;
                if (callee.compare(0, 6, "$coll:") == 0 || is_coll_ptr) {
                    std::string method = callee.substr(is_coll_ptr ? 9 : 6);
                    if (ins.operands.empty()) { return; }
                    std::string recv = is_coll_ptr ? ("(*" + ref(ins.operands[0]) + ")")
                                                    : ref(ins.operands[0]);
                    std::ostringstream cargs;
                    for (size_t i = 1; i < ins.operands.size(); i++) {
                        if (i > 1) cargs << ", ";
                        cargs << ref(ins.operands[i]);
                    }
                    // Resolve which collection kind (Vec/Map/Set) the
                    // receiver actually is, so push/get/set/etc. map to
                    // the right STL member — the method name alone
                    // isn't enough (e.g. "len" is shared by all three,
                    // but "push" only makes sense for Vec).
                    auto [recv_ct, recv_struct_raw] = infer_operand_type(ins.operands[0]);
                    const std::string recv_struct = xil_strip_ownership(recv_struct_raw);
                    std::string kind = recv_struct.compare(0, 4, "Vec<") == 0 ? "Vec"
                                      : recv_struct.compare(0, 4, "Map<") == 0 ? "Map"
                                      : recv_struct.compare(0, 4, "Set<") == 0 ? "Set" : "";
                    std::string call_expr;
                    // Key/element types of the receiver, for the
                    // enumeration snapshots and the float-key check.
                    std::vector<std::string> recv_args;
                    if (kind == "Map" || kind == "Set") {
                        std::string inner = recv_struct.substr(4, recv_struct.size() - 5);
                        recv_args = fntype::split_top_level(inner);
                        if (!recv_args.empty() &&
                            (recv_args[0] == "float" || recv_args[0] == "double" || recv_args[0] == "f32"))
                            throw std::runtime_error(std::string(kind == "Map" ? "Map key type '" : "Set element type '") +
                                recv_args[0] + "' is not supported (keys are int-family, bool, char, or str)");
                    }
                    if (kind == "Vec") {
                        if (method == "push")      {
                            // push_back returns void — statement form,
                            // not a value-producing call_expr (mirrors
                            // the pre-existing discarded-call-result
                            // bug elsewhere in this emitter — see the
                            // used_as_operand pruning in emit()'s
                            // forward-declare pass — by simply never
                            // routing push's dest register through d()
                            // at all).
                            s << "    " << recv << ".push_back(" << cargs.str() << ");\n";
                            return;
                        }
                        else if (method == "get" || method == "at")  {
                            // Same bounds contract as the AST backend:
                            // panic("Vec.get: index out of range"),
                            // never std::vector::at's abort.
                            call_expr = "[&]{ auto _xp_i = (long long)(" + ref(ins.operands[1]) +
                                        "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                        " panic(\"Vec.get: index out of range\");" +
                                        " return " + recv + "[(size_t)_xp_i]; }()";
                        }
                        else if (method == "get_unchecked" ||
                                 method == "at_unchecked") {
                            // Lysogen Phase 5: the middle-end proof
                            // pass proved 0 <= index < len here;
                            // the check is eliminated, not skipped
                            // on faith.
                            call_expr = recv + "[(size_t)(long long)(" +
                                        ref(ins.operands[1]) + ")]";
                        }
                        else if (method == "set")  {
                            // v.set(i, x) evaluates to the stored
                            // value (an assignment expression), like
                            // the AST backend — so it can be a
                            // call_expr, not a statement. Bounds-checked
                            // with the shared panic message, as there.
                            call_expr = "[&]{ auto _xp_i = (long long)(" + ref(ins.operands[1]) +
                                        "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                        " panic(\"Vec.set: index out of range\");" +
                                        " auto _xp_pv = " + ref(ins.operands[2]) + ";" +
                                        " " + recv + "[(size_t)_xp_i] = _xp_pv; return _xp_pv; }()";
                        }
                        else if ((method == "len" || method == "size"))  call_expr = recv + ".size()";
                        else if (method == "pop")  {
                            // std::vector::pop_back() returns void, but
                            // XPhage's pop() returns the removed
                            // element — wrap in an inline lambda that
                            // reads back() before popping. An empty pop
                            // panics with the shared message (it was a
                            // segfault here before).
                            call_expr = "[&]{ if (" + recv + ".empty()) panic(\"Vec.pop: empty Vec\");" +
                                        " auto _xp_pv = " + recv + ".back(); " +
                                        recv + ".pop_back(); return _xp_pv; }()";
                        }
                        else if (method == "clear") {
                            s << "    " << recv << ".clear();\n";
                            return;
                        }
                        else if (method == "reserve") {
                            // Capacity only; non-positive is a
                            // no-op (same contract as AST/native).
                            s << "    { auto _xp_n = (long long)("
                              << ref(ins.operands[1])
                              << "); if (_xp_n > 0) " << recv
                              << ".reserve((size_t)_xp_n); }\n";
                            return;
                        }
                        else if (method == "is_empty") call_expr = "(" + recv + ".empty())";
                        else if (method == "first")
                            call_expr = "[&]{ if (" + recv + ".empty()) panic(\"Vec.first: empty Vec\");" +
                                        " return " + recv + ".front(); }()";
                        else if (method == "last")
                            call_expr = "[&]{ if (" + recv + ".empty()) panic(\"Vec.last: empty Vec\");" +
                                        " return " + recv + ".back(); }()";
                        else if (method == "remove_at") {
                            call_expr = "[&]{ auto _xp_i = (long long)(" + ref(ins.operands[1]) +
                                        "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                        " panic(\"Vec.remove_at: index out of range\");" +
                                        " auto _xp_pv = " + recv + "[(size_t)_xp_i]; " +
                                        recv + ".erase(" + recv + ".begin() + _xp_i); return _xp_pv; }()";
                        }
                        else call_expr = recv + "." + method + "(" + cargs.str() + ")";
                    } else if (kind == "Map") {
                        if (method == "set") {
                            // Assignment expression — evaluates to
                            // the stored value, like the AST backend.
                            call_expr = "(" + recv + "[" + ref(ins.operands[1]) + "] = " +
                                        ref(ins.operands[2]) + ")";
                        }
                        // Map.get's contract on every backend: a
                        // missing key panics with this exact message
                        // (the LLVM runtime panics identically),
                        // never std::map::at's abort, never a
                        // silent default.
                        // Receiver bound once (see the AST emission:
                        // a spliced-twice temporary receiver gave a
                        // dangling iterator and a wrong value).
                        else if (method == "get")
                            call_expr = "[&]{ auto&& _xp_m = " + recv + "; auto _xp_it = _xp_m.find(" + cargs.str() +
                                        "); if (_xp_it == _xp_m.end()) panic(\"Map.get: key not present\");" +
                                        " return _xp_it->second; }()";
                        else if (method == "get_or")
                            call_expr = "[&]{ auto&& _xp_m = " + recv + "; auto _xp_it = _xp_m.find(" + ref(ins.operands[1]) +
                                        "); return _xp_it == _xp_m.end() ? (" +
                                        ref(ins.operands[2]) + ") : _xp_it->second; }()";
                        else if (method == "has")      call_expr = "(" + recv + ".count(" + cargs.str() + ") > 0)";
                        else if (method == "remove")   call_expr = recv + ".erase(" + cargs.str() + ")";
                        else if ((method == "len" || method == "size"))      call_expr = recv + ".size()";
                        else if (method == "clear") {
                            s << "    " << recv << ".clear();\n";
                            return;
                        }
                        else if (method == "is_empty") call_expr = "(" + recv + ".empty())";
                        else if ((method == "keys" || method == "values") && recv_args.size() == 2) {
                            // Enumeration snapshot in insertion
                            // order (see the AST emission).
                            std::string et = xil_cpp_type_from_string(method == "keys" ? recv_args[0] : recv_args[1]);
                            std::string part = method == "keys" ? "first" : "second";
                            call_expr = "[&]{ _xp_vec<" + et + "> _xp_vs; _xp_vs.reserve(" +
                                        recv + ".size()); for (const auto& _xp_p : " + recv +
                                        ") _xp_vs.push_back(_xp_p." + part + "); return _xp_vs; }()";
                        }
                        else call_expr = recv + "." + method + "(" + cargs.str() + ")";
                    } else if (kind == "Set") {
                        // std::set::insert returns std::pair<iterator,
                        // bool> — need .second for XPhage's add(), which
                        // returns just the "was newly inserted" bool
                        // (caught by testing: assigning the pair
                        // directly to a bool-typed register failed to
                        // compile).
                        if (method == "add")           call_expr = recv + ".insert(" + cargs.str() + ").second";
                        else if (method == "has")      call_expr = "(" + recv + ".count(" + cargs.str() + ") > 0)";
                        else if (method == "remove")   call_expr = recv + ".erase(" + cargs.str() + ")";
                        else if ((method == "len" || method == "size"))      call_expr = recv + ".size()";
                        else if (method == "clear") {
                            s << "    " << recv << ".clear();\n";
                            return;
                        }
                        else if (method == "is_empty") call_expr = "(" + recv + ".empty())";
                        else if (method == "to_vec" && recv_args.size() == 1)
                            call_expr = "_xp_vec<" + xil_cpp_type_from_string(recv_args[0]) + ">(" +
                                        recv + ".begin(), " + recv + ".end())";
                        else call_expr = recv + "." + method + "(" + cargs.str() + ")";
                    } else {
                        // Unresolved receiver kind (shouldn't happen —
                        // ir_lower.cpp only emits "$coll:" when the
                        // tracked var_types entry already matched
                        // Vec</Map</Set<) — fall back to a plain member
                        // call rather than silently dropping the
                        // instruction.
                        call_expr = recv + "." + method + "(" + cargs.str() + ")";
                    }
                    if (dest_declared())
                        s << "    " << d() << " = "
                          << (is_ref_reg(strip_pct(ins.dest))
                                  ? "&(" + call_expr + ")" : call_expr)
                          << ";\n";
                    else                 s << "    " << call_expr << ";\n";
                    return;
                }
                bool is_extern_call = funcs_.is_extern.count(callee) && funcs_.is_extern.at(callee);
                std::ostringstream args;
                if (is_extern_call) {
                    // extern "C" call: append .c_str() to every
                    // str-typed argument, matching the const char*
                    // parameter type the declaration was emitted
                    // with (see the forward-decl loop in
                    // transpile_ir). Positions beyond the recorded
                    // param list (e.g. a signature mismatch) are left
                    // unwrapped rather than guessed at.
                    auto& str_params = funcs_.extern_str_params.count(callee)
                                      ? funcs_.extern_str_params.at(callee)
                                      : std::vector<bool>{};
                    auto& closure_params =
                        funcs_.extern_closure_params.count(callee)
                            ? funcs_.extern_closure_params.at(callee)
                            : std::vector<bool>{};
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) args << ", ";
                        bool box = i < closure_params.size() && closure_params[i];
                        if (box) args << "_xp_task_box(";
                        args << ref(ins.operands[i]);
                        if (box) args << ")";
                        else if (i < str_params.size() && str_params[i])
                            args << ".c_str()";
                    }
                } else {
                    auto rp_it = funcs_.ref_params.find(callee);
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) args << ", ";
                        bool borrowed = rp_it != funcs_.ref_params.end() &&
                            i < rp_it->second.size() && rp_it->second[i] != 0;
                        std::string arg = ref_arg(ins.operands[i], borrowed);
                        // A method call on a `ref` receiver addresses
                        // it as `const T*` (AddrOf/GEPAddr keep the
                        // const), but every impl method's implicit
                        // self parameter is `T*` so a mutating method
                        // can write through it. XPhage mutability is
                        // sema's call, not C++ const's: calling a
                        // mutating method through a read-only `ref`
                        // is already XP3003 before codegen, so a
                        // const receiver here only ever reaches a
                        // non-mutating method — strip the C++ const
                        // back off, exactly as the AST backend's
                        // const method + const_cast self alias does.
                        if (i == 0 && funcs_.method_self.count(callee)) {
                            auto [act, asn] =
                                infer_operand_type(ins.operands[i]);
                            (void)asn;
                            if (act.compare(0, 6, "const ") == 0 &&
                                !act.empty() && act.back() == '*')
                                arg = "const_cast<" + act.substr(6) +
                                      ">(" + arg + ")";
                        }
                        args << arg;
                    }
                }
                std::string call_expr;
                if (callee.rfind("xp_agg_box__", 0) == 0 ||
                    callee.rfind("xp_agg_unbox__", 0) == 0 ||
                    callee.rfind("xp_agg_box_free__", 0) == 0) {
                    // EchoAgg<T> intrinsics (see AST backend): heap
                    // copy named by an int handle; unbox copies out;
                    // box_free destroys the boxed original. T from
                    // the callee's recorded signature.
                    auto strip_ref = [](std::string t) {
                        if (t.compare(0, 8, "mut_ref ") == 0) return t.substr(8);
                        if (t.compare(0, 4, "ref ") == 0) return t.substr(4);
                        return t;
                    };
                    std::string arg0 = ins.operands.empty()
                        ? "0" : ref(ins.operands[0]);
                    if (callee.rfind("xp_agg_box_free__", 0) == 0) {
                        std::string wt;
                        auto pit = funcs_.param_type_names.find(callee);
                        if (pit != funcs_.param_type_names.end() &&
                            pit->second.size() >= 2)
                            wt = strip_ref(pit->second[1]);
                        call_expr = "(delete reinterpret_cast<" +
                            xil_cpp_type(IRType::Struct, wt) + "*>(" +
                            arg0 + "), 0LL)";
                    } else if (callee.rfind("xp_agg_unbox__", 0) == 0) {
                        std::string rt;
                        auto rit = funcs_.rets.find(callee);
                        if (rit != funcs_.rets.end()) rt = rit->second.second;
                        call_expr = "(*reinterpret_cast<" +
                            xil_cpp_type(IRType::Struct, rt) + "*>(" +
                            arg0 + "))";
                    } else {
                        call_expr =
                            "reinterpret_cast<long long>(new auto(" +
                            arg0 + "))";
                    }
                } else if (callee == "fstring_format") {
                    // ins.operands[0] is the raw (unquoted, unescaped)
                    // f-string source text — a real interpolation
                    // pass belongs in the lexer/parser; XIL emission
                    // just forwards it as a runtime call so behavior
                    // matches the AST transpiler's f-string handling
                    // rather than silently truncating it.
                    call_expr = "xp_fstring_format(" + args.str() + ")";
                } else if (callee == "iter_has_next") {
                    call_expr = "xp_iter_has_next(" + args.str() + ")";
                } else if (is_extern_call) {
                    // Deliberately NOT xil_cpp_name(callee) — an
                    // extern symbol's name must match the external
                    // library's real exported symbol exactly (no "::"
                    // flattening, no C++-keyword rewriting). A
                    // str-typed return value is wrapped back into
                    // std::string so it behaves like any other
                    // XPhage string value at the call site (supports
                    // concatenation, xp_to_string, etc.) rather than
                    // leaking a raw const char* into code that
                    // expects std::string semantics.
                    bool wrap_return = funcs_.rets.count(callee) &&
                                        funcs_.rets.at(callee).first == IRType::String;
                    call_expr = extern_cpp_name(callee) + "(" + args.str() + ")";
                    if (wrap_return) call_expr = "std::string(" + call_expr + ")";
                } else {
                    call_expr = xil_cpp_name(callee) + "(" + args.str() + ")";
                }
                if (dest_declared())
                    s << "    " << d() << " = "
                      << (is_ref_reg(strip_pct(ins.dest))
                              ? "&(" + call_expr + ")" : call_expr)
                      << ";\n";
                else                 s << "    " << call_expr << ";\n";
                return;
            }

            case IROpcode::GEP: {
                if (ins.operands.empty()) return;
                // A purely-numeric extra ("0", "1", ...) is a tuple
                // positional index (point.0, point.1 — see
                // parse_member's NUMBER_INT handling), which needs
                // std::get<N>(obj) rather than ordinary obj.field
                // member-access syntax (a tuple has no named members
                // at all in the generated std::tuple<...> — there is
                // no "0" field to dot into).
                bool is_index = !ins.extra.empty() &&
                    std::all_of(ins.extra.begin(), ins.extra.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (is_index) {
                    std::string lv = lvalue_expr(ins.operands[0]);
                    s << "    " << d() << " = std::get<" << ins.extra << ">("
                      << (lv.empty() ? ref(ins.operands[0]) : lv) << ");\n";
                    return;
                }
                {
                    // Nested field read (w.inner.n): read through
                    // the real place, not the inner GEP's copy —
                    // the copy is stale after any nested store.
                    std::string lv = lvalue_expr(ins.operands[0]);
                    if (!lv.empty()) {
                        s << "    " << d() << " = " << lv << "."
                          << xil_cpp_name(ins.extra) << ";\n";
                        return;
                    }
                }
                // A pointer-typed object (the implicit `self`
                // parameter inside a method body is the concrete
                // case — see ImplDecl's lowering, which gives self
                // IRType::Ptr — but this also covers any other
                // pointer-typed GEP target) needs `->` instead of
                // `.`. Detected via the operand's own already-
                // resolved C++ type string ending in '*', since the
                // register-type map is the one place this backend
                // already tracks "is this a pointer" reliably.
                std::string obj_ref = ref(ins.operands[0]);
                std::string obj_name = strip_pct(ins.operands[0]);
                bool is_ptr = false;
                auto rit = reg_types_.find(obj_name);
                if (rit != reg_types_.end() && !rit->second.cpp_type.empty() &&
                    rit->second.cpp_type.back() == '*') {
                    is_ptr = true;
                } else if (is_param(obj_name)) {
                    for (auto& p : fn_.params) {
                        if (p.name == obj_name && p.type == IRType::Ptr) { is_ptr = true; break; }
                    }
                }
                s << "    " << d() << " = " << obj_ref << (is_ptr ? "->" : ".")
                  << xil_cpp_name(ins.extra) << ";\n";
                return;
            }

            case IROpcode::GEPAddr: {
                if (ins.operands.empty()) return;
                // Identical is_ptr detection to GEP just above — see
                // its own comment. The only difference from GEP is
                // the leading "&" and not assigning through an
                // intermediate value copy: d() here is a pointer
                // register (see infer_instr's matching GEPAddr case),
                // and this takes the address of the real field
                // directly (&obj.field / &obj->field) rather than
                // reading the field's value into a copy first — see
                // GEPAddr's own comment in ir.hpp for the bug this
                // fixes (a mutating method call through a field
                // receiver silently mutating a throwaway copy).
                {
                    // Nested field address (w.inner.items.push):
                    // &w.inner.items, not &copy.items. A numeric
                    // extra is a tuple index: &std::get<N>(place),
                    // never &place.N (no such member exists).
                    bool is_index = !ins.extra.empty() &&
                        std::all_of(ins.extra.begin(), ins.extra.end(),
                                    [](unsigned char c){ return std::isdigit(c); });
                    std::string lv = lvalue_expr(ins.operands[0]);
                    if (!lv.empty()) {
                        if (is_index)
                            s << "    " << d() << " = &std::get<" << ins.extra
                              << ">(" << lv << ");\n";
                        else
                            s << "    " << d() << " = &" << lv << "."
                              << xil_cpp_name(ins.extra) << ";\n";
                        return;
                    }
                    if (is_index) {
                        std::string obj_ref = ref(ins.operands[0]);
                        std::string obj_name = strip_pct(ins.operands[0]);
                        auto rit = reg_types_.find(obj_name);
                        bool is_ptr = rit != reg_types_.end() &&
                            !rit->second.cpp_type.empty() &&
                            rit->second.cpp_type.back() == '*';
                        s << "    " << d() << " = &std::get<" << ins.extra
                          << ">(" << (is_ptr ? "*" + obj_ref : obj_ref)
                          << ");\n";
                        return;
                    }
                }
                std::string obj_ref = ref(ins.operands[0]);
                std::string obj_name = strip_pct(ins.operands[0]);
                bool is_ptr = false;
                auto rit2 = reg_types_.find(obj_name);
                if (rit2 != reg_types_.end() && !rit2->second.cpp_type.empty() &&
                    rit2->second.cpp_type.back() == '*') {
                    is_ptr = true;
                } else if (is_param(obj_name)) {
                    for (auto& p : fn_.params) {
                        if (p.name == obj_name && p.type == IRType::Ptr) { is_ptr = true; break; }
                    }
                }
                s << "    " << d() << " = &" << obj_ref << (is_ptr ? "->" : ".")
                  << xil_cpp_name(ins.extra) << ";\n";
                return;
            }

            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod:
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
            case IROpcode::And: case IROpcode::Or: {
                if (ins.operands.size() < 2) return;
                static const std::unordered_map<std::string,std::string> opstr = {
                    {"+","+"}, {"-","-"}, {"*","*"}, {"/","/"}, {"%","%"},
                    // bitwise and shifts: these fell through to the default "+" before
                    {"&","&"}, {"|","|"}, {"^","^"}, {"<<","<<"}, {">>",">>"},
                    {"==","=="}, {"!=","!="}, {"<","<"}, {"<=","<="},
                    {">",">"}, {">=",">="},
                    {"&&","&&"}, {"and","&&"}, {"||","||"}, {"or","||"},
                };
                std::string op = "+";
                auto it = opstr.find(ins.extra);
                if (it != opstr.end()) op = it->second;
                std::string sized = xil_sized_cpp(ins.ty);
                if (!sized.empty()) {
                    // wraps at the type's width; shifts mask their count
                    if (op == "<<" || op == ">>")
                        s << "    " << d() << " = _xp_" << (op == "<<" ? "shl" : "shr") << "<" << sized << ">("
                          << ref(ins.operands[0]) << ", " << ref(ins.operands[1]) << ");\n";
                    else if (op == "/" || op == "%")
                        s << "    " << d() << " = _xp_" << (op == "/" ? "idiv" : "imod")
                          << "<" << sized << ">(" << ref(ins.operands[0]) << ", "
                          << ref(ins.operands[1]) << ");\n";
                    else
                        s << "    " << d() << " = static_cast<" << sized << ">(" << ref(ins.operands[0])
                          << " " << op << " " << ref(ins.operands[1]) << ");\n";
                    return;
                }
                if (op == "<<" || op == ">>") {
                    s << "    " << d() << " = " << ref(ins.operands[0]) << " " << op << " "
                      << ref(ins.operands[1]) << ";\n";
                    return;
                }
                if (op == "/" || op == "%") {
                    s << "    " << d() << " = _xp_" << (op == "/" ? "div" : "mod") << "("
                      << ref(ins.operands[0]) << ", " << ref(ins.operands[1]) << ");\n";
                    return;
                }
                s << "    " << d() << " = " << ref(ins.operands[0]) << " " << op
                  << " " << ref(ins.operands[1]) << ";\n";
                return;
            }

            case IROpcode::Not: {
                if (ins.operands.empty()) return;
                // "bitwise" (from a source-level `~x`) uses C++'s
                // bitwise-complement operator; everything else
                // (logical `!x`) uses logical negation, as before.
                std::string op = (ins.extra == "bitwise") ? "~" : "!";
                std::string sized = xil_sized_cpp(ins.ty);
                if (!sized.empty() && ins.extra == "bitwise") {
                    s << "    " << d() << " = static_cast<" << sized << ">(~" << ref(ins.operands[0]) << ");\n";
                    return;
                }
                s << "    " << d() << " = " << op << "(" << ref(ins.operands[0]) << ");\n";
                return;
            }

            case IROpcode::Br: {
                if (ins.extra == "break") { s << "    break;\n"; return; }
                if (ins.extra == "continue") { s << "    continue;\n"; return; }
                if (!ins.operands.empty()) s << "    goto " << ins.operands[0] << ";\n";
                return;
            }

            case IROpcode::BrCond: {
                if (ins.operands.size() < 3) return;
                s << "    if (" << ref(ins.operands[0]) << ") goto " << ins.operands[1]
                  << "; else goto " << ins.operands[2] << ";\n";
                return;
            }

            case IROpcode::Ret: {
                if (ins.operands.empty() || ins.operands[0] == "void") {
                    // Bare `return`: main exits 0 (its C++ signature
                    // is forced to int); a void pulse — IRType::Void
                    // for `-> void`, IRType::Auto for no declared
                    // return type, both emitted as C++ void — is a
                    // plain `return;` (Auto used to fall into the
                    // `return {};` arm and fail C++ compilation);
                    // a value pulse returns the default value.
                    if (fn_.name == "main") s << "    return 0;\n";
                    else if (fn_.ret_type == IRType::Void ||
                             fn_.ret_type == IRType::Auto) s << "    return;\n";
                    else s << "    return {};\n";
                } else if (ins.operands[0] == "0" && fn_.name == "main") {
                    s << "    return 0;\n";
                } else {
                    // Returning a ref/mut_ref: return the real
                    // place (h.items), not the GEP scratch register
                    // that holds a copy — `return r0;` returned a
                    // reference to a local and segfaulted.
                    bool ref_ret =
                        fn_.ret_type_name.compare(0, 4, "ref ") == 0 ||
                        fn_.ret_type_name.compare(0, 8, "mut_ref ") == 0;
                    s << "    return "
                      << (ref_ret ? ref_arg(ins.operands[0], true)
                                  : ref(ins.operands[0]))
                      << ";\n";
                }
                return;
            }

            case IROpcode::Beam: {
                std::string v = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                s << "    std::cout << _xp_show(" << v << ") << std::endl;\n";
                return;
            }

            case IROpcode::Bypass: {
                std::string v = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                s << "    std::system((" << v << ").c_str());\n";
                return;
            }

            case IROpcode::Emit: {
                std::string ev = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                s << "    EventBus::global().emit(" << ev << ");\n";
                return;
            }

            case IROpcode::Absorb: {
                std::string ev = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                // ins.extra carries the name of the handler function
                // ir_lower.cpp lowered the absorb body into (see the
                // AbsorbStmt case there). Previously this always
                // registered an empty no-op lambda regardless of
                // extra, silently discarding every absorb body — the
                // handler function must actually be invoked from
                // inside the lambda EventBus::on expects, since
                // EventBus's Handler signature takes a
                // std::unordered_map<std::string,std::string> payload
                // parameter that the generated handler_name() function
                // (always zero-arg, since payload capture isn't wired
                // up yet — see the language book's emit-with-data
                // examples for the feature this doesn't cover) doesn't
                // accept.
                std::string handler = ins.extra.empty() ? "" : xil_cpp_name(ins.extra);
                // EventBus::on() returns void — do not assign it to
                // d() (that register exists only for IR-shape
                // uniformity, see the inference-phase comment above).
                if (!handler.empty()) {
                    s << "    EventBus::global().on(" << ev
                      << ", [](const std::unordered_map<std::string,std::string>&){ "
                      << handler << "(); });\n";
                } else {
                    s << "    EventBus::global().on(" << ev
                      << ", [](const std::unordered_map<std::string,std::string>&){});\n";
                }
                return;
            }

            case IROpcode::Quantum: {
                s << "    // quantum block start (thread_spawn)\n";
                return;
            }

            case IROpcode::Spawn: {
                // extra == "tuple": construct via std::make_tuple.
                if (ins.extra == "tuple") {
                    std::ostringstream args;
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) args << ", ";
                        args << ref(ins.operands[i]);
                    }
                    s << "    " << d() << " = std::make_tuple(" << args.str() << ");\n";
                    return;
                }
                // Otherwise extra is "EnumName::VariantName" (see
                // ir_lower.cpp's CallExpr/MemberExpr enum-construction
                // lowering). Constructs via the static factory
                // emit_enum_decl() generated
                // (EnumName::make_VariantName(args...)) — deliberately
                // not xil_cpp_name(extra) as a single qualified callee
                // the way an ordinary function call would be, since
                // "EnumName::VariantName" needs to become
                // "EnumName::make_VariantName", not a flattened
                // "EnumName_VariantName" identifier.
                // Realm-qualified enum: extra is
                // "Geometry::Shape::Square" — the variant is the
                // last segment, the enum name everything before it.
                size_t sep = ins.extra.rfind("::");
                if (sep == std::string::npos) return;
                std::string enum_name   = xil_cpp_name(ins.extra.substr(0, sep));
                std::string variant_name = xil_cpp_name(ins.extra.substr(sep + 2));
                std::ostringstream args;
                for (size_t i = 0; i < ins.operands.size(); i++) {
                    if (i) args << ", ";
                    args << ref(ins.operands[i]);
                }
                s << "    " << d() << " = " << enum_name << "::make_" << variant_name
                  << "(" << args.str() << ");\n";
                return;
            }

            case IROpcode::EnumMatch: {
                // operands: {subject, binding_name_or_empty}
                // extra: "EnumName.VariantName" — dot-separated,
                // matching parse_probe_stmt's pattern text exactly
                // (arm->value is built as `name + "." + variant`, not
                // "::" — unlike Spawn's ir_lower.cpp construction
                // side, which does use "::"). Splitting on "::" here
                // (the original version of this code) silently found
                // no separator at all, so enum_name ended up empty
                // and variant_name ended up holding the *entire*
                // "Status.Ok" string — producing malformed C++ like
                // `::XpTag::Status.Ok`. EnumRegistry::variant_index is
                // keyed with "::" (to match Spawn/construction), so
                // the lookup key is rebuilt with "::" after parsing
                // the "." form apart.
                if (ins.operands.empty()) return;
                std::string subj = ref(ins.operands[0]);
                std::string binding = ins.operands.size() > 1 ? ins.operands[1] : "";
                size_t sep = ins.extra.find('.');
                std::string enum_name   = (sep == std::string::npos) ? "" : ins.extra.substr(0, sep);
                std::string variant_name = (sep == std::string::npos) ? ins.extra : ins.extra.substr(sep + 1);
                std::string cpp_enum   = xil_cpp_name(enum_name);
                std::string cpp_variant = xil_cpp_name(variant_name);
                std::string lookup_key = enum_name + "::" + variant_name;
                s << "    " << d() << " = (" << subj << ".xp_tag == " << cpp_enum
                  << "::XpTag::" << cpp_variant << ");\n";
                // A binding name means this variant is data-carrying
                // and the pattern wants its payload bound to a new
                // local — e.g. `diverge Status.Error(msg) -> ...`
                // binds msg. The extraction (std::get<N>) is only
                // safe to run once the tag comparison above has
                // already confirmed the variant matches, so it's
                // guarded by the same condition rather than
                // unconditionally executed — an unconditional
                // std::get on the wrong active alternative would
                // throw std::bad_variant_access at runtime.
                if (!binding.empty() && enums_.decls.count(enum_name)) {
                    auto vit = enums_.variant_index.find(lookup_key);
                    if (vit != enums_.variant_index.end()) {
                        size_t idx = vit->second;
                        // Plain, guarded assignment now, not `auto
                        // binding = cond ? ... : ...` — the binding's
                        // declaration is hoisted separately (see the
                        // inference-phase EnumMatch case), same as
                        // every other register, specifically so a
                        // goto from an earlier non-matching arm can
                        // legally jump over this statement to reach
                        // probe_end. The `if` guard (rather than an
                        // unconditional assignment) still matters: it
                        // is undefined behavior to std::get<N> an
                        // inactive std::variant alternative, and this
                        // instruction executes *before* control
                        // branches on the match result — it doesn't
                        // know yet whether the tag actually matched.
                        // std::get<N>(lvalue_variant) returns a
                        // reference (T&); wrapping in
                        // std::decay_t<...>(...) forces a copy so the
                        // assignment target (a plain T local, not a
                        // reference) is compatible.
                        // Payload field index for this binding (third
                        // operand; absent means field 0 — the `?` case).
                        size_t field_idx = 0;
                        if (ins.operands.size() > 2 && !ins.operands[2].empty() &&
                            std::isdigit((unsigned char)ins.operands[2][0]))
                            field_idx = (size_t)std::stoul(ins.operands[2]);
                        // A multi-field variant stores its fields as
                        // ONE std::tuple alternative (see
                        // emit_enum_decl), so field F is
                        // std::get<F>(std::get<idx>(payload)); a
                        // single-field variant stores the value
                        // directly as the alternative. The old code
                        // always emitted the single-field form, so a
                        // multi-field binding was assigned the whole
                        // tuple (a compile error for e.g. a str field,
                        // and silently the wrong value where the tuple
                        // happened to convert).
                        size_t payload_n = 1;
                        auto eit2 = enums_.decls.find(enum_name);
                        if (eit2 != enums_.decls.end() && idx < eit2->second.variants.size())
                            payload_n = eit2->second.variants[idx].payload.size();
                        std::string extract = "std::get<" + std::to_string(idx) + ">(" + subj + ".payload)";
                        if (payload_n > 1)
                            extract = "std::get<" + std::to_string(field_idx) + ">(" + extract + ")";
                        s << "    if (" << d() << ") " << cpp_reg(binding)
                          << " = std::decay_t<decltype(" << extract << ")>(" << extract << ");\n";
                    }
                }
                return;
            }

            case IROpcode::Chronos: {
                std::string ms = ins.operands.empty() ? "0" : ref(ins.operands[0]);
                s << "    std::this_thread::sleep_for(std::chrono::milliseconds(" << ms << "));\n";
                return;
            }

            case IROpcode::Await: {
                if (!ins.operands.empty())
                    s << "    " << d() << " = (" << ref(ins.operands[0]) << ").get();\n";
                return;
            }

            case IROpcode::Yield: {
                if (!ins.operands.empty()) s << "    co_yield " << ref(ins.operands[0]) << ";\n";
                return;
            }

            case IROpcode::Proc: {
                std::string v = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                s << "    " << d() << " = std::system((" << v << ").c_str());\n";
                return;
            }

            case IROpcode::Env: {
                s << "    " << d() << " = std::getenv(\"" << ins.extra
                  << "\") ? std::string(std::getenv(\"" << ins.extra << "\")) : std::string();\n";
                return;
            }

            case IROpcode::MakeClosure: {
                // extra = "<lifted fn>\n<fn type>\n<captures>";
                // operands = capture snapshot values. The closure
                // value is a std::function capturing the shared
                // environment by value — copies share the env.
                size_t nl1 = ins.extra.find('\n');
                size_t nl2 = nl1 == std::string::npos
                                 ? std::string::npos
                                 : ins.extra.find('\n', nl1 + 1);
                if (nl1 == std::string::npos) return;
                std::string lifted = ins.extra.substr(0, nl1);
                std::string fn_type = ins.extra.substr(
                    nl1 + 1, nl2 == std::string::npos
                                 ? std::string::npos
                                 : nl2 - nl1 - 1);
                std::string caps_enc = nl2 == std::string::npos
                                           ? "" : ins.extra.substr(nl2 + 1);
                auto caps = fntype::parse_captures(caps_enc);
                std::vector<std::string> ps;
                std::string r;
                fntype::split_fn_type(fn_type, ps, r);
                std::ostringstream expr;
                expr << xil_fn_cpp_type(fn_type)
                     << "([_xp_env = std::make_shared<std::tuple<";
                for (size_t i = 0; i < caps.size(); i++) {
                    if (i) expr << ", ";
                    expr << xil_cpp_type_from_string(caps[i].second);
                }
                expr << ">>(";
                for (size_t i = 0; i < ins.operands.size(); i++) {
                    if (i) expr << ", ";
                    expr << ref(ins.operands[i]);
                }
                expr << ")](";
                for (size_t i = 0; i < ps.size(); i++) {
                    if (i) expr << ", ";
                    // Borrowed closure parameters stay references
                    // through the wrapper lambda, or the lifted
                    // body would mutate the wrapper's copy.
                    if (ps[i].compare(0, 8, "mut_ref ") == 0)
                        expr << xil_cpp_type_from_string(ps[i].substr(8)) << "&";
                    else if (ps[i].compare(0, 4, "ref ") == 0)
                        expr << "const " << xil_cpp_type_from_string(ps[i].substr(4)) << "&";
                    else
                        expr << xil_cpp_type_from_string(ps[i]);
                    expr << " _xp_a" << i;
                }
                expr << ") -> " << xil_cpp_type_from_string(r) << " { ";
                if (r != "void") expr << "return ";
                expr << xil_cpp_name(lifted) << "(_xp_env";
                for (size_t i = 0; i < ps.size(); i++)
                    expr << ", _xp_a" << i;
                expr << "); })";
                if (dest_declared())
                    s << "    " << d() << " = " << expr.str() << ";\n";
                else
                    s << "    " << expr.str() << ";\n";
                return;
            }

            case IROpcode::CallClosure: {
                // operands = [callee, args...]; extra = fn type.
                // Same empty-closure guard/message as the AST path.
                if (ins.operands.empty()) return;
                std::vector<std::string> ps;
                std::string r;
                fntype::split_fn_type(ins.extra, ps, r);
                std::ostringstream expr;
                expr << "[&]{ auto&& _xp_f = (" << ref(ins.operands[0])
                     << "); if (!_xp_f) panic(\"called an empty closure "
                        "(it was never assigned a value)\"); ";
                if (r != "void") expr << "return ";
                expr << "_xp_f(";
                for (size_t i = 1; i < ins.operands.size(); i++) {
                    if (i > 1) expr << ", ";
                    bool borrowed = i - 1 < ps.size() &&
                        (ps[i - 1].compare(0, 4, "ref ") == 0 ||
                         ps[i - 1].compare(0, 8, "mut_ref ") == 0);
                    expr << ref_arg(ins.operands[i], borrowed);
                }
                expr << "); }()";
                if (r != "void" && dest_declared())
                    s << "    " << d() << " = " << expr.str() << ";\n";
                else
                    s << "    " << expr.str() << ";\n";
                return;
            }

            case IROpcode::Load: {
                if (ins.operands.empty()) return;
                if (dest_declared())
                    s << "    " << d() << " = *" << ref(ins.operands[0])
                      << ";\n";
                return;
            }

            case IROpcode::CapsuleEnter:
                s << "    xprt_capsule_enter();";
                if (!ins.extra.empty()) s << "  // capsule " << ins.extra;
                s << "\n";
                return;
            case IROpcode::CapsuleExit:
                s << "    xprt_capsule_exit();\n";
                return;
            case IROpcode::Nop:
            case IROpcode::Unreachable:
            default:
                return;
        }
    }

} // namespace detail
} // namespace xphage::codegen_transpiler
