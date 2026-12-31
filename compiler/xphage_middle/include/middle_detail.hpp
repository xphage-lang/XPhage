#pragma once
// xphage_middle internal: IRBuilder hub state + lowering declarations.
// xphage_middle is the compiler hub (typed IR + session state),
// the rustc_middle analogue: front end lowers into it, backends
// consume it, neither reaches around it.
// ============================================================
// xphage_middle — IR Lowering
// Walks Phase 1-3 AST, emits XPIR instructions
// AeonCoreX Lab
// ============================================================
#include "ir_lower.hpp"
#include <xphage/enum_shape.hpp>
#include <xphage/fn_type.hpp>
#include "xphage/version.hpp"
#include "lexer.hpp"
#include "parser.hpp"
#include <algorithm>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <iostream>
#include <functional>
#include <set>
#include <tuple>

namespace xphage::middle {

using namespace xphage::ir;

namespace detail {

using namespace xphage::ir;

// ── Type conversion ───────────────────────────────────────────
inline IRType map_type(const std::string& xp) {
    if (xp == "int"   || xp == "long long") return IRType::I64;
    if (xp == "float" || xp == "double")    return IRType::F64;
    if (xp == "bool")                        return IRType::Bool;
    if (xp == "str"   || xp == "string")    return IRType::String;
    if (xp == "void")                        return IRType::Void;
    // A closure type `pulse(int) -> int` (Stage 4): IRType::Func,
    // with the full type string preserved in type_name wherever
    // the value travels (param/field/payload/return), exactly the
    // way IRType::Struct preserves a forge name.
    if (fntype::is_fn_type(xp))              return IRType::Func;
    if (!xp.empty())                         return IRType::Struct;
    return IRType::Auto;
}

// The concrete type string to preserve alongside an IRType: the
// forge/enum/collection name for Struct, the full
// `pulse(...) -> ...` for Func, nothing for scalars (their IRType
// already says everything).
inline std::string preserved_type_name(IRType t, const std::string& xp) {
    // Borrow qualifiers must survive even on scalars: `mut_ref int`
    // is how every backend knows the parameter aliases the caller.
    // Dropping it for I64/F64/Bool/String made closure parameters
    // (whose IRType is mapped from the stripped type) silently
    // by-value on XIL and Lysogen.
    if (xp.compare(0, 4, "ref ") == 0 ||
        xp.compare(0, 8, "mut_ref ") == 0 ||
        xp.compare(0, 4, "own ") == 0)
        return xp;
    return (t == IRType::Struct || t == IRType::Func) ? xp : std::string();
}

// A top-level declaration with no written type (`shadow name =
// "XPhage"`) still has a definite type: the literal's. Without
// this the IR global was `auto` with an unquoted string
// initializer, which every backend had to guess at — Lysogen
// rejected it as a non-constant initializer. Binary/unary
// literal expressions infer from their leaves.
inline std::string infer_literal_type(const ASTNode& n) {
    switch (n.kind) {
        case NodeKind::StringLit: return "str";
        case NodeKind::IntLit:    return "int";
        case NodeKind::FloatLit:  return "float";
        case NodeKind::BoolLit:   return "bool";
        case NodeKind::CharLit:   return "char";
        case NodeKind::UnaryOp:
            return n.children.empty() || !n.children[0]
                       ? std::string()
                       : infer_literal_type(*n.children[0]);
        case NodeKind::BinaryOp: {
            if (n.children.size() != 2 || !n.children[0] || !n.children[1])
                return std::string();
            std::string a = infer_literal_type(*n.children[0]);
            std::string b = infer_literal_type(*n.children[1]);
            if (a == "str" || b == "str") return "str";
            if (a == "float" || b == "float") return "float";
            return a.empty() ? b : a;
        }
        default: return std::string();
    }
}

// ── IR Builder (SSA register allocator) ──────────────────────
class IRBuilder {
public:
    IRModule      mod;
    IRFunction*   cur_fn  = nullptr;
    IRBlock*      cur_blk = nullptr;
    int           reg_cnt = 0;
    // `use Geometry::circle_area` lets later code call the
    // unqualified `circle_area(...)`. Since realm members are
    // lowered under mangled, fully-qualified names (Geometry_
    // circle_area — see xil_cpp_name in the transpiler), a bare
    // identifier reference needs to be rewritten to the qualified
    // form at lowering time, or it simply won't resolve to anything
    // in the generated C++. Populated by a pre-pass over the whole
    // Program before any lowering happens (see lower_to_ir), so a
    // `use` declared anywhere (including after its first use — Yhe
    // language book doesn't document an ordering requirement) is
    // always visible.
    std::unordered_map<std::string, std::string> use_aliases; // bare name -> qualified name

    // Populated by a pre-pass (see collect_enums in lower_to_ir)
    // before any expression lowering happens, so `Status.Ok` /
    // `Status.Error(msg)` can be recognized as enum-variant
    // construction — as opposed to ordinary struct field access —
    // regardless of whether the `enum Status { ... }` declaration
    // appears before or after the code that constructs one.
    // name -> the original EnumDecl AST node (kept, rather than some
    // reduced form, so variant payload arity/types are available
    // directly during CallExpr lowering without a second lookup
    // structure).
    std::unordered_map<std::string, ASTNodePtr> known_enums;

    // Every declared forge/enum's method set, keyed by the receiver
    // type name: "Type::method" -> true for every method
    // `impl Type { method(self, ...) ... }` / `impl Nexus for Type
    // { ... }` declares. Populated by the same pre-pass that builds
    // known_enums (see collect_impls in lower_to_ir). Needed so
    // `obj.method(args)` can be recognized as a real method call
    // (lowered to a Call against the mangled "Type::method" function,
    // with &obj prepended as the implicit-self first argument) rather
    // than falling through to ordinary field access + calling the
    // result as if it were a function pointer — which is meaningless
    // and was the previous (only ever accidental/unintended) behavior
    // here, since no method-call lowering existed in this file at
    // all before this fix.
    std::unordered_set<std::string> known_methods;

    // Every declared forge's field types, keyed "Type::field" ->
    // declared field type string (the raw AST `field->extra`, already
    // post-monomorphize by the time lowering runs — so a Vec<int>
    // field is "Vec<int>", bracket-structured, matching var_types'
    // own convention). Populated by the same kind of pre-pass as
    // known_enums/known_methods (see collect_struct_fields in
    // lower_to_ir), so field types are resolvable regardless of
    // whether the `forge Type { ... }` declaration appears before or
    // after the code that accesses one of its fields. Needed to
    // resolve a MemberExpr receiver's type recursively — e.g.
    // `b.items.push(x)`: `b`'s type comes from var_types, then
    // `known_struct_fields["Bag::items"]` gives "Vec<int>" — see
    // resolve_receiver_type below, which is what both the Vec/Map/Set
    // dispatch and (previously-unreachable-through-a-field) real
    // impl-method calls now go through for a MemberExpr receiver.
    std::unordered_map<std::string, std::string> known_struct_fields;
    // Declared field order per forge, and the default-value expression of
    // each field that has one ("Type::field" -> the AST node of `= expr`).
    // A `spawn Type { ... }` that omits a field must initialize it from
    // its declared default (language book: forge fields carry defaults);
    // before this, every omitted field was left value-initialized, so a
    // default like `prefix: str = "> "` silently came out empty on XIL
    // (the golden suite only ever used defaults equal to the zero value).
    std::unordered_map<std::string, std::vector<std::string>> known_struct_field_order;
    std::unordered_map<std::string, const ASTNode*>           known_struct_defaults;
    // Realm the forge declaring each field default lives in
    // ("Type::field" -> "Geo" / "Geo::Inner" / ""). A default is
    // written in the forge's scope, not the spawn site's, so bare
    // names in it resolve against this realm (see the SpawnExpr
    // default lowering).
    std::unordered_map<std::string, std::string>              known_struct_default_realms;

    // Best-effort local variable type tracking: name -> declared/
    // inferred type name, populated as Alloca-backed declarations are
    // lowered (see the AtomDecl/ShadowDecl/pulse-parameter lowering
    // sites). This is what lets `obj.method(args)` resolve which
    // concrete "Type::method" to call — XIL lowering has no real type
    // checker, so this is a deliberately lightweight, best-effort
    // substitute: a linear, non-scope-aware map (matching
    // monomorphize.cpp's own var_types, and sharing its documented
    // limitation — a variable shadowed in a nested block with a
    // different type isn't modeled correctly).
    std::unordered_map<std::string, std::string> var_types;

    // Every top-level pulse's declared return type string, keyed by name.
    // `?` needs it in two places: the ENCLOSING pulse's return type (what a
    // propagated failure is rebuilt as) and, for `f()?`, the CALLEE's return
    // type (which enum the operand is, so its tag can be tested). Filled by
    // a pre-pass so it does not depend on declaration order.
    std::unordered_map<std::string, std::string> fn_ret_types;
    // Every declared pulse name, bare and realm-qualified, so an
    // unqualified call inside a realm (`make()` inside
    // `Geo::via_unqualified`) can be qualified to that realm's own
    // member when one exists.
    std::unordered_set<std::string> known_fns;
    // Realm-qualified global names (Geo::LIMIT, Physics::LIMIT):
    // a bare reference inside a realm pulse resolves to that
    // realm's own global, exactly like unqualified pulse calls.
    std::unordered_set<std::string> known_globals;
    // Declared type of every module-level global (flux/const/atom/
    // shadow/global), keyed by qualified name and by bare name
    // (first declaration wins for the bare key). Method dispatch on
    // a global receiver (`items.push(x)` where items is a flux
    // Vec) resolves through this; locals/params in var_types win.
    std::unordered_map<std::string, std::string> global_types;
    // Qualified names of the declarations that really have
    // module-level storage on every backend (sema's
    // is_global_storage rule): every flux/const/global, plus a
    // top-level atom/shadow of scalar/str type with a pure-literal
    // (or absent) initializer. global_types above is NOT this set:
    // its collecting walk also records locals, so it cannot decide
    // whether a closure capture names a global. This set can: a
    // capture that resolves here (and is not shadowed by a local,
    // parameter or outer capture) is a LIVE global reference, not
    // a snapshot capture — see lower_lambda.
    std::unordered_set<std::string> module_globals;
    // Flux globals whose initializer is not a pure literal (an
    // aggregate spawn, a call, ...): lowered into a synthesized
    // __xp_init_globals() run at main entry, in declaration order,
    // instead of being squeezed into IRGlobal::init_value (which
    // only holds a literal's text and produced invalid C++ /
    // a native hard error for aggregate flux).
    struct PendingGlobalInit {
        std::string name;       // qualified global name
        std::string type;       // declared XPhage type
        ASTNodePtr  init;
    };
    std::vector<PendingGlobalInit> pending_global_inits;
    // Every declared forge/enum name, bare and realm-qualified.
    // A type written bare inside its own realm (`spawn Bag`,
    // `flux bag: Bag`, `pulse get(b: Bag) -> Bag`) names the
    // realm sibling; lowering must qualify it, or the C++/native
    // backends look for a top-level `Bag` that does not exist
    // (the transpiler got away with it via C++ namespaces).
    std::unordered_set<std::string> known_types;
    // Qualify bare sibling type names in a type string against a
    // realm prefix ("Geo" or "Geo::Inner"): Vec<Bag> -> Vec<Geo::Bag>,
    // ref Bag -> ref Geo::Bag. Already-qualified names and names
    // that are not realm siblings pass through unchanged.
    std::string qualify_type(const std::string& t,
                             const std::string& prefix) const {
        if (prefix.empty() || t.empty()) return t;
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
            if (!qualified_already && known_types.count(prefix + "::" + w))
                out += prefix + "::" + w;
            else
                out += w;
            i = j;
        }
        return out;
    }
    // Qualify against the enclosing function's realm (innermost
    // outward, so a method Geo::Bag::sum resolves Geo siblings).
    // Inside a forge field default the forge's realm is the
    // enclosing scope instead of the spawn site's function.
    std::string qualify_type_here(const std::string& t) const {
        for (auto& prefix : realm_prefixes_here()) {
            std::string q = qualify_type(t, prefix);
            if (q != t) return q;
        }
        return t;
    }
    static std::string realm_prefix_of(const std::string& qualified) {
        size_t cc = qualified.rfind("::");
        return cc == std::string::npos ? std::string()
                                       : qualified.substr(0, cc);
    }
    // "Type::method" -> declared return type, so `atom c = obj.method(x)` can
    // track c's type exactly like `atom c = f(x)` does via fn_ret_types.
    std::unordered_map<std::string, std::string> method_ret_types;
    int propagate_counter = 0;   // unique names for `?`'s payload bindings
    // Probe-arm payload bindings: source name -> unique IR name, scoped
    // to the arm body currently being lowered (saved/restored around
    // each arm, so nested probes re-binding the same name work). Every
    // binding occurrence gets a FRESH IR name (`v__pb3`) because the XIL
    // emitter hoists exactly one declaration per name per function: two
    // probes in one function binding the same source name to different
    // payload types (Option<int>.Some(v) then Option<str>.Some(v)) used
    // to share one declaration typed by the first binding, and the
    // second arm's extraction assignment then failed to compile (or,
    // for same-width types, would silently have read the wrong value).
    std::unordered_map<std::string, std::string> binding_aliases;
    // Live-global references inside the lifted closure currently
    // being lowered: bare source name -> qualified module global
    // ("counter" -> "Geo::counter"). binding_aliases carries the
    // same mapping so every reference lowers to %Geo::counter —
    // the real global on XIL/Lysogen, never an env slot — and this
    // map is what tells a nested closure's capture analysis (and
    // declare_local's shadowing) that the alias is the global
    // itself, not a local/capture snapshot. A local declaration of
    // the same name erases the entry for its scope (declare_local
    // / pop_scope), so shadowing still captures the local.
    std::unordered_map<std::string, std::string> live_global_aliases;
    // True while lowering a forge field default at a spawn site:
    // the default was written in the forge's scope, so spawn-site
    // locals/parameters must not resolve (or be captured) inside
    // it; bare names resolve against isolated_realm (the forge's
    // realm) and then module globals, exactly as the transpiler's
    // struct-scope default initializer sees them.
    bool name_isolation = false;
    std::string isolated_realm;
    int probe_bind_counter = 0;
    // Innermost-last stack of (continue target, break target) labels for the loops
    // currently being lowered. `break` / `continue` are `goto`s to these. They used
    // to be emitted as the C++ keywords, but XIL loops are goto-based blocks, so
    // the keyword landed outside any C++ loop ("continue statement not within a
    // loop") and no early exit from a loop could be written on this backend.
    std::vector<std::pair<std::string, std::string>> loop_stack;
    // Capsule nesting while lowering (Lysogen Phase 2), and the
    // capsule depth at each enclosing loop's entry, so break /
    // continue / return / `?` emit exactly the capsule exits
    // they cross.
    int capsule_depth = 0;
    std::vector<int> loop_capsule_depths;
    void emit_capsule_exits(int to_depth, uint32_t line = 0) {
        for (int d = capsule_depth; d > to_depth; d--)
            emit(IROpcode::CapsuleExit, "", {}, "", line);
    }

    // Closures (Stage 4): lifted-lambda counter, named-pulse wrapper
    // cache ("name|fn_type" -> wrapper function name), and whether
    // `self` in the function currently being lowered is the XIL
    // method receiver POINTER (true inside an impl method) rather
    // than a captured forge VALUE (inside a lifted closure that
    // captured self). Capturing self must snapshot *self in the
    // first case and the env slot in the second.
    int closure_counter = 0;
    int local_counter = 0;
    bool self_is_ptr = false;
    std::unordered_map<std::string, std::string> pulse_value_wrappers;

    // Lexical scopes for local declarations. XIL registers are flat
    // hoisted C++ locals, so two source locals with the same name in
    // nested blocks (or a local shadowing a parameter/capture) must
    // NOT share one register: every declaration gets a unique IR
    // name (`x__v3`), references resolve through binding_aliases,
    // and leaving a block restores the outer binding/type. Without
    // this, `{ atom x = 2 }` overwrote the outer x on this backend
    // while the transpiler/LLVM kept them apart.
    struct ScopeFrame {
        struct Saved { std::string name; bool had_alias; std::string prev_alias;
                       bool had_type; std::string prev_type;
                       bool had_live; std::string prev_live; };
        std::vector<Saved> saved;
    };
    std::vector<ScopeFrame> scope_frames;

    // `vortex ... finally { ... }` cleanup blocks currently being
    // lowered, innermost last. There is no exception unwinding in
    // the IR, so the finally block is inlined on every exit path
    // that crosses it: fallthrough (in the VortexStmt lowering),
    // return, break, continue and `?` propagation (through
    // lower_finally_exits in ir_lower.cpp). Each entry snapshots
    // the name-resolution state at vortex entry, because the
    // finally block sees the enclosing scope — a copy inlined at
    // a `return` inside the try block must not resolve names to
    // try-local shadows. loop_depth / capsule_depth record what
    // the exit crosses: break/continue only run finally blocks
    // entered inside the target loop, and capsule exits interleave
    // innermost-first with finally copies.
    struct FinallyCtx {
        ASTNodePtr block; // the finally Block
        size_t loop_depth = 0;
        int capsule_depth = 0;
        std::unordered_map<std::string, std::string> var_types;
        std::unordered_map<std::string, std::string> binding_aliases;
        std::unordered_map<std::string, std::string> live_global_aliases;
        std::vector<ScopeFrame> scope_frames;
    };
    std::vector<FinallyCtx> finally_stack;

    bool ir_name_in_use(const std::string& nm) const {
        if (cur_fn) for (auto& prm : cur_fn->params) if (prm.name == nm) return true;
        for (auto& kv : binding_aliases) if (kv.second == nm) return true;
        return var_types.count(nm) > 0;
    }
    // Declare a source local: unique IR name + scoped alias/type.
    std::string declare_local(const std::string& name, const std::string& type) {
        std::string base = (!name.empty() && name[0] == '$')
                               ? "_xp" + name.substr(1) : name;
        std::string uniq;
        do { uniq = base + "__v" + std::to_string(local_counter++); }
        while (ir_name_in_use(uniq));
        if (!scope_frames.empty()) {
            auto& frame = scope_frames.back();
            bool recorded = false;
            for (auto& sv : frame.saved) if (sv.name == name) recorded = true;
            if (!recorded) {
                ScopeFrame::Saved sv; sv.name = name;
                auto ai = binding_aliases.find(name);
                sv.had_alias = ai != binding_aliases.end();
                if (sv.had_alias) sv.prev_alias = ai->second;
                auto ti = var_types.find(name);
                sv.had_type = ti != var_types.end();
                if (sv.had_type) sv.prev_type = ti->second;
                auto li = live_global_aliases.find(name);
                sv.had_live = li != live_global_aliases.end();
                if (sv.had_live) sv.prev_live = li->second;
                frame.saved.push_back(std::move(sv));
            }
        }
        // The new local shadows any live global of the same name
        // for the rest of its scope.
        live_global_aliases.erase(name);
        binding_aliases[name] = uniq;
        if (!type.empty()) var_types[name] = type;
        else var_types.erase(name);
        return uniq;
    }
    void push_scope() { scope_frames.emplace_back(); }
    void pop_scope() {
        if (scope_frames.empty()) return;
        ScopeFrame frame = std::move(scope_frames.back());
        scope_frames.pop_back();
        for (auto it = frame.saved.rbegin(); it != frame.saved.rend(); ++it) {
            if (it->had_alias) binding_aliases[it->name] = it->prev_alias;
            else binding_aliases.erase(it->name);
            if (it->had_type) var_types[it->name] = it->prev_type;
            else var_types.erase(it->name);
            if (it->had_live) live_global_aliases[it->name] = it->prev_live;
            else live_global_aliases.erase(it->name);
        }
    }

    // Realm prefixes a bare name resolves against here, innermost
    // first: the forge's realm inside a field default, otherwise
    // every enclosing prefix of the current function's qualified
    // name (Geo::Bag::sum -> Geo::Bag, Geo).
    std::vector<std::string> realm_prefixes_here() const {
        std::vector<std::string> out;
        std::string cur = name_isolation
            ? isolated_realm
            : (cur_fn ? realm_prefix_of(cur_fn->name) : std::string());
        while (!cur.empty()) {
            out.push_back(cur);
            cur = realm_prefix_of(cur);
        }
        return out;
    }
    // The qualified module global a bare `name` refers to here, or
    // "" when it is not a module global. Resolution order mirrors
    // lower_name_ref: an existing live-global alias (nested
    // closure), then a `use Realm::name` import, then the
    // enclosing realm's own global, then a top-level global.
    std::string resolve_module_global(const std::string& name) const {
        auto lit = live_global_aliases.find(name);
        if (lit != live_global_aliases.end()) return lit->second;
        if (name.find("::") != std::string::npos)
            return module_globals.count(name) ? name : std::string();
        auto uit = use_aliases.find(name);
        if (uit != use_aliases.end() && module_globals.count(uit->second))
            return uit->second;
        for (auto& prefix : realm_prefixes_here()) {
            std::string candidate = prefix + "::" + name;
            if (module_globals.count(candidate)) return candidate;
        }
        return module_globals.count(name) ? name : std::string();
    }
    // True when `name` is bound by an enclosing local, parameter,
    // probe/for binding or outer closure capture at this point —
    // i.e. a closure capturing it must snapshot THAT binding, even
    // when a module global shares the name. var_types is
    // deliberately not consulted: it leaks across functions (the
    // implicit main's locals stay in it while a pulse is lowered),
    // while binding_aliases is cleared per function and parameters
    // are the current function's own. A live-global alias is not
    // a local binding; a probe binding that shadows one (alias
    // differs from the live target) is.
    bool is_locally_bound(const std::string& name) const {
        if (name_isolation) return false;
        auto ait = binding_aliases.find(name);
        if (ait != binding_aliases.end()) {
            auto lit = live_global_aliases.find(name);
            return lit == live_global_aliases.end() ||
                   ait->second != lit->second;
        }
        if (cur_fn)
            for (auto& prm : cur_fn->params)
                if (prm.name == name) return true;
        return false;
    }

    explicit IRBuilder(const std::string& name) {
        mod.name = name;
        // cur_fn/cur_blk (and, since the AbsorbStmt fix, saved/
        // restored IRFunction* locals in lower_stmt) are raw pointers
        // into mod.functions/blocks. A std::vector reallocates on
        // push_back once capacity is exceeded, which would silently
        // invalidate every such pointer and turn "safe" code into a
        // use-after-free. Reserving generous headroom up front avoids
        // reallocation for any single-module compilation in practice;
        // this is a defensive measure that costs nothing observable
        // and removes an entire class of latent dangling-pointer bugs
        // rather than requiring every call site to be pointer-safe.
        mod.functions.reserve(4096);
    }

    std::string new_reg() { return "%r" + std::to_string(reg_cnt++); }
    std::string new_lbl(const std::string& hint) {
        return hint + "_" + std::to_string(reg_cnt++);
    }

    IRFunction& begin_function(const std::string& nm, IRType ret,
                                const std::vector<IRParam>& params,
                                bool is_async = false,
                                const std::string& ret_type_name = "") {
        // NOTE: deliberately NOT using positional aggregate init here
        // (IRFunction{nm, ret, params, {}, is_async}) — a prior bug
        // showed that adding a field to IRFunction silently shifts
        // every positional initializer's meaning. Field-by-field
        // assignment survives IRFunction layout changes safely.
        IRFunction fn;
        fn.name          = nm;
        fn.ret_type      = ret;
        fn.ret_type_name = ret_type_name;
        fn.params        = params;
        fn.is_async      = is_async;
        mod.functions.push_back(std::move(fn));
        cur_fn  = &mod.functions.back();
        cur_blk = &cur_fn->new_block("entry");
        return *cur_fn;
    }

    // Top-level statements form ONE implicit main, even when pulse
    // declarations sit between them: begin it once, then resume the
    // same function (its last block) for later statements. Without
    // this, `beam "hi"` / `pulse f() {...}` / `beam f()` lowered to
    // two functions both named main and the generated C++ did not
    // compile on the XIL backend.
    int implicit_main_idx = -1;
    void begin_implicit_main() {
        if (implicit_main_idx >= 0) {
            cur_fn  = &mod.functions[(size_t)implicit_main_idx];
            cur_blk = &cur_fn->blocks.back();
            return;
        }
        begin_function("main", IRType::I64, {}, false);
        implicit_main_idx = (int)mod.functions.size() - 1;
    }

    IRInstr& emit(IROpcode op, const std::string& dest = "",
                  std::vector<std::string> ops = {}, const std::string& extra = "",
                  uint32_t line = 0) {
        cur_blk->instrs.push_back({op, dest, IRType::Auto, std::move(ops), extra, line});
        return cur_blk->instrs.back();
    }
};

// Lowering entry points shared across the split TUs.
std::string lower_expr(const ASTNode& n, IRBuilder& b);
std::string resolve_expr_type(const ASTNode& n, IRBuilder& b);
std::string lower_fstring_expr(const std::string& raw_expr, IRBuilder& b);
std::string lower_fstring(const std::string& raw, IRBuilder& b, int line,
                          const std::string& src_file = "");
std::string lower_lambda(const ASTNode& n, IRBuilder& b);
std::string lower_pulse_value(const ASTNode& n, IRBuilder& b);
void lower_block(const ASTNode& blk, IRBuilder& b);
void lower_stmt(const ASTNode& n, IRBuilder& b);
std::string lower_name_ref(const std::string& name, IRBuilder& b);
std::string init_type_of(const ASTNode& e, const IRBuilder& b);
struct BuilderState {
    IRFunction* cur_fn;
    IRBlock* cur_blk;
    std::unordered_map<std::string, std::string> var_types;
    std::unordered_map<std::string, std::string> binding_aliases;
    std::unordered_map<std::string, std::string> live_global_aliases;
    bool name_isolation;
    std::string isolated_realm;
    std::vector<std::pair<std::string, std::string>> loop_stack;
    std::vector<IRBuilder::ScopeFrame> scope_frames;
    bool self_is_ptr;
    int capsule_depth;
    std::vector<int> loop_capsule_depths;
    std::vector<IRBuilder::FinallyCtx> finally_stack;
};

inline BuilderState save_state(IRBuilder& b) {
    return {b.cur_fn, b.cur_blk, b.var_types, b.binding_aliases,
            b.live_global_aliases, b.name_isolation, b.isolated_realm,
            b.loop_stack, b.scope_frames, b.self_is_ptr,
            b.capsule_depth, b.loop_capsule_depths, b.finally_stack};
}
inline void restore_state(IRBuilder& b, BuilderState&& st) {
    b.cur_fn = st.cur_fn;
    b.cur_blk = st.cur_blk;
    b.var_types = std::move(st.var_types);
    b.binding_aliases = std::move(st.binding_aliases);
    b.live_global_aliases = std::move(st.live_global_aliases);
    b.name_isolation = st.name_isolation;
    b.isolated_realm = std::move(st.isolated_realm);
    b.loop_stack = std::move(st.loop_stack);
    b.scope_frames = std::move(st.scope_frames);
    b.self_is_ptr = st.self_is_ptr;
    b.capsule_depth = st.capsule_depth;
    b.loop_capsule_depths = std::move(st.loop_capsule_depths);
    b.finally_stack = std::move(st.finally_stack);
}

inline std::string fresh_closure_name(IRBuilder& b, const char* base) {
    for (;;) {
        std::string nm = std::string(base) + "_" +
                         std::to_string(b.closure_counter++);
        bool taken = b.fn_ret_types.count(nm) > 0;
        for (auto& fn : b.mod.functions) if (fn.name == nm) taken = true;
        if (!taken) return nm;
    }
}


void eliminate_proven_bounds_checks(IRModule& mod);

} // namespace detail
} // namespace xphage::middle
