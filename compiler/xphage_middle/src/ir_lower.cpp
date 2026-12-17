// ============================================================
// xphage_middle — IR Lowering
// Walks Phase 1-3 AST, emits XPIR instructions
// AeonCoreX Lab
// ============================================================
#include "../include/ir_lower.hpp"
#include <xphage/enum_shape.hpp>
#include <xphage/fn_type.hpp>
#include "xphage/version.hpp"
#include "../../xphage_lexer/include/lexer.hpp"
#include "../../xphage_parse/include/parser.hpp"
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

// ── Type conversion ───────────────────────────────────────────
static IRType map_type(const std::string& xp) {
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
static std::string preserved_type_name(IRType t, const std::string& xp) {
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
static std::string infer_literal_type(const ASTNode& n) {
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

// ── Expression lowering ───────────────────────────────────────

static std::string lower_expr(const ASTNode& n, IRBuilder& b);

// Best-effort resolution of an arbitrary expression node's XPhage-
// level type string (e.g. "Vec<int>", "Counter", "pulse(int) -> int")
// — used to resolve a CallExpr's receiver/callee type for method
// dispatch and closure calls, without lowering the expression first.
// Returns "" when the type can't be determined; callers must treat
// that as "unknown, fall through to generic handling" rather than
// guessing. (Sema has already type-checked the program; this is
// only about picking the right lowering shape.)
static std::string resolve_expr_type(const ASTNode& n, IRBuilder& b) {
    switch (n.kind) {
        case NodeKind::IntLit:    return "int";
        case NodeKind::FloatLit:  return "float";
        case NodeKind::BoolLit:   return "bool";
        case NodeKind::CharLit:   return "char";
        case NodeKind::StringLit:
        case NodeKind::FStringLit: return "str";
        case NodeKind::LambdaExpr: {
            auto it = n.attrs.find("fn_type");
            return it != n.attrs.end() ? it->second : std::string();
        }
        case NodeKind::Identifier: {
            auto pv = n.attrs.find("pulse_value");
            if (pv != n.attrs.end()) return pv->second;
            // Inside a forge field default, spawn-site locals do
            // not exist: a bare name is the forge-realm/module
            // global, whatever var_types still holds.
            if (b.name_isolation) {
                std::string q = b.resolve_module_global(n.value);
                if (!q.empty()) {
                    auto git = b.global_types.find(q);
                    if (git != b.global_types.end()) return git->second;
                }
            }
            auto vit = b.var_types.find(n.value);
            if (vit != b.var_types.end()) return vit->second;
            // A bare global inside a realm pulse is that realm's
            // member (Geo::items vs Physics::items may differ).
            for (auto& prefix : b.realm_prefixes_here()) {
                auto git = b.global_types.find(prefix + "::" + n.value);
                if (git != b.global_types.end()) return git->second;
            }
            auto git = b.global_types.find(n.value);
            return git != b.global_types.end() ? git->second : std::string();
        }
        case NodeKind::PathExpr: {
            auto pv = n.attrs.find("pulse_value");
            if (pv != n.attrs.end()) return pv->second;
            auto git = b.global_types.find(n.value);
            return git != b.global_types.end() ? git->second : std::string();
        }
        case NodeKind::SpawnExpr:
            return b.qualify_type_here(n.value);
        case NodeKind::CastExpr:
            return fntype::strip_qualifiers(n.extra);
        case NodeKind::MemberExpr: {
            if (n.children.empty() || !n.children[0]) return "";
            std::string obj_type = fntype::strip_qualifiers(
                resolve_expr_type(*n.children[0], b));
            if (obj_type.empty()) return "";
            // Tuple positional access: point.0
            bool is_index = !n.value.empty() &&
                std::all_of(n.value.begin(), n.value.end(),
                            [](unsigned char c){ return std::isdigit(c); });
            if (is_index && obj_type.size() >= 2 &&
                obj_type.front() == '(' && obj_type.back() == ')') {
                auto elems = fntype::split_top_level(
                    obj_type.substr(1, obj_type.size() - 2));
                size_t idx = (size_t)std::stoul(n.value);
                return idx < elems.size() ? elems[idx] : std::string();
            }
            if (obj_type.find('<') != std::string::npos) return "";
            auto fit = b.known_struct_fields.find(obj_type + "::" + n.value);
            return fit != b.known_struct_fields.end()
                       ? fntype::strip_qualifiers(fit->second) : std::string();
        }
        case NodeKind::IndexExpr: {
            if (n.children.empty() || !n.children[0]) return "";
            std::string obj_type = fntype::strip_qualifiers(
                resolve_expr_type(*n.children[0], b));
            if (obj_type.compare(0, 4, "Vec<") == 0 && obj_type.back() == '>') {
                auto args = fntype::split_top_level(
                    obj_type.substr(4, obj_type.size() - 5));
                if (args.size() == 1) return args[0];
            }
            return "";
        }
        case NodeKind::TupleExpr: {
            std::string out = "(";
            for (size_t i = 0; i < n.children.size(); i++) {
                if (!n.children[i]) return "";
                std::string et = resolve_expr_type(*n.children[i], b);
                if (et.empty()) return "";
                if (i) out += ", ";
                out += et;
            }
            return out + ")";
        }
        case NodeKind::PropagateExpr: {
            if (n.children.empty() || !n.children[0]) return "";
            std::string en = resolve_expr_type(*n.children[0], b);
            auto eit = b.known_enums.find(en);
            if (eit == b.known_enums.end()) return "";
            for (auto& v : eit->second->children) {
                if (v && v->kind == NodeKind::EnumVariant &&
                    (v->value == "Ok" || v->value == "Some") &&
                    v->children.size() == 1 && v->children[0])
                    return v->children[0]->extra;
            }
            return "";
        }
        case NodeKind::BinaryOp: {
            const std::string& op = n.value;
            if (op == "==" || op == "!=" || op == "<" || op == ">" ||
                op == "<=" || op == ">=" || op == "&&" || op == "||" ||
                op == "and" || op == "or") return "bool";
            if (n.children.size() >= 2 && n.children[0] && n.children[1]) {
                std::string l = resolve_expr_type(*n.children[0], b);
                std::string r = resolve_expr_type(*n.children[1], b);
                if (l == "str" || r == "str") return "str";
                if (!l.empty()) return l;
                return r;
            }
            return "";
        }
        case NodeKind::UnaryOp: {
            if (n.value == "!" || n.value == "not") return "bool";
            if (!n.children.empty() && n.children[0]) {
                std::string inner = resolve_expr_type(*n.children[0], b);
                if (n.value == "&")
                    return inner.empty() ? std::string() : "*mut " + inner;
                if (n.value == "*") {
                    if (inner.compare(0, 5, "*mut ") == 0) return inner.substr(5);
                    if (inner.compare(0, 7, "*const ") == 0) return inner.substr(7);
                    return "";
                }
                return inner;
            }
            return "";
        }
        case NodeKind::CallExpr: {
            if (n.children.empty() || !n.children[0]) return "";
            const ASTNode& callee = *n.children[0];
            // Call through a closure value: the callee's function
            // type gives the result type.
            {
                std::vector<std::string> ps; std::string r;
                if (fntype::split_fn_type(resolve_expr_type(callee, b), ps, r))
                    return r;
            }
            if (callee.kind == NodeKind::Identifier) {
                const std::string& cn = callee.value;
                if (cn == "xp_str_len" || cn == "xp_str_char_len_at") return "int";
                if (cn == "xp_str_slice") return "str";
                // Unqualified call inside a realm: that realm's
                // own member's return type wins over a same-named
                // member of another realm (bare key is last-wins).
                for (auto& prefix : b.realm_prefixes_here()) {
                    auto qit = b.fn_ret_types.find(prefix + "::" + cn);
                    if (qit != b.fn_ret_types.end()) return qit->second;
                }
                auto it = b.fn_ret_types.find(cn);
                if (it != b.fn_ret_types.end()) return it->second;
                auto uit = b.use_aliases.find(cn);
                if (uit != b.use_aliases.end()) {
                    auto it2 = b.fn_ret_types.find(uit->second);
                    if (it2 != b.fn_ret_types.end()) return it2->second;
                }
                return "";
            }
            if (callee.kind == NodeKind::PathExpr) {
                auto it = b.fn_ret_types.find(callee.value);
                return it != b.fn_ret_types.end() ? it->second : std::string();
            }
            if (callee.kind == NodeKind::MemberExpr &&
                !callee.children.empty() && callee.children[0]) {
                // Enum variant construction: Enum.Variant(...)
                if (callee.children[0]->kind == NodeKind::Identifier &&
                    b.known_enums.count(callee.children[0]->value))
                    return callee.children[0]->value;
                std::string ot = fntype::strip_qualifiers(
                    resolve_expr_type(*callee.children[0], b));
                if (ot.empty()) return "";
                auto mit = b.method_ret_types.find(ot + "::" + callee.value);
                if (mit != b.method_ret_types.end()) return mit->second;
                // Builtin collection method result.
                const std::string& method = callee.value;
                auto coll_args = [&]() {
                    size_t lt = ot.find('<');
                    if (lt == std::string::npos || ot.back() != '>')
                        return std::vector<std::string>{};
                    return fntype::split_top_level(
                        ot.substr(lt + 1, ot.size() - lt - 2));
                };
                auto args = coll_args();
                if (ot.compare(0, 4, "Vec<") == 0 && args.size() == 1) {
                    if (method == "get" || method == "at" || method == "pop" ||
                        method == "remove_at" || method == "set") return args[0];
                    if (method == "len" || method == "size") return "int";
                    if (method == "is_empty") return "bool";
                } else if (ot.compare(0, 4, "Map<") == 0 && args.size() == 2) {
                    if (method == "get" || method == "get_or" || method == "set")
                        return args[1];
                    if (method == "has" || method == "is_empty") return "bool";
                    if (method == "len" || method == "size" || method == "remove")
                        return "int";
                    if (method == "keys")   return "Vec<" + args[0] + ">";
                    if (method == "values") return "Vec<" + args[1] + ">";
                } else if (ot.compare(0, 4, "Set<") == 0 && args.size() == 1) {
                    if (method == "add" || method == "has" || method == "is_empty")
                        return "bool";
                    if (method == "len" || method == "size" || method == "remove")
                        return "int";
                    if (method == "to_vec") return "Vec<" + args[0] + ">";
                }
                return "";
            }
            return "";
        }
        default:
            return "";
    }
}

// Parse and lower a single f-string interpolation segment's raw
// source text (the content between `{` and `}`, already extracted
// from the surrounding literal text by lower_fstring below) into an
// IR value reference, by feeding it through the real Lexer + Parser
// exactly the way the AST transpiler's lex_and_emit_fstr_expr does.
// This is what makes `f"result={a+b}"` lower a genuine BinaryOp
// rather than treating the whole "a+b" as an opaque, unparsed blob.
static std::string lower_fstring_expr(const std::string& raw_expr, IRBuilder& b) {
    std::string e = raw_expr;
    while (!e.empty() && (e.front() == ' ' || e.front() == '\t')) e.erase(0, 1);
    while (!e.empty() && (e.back()  == ' ' || e.back()  == '\t')) e.pop_back();
    if (e.empty()) return "std::string(\"\")";

    xphage::lexer::Lexer lex(e, "<fstring>");
    auto tokens = lex.tokenize();
    if (lex.has_errors()) return "std::string(\"\")"; // best-effort: drop unparseable segment rather than emit invalid C++

    xphage::parse::Parser parser(tokens, "<fstring>");
    ASTNodePtr node = parser.parse_single_expression();
    if (parser.has_errors() || !node) return "std::string(\"\")";

    return lower_expr(*node, b);
}

// Split an f-string's raw source (literal text interleaved with
// {expr} interpolations, brace-depth aware so nested braces inside
// an interpolated expression — e.g. f"{ {1,2,3}.size() }" — don't
// terminate the segment early) and lower it to a single IR string
// value by chaining literal segments and lowered sub-expressions with
// string-concatenation Add instructions.
static std::string lower_fstring(const std::string& raw, IRBuilder& b, int line,
                                 const std::vector<ASTNodePtr>* parts = nullptr) {
    size_t part_k = 0;
    std::string result;      // accumulated as we go: either empty (nothing emitted
                              // yet) or a "%regN"-style IR value reference
    bool have_result = false;
    std::string cur;         // literal text accumulator
    std::string expr_buf;
    bool in_expr = false;
    int brace_depth = 0;

    auto flush_literal = [&]() {
        if (cur.empty()) return;
        // std::string(...), not a bare quoted literal — see the
        // StringLit case above for why (bare char-array literals
        // don't support every operation a genuine std::string value
        // does, e.g. .c_str() when this literal is later used
        // standalone as an extern "C" call argument).
        std::string lit = xp_cpp_string_literal(cur);
        if (!have_result) { result = lit; have_result = true; }
        else {
            std::string r = b.new_reg();
            b.emit(IROpcode::Add, r, {result, lit}, "+", line);
            result = r; 
        }
        cur.clear();
    };
    auto flush_expr = [&](const std::string& expr_src) {
        // pre-parsed interpolation (parser's attach_fstring_parts) when present
        std::string val = (parts && part_k < parts->size() && (*parts)[part_k])
                              ? lower_expr(*(*parts)[part_k], b)
                              : lower_fstring_expr(expr_src, b);
        part_k++;
        // Route the interpolated value through xp_to_string so
        // numeric/bool/struct values concatenate correctly instead of
        // relying on operator+ overload resolution across mismatched
        // types (e.g. std::string + long long doesn't compile at all).
        std::string r = b.new_reg();
        b.emit(IROpcode::Call, r, {val}, "xp_to_string", line);
        if (!have_result) { result = r; have_result = true; }
        else {
            std::string r2 = b.new_reg();
            b.emit(IROpcode::Add, r2, {result, r}, "+", line);
            result = r2;
        }
    };

    for (size_t i = 0; i < raw.size(); i++) {
        if (!in_expr) {
            if (raw[i] == '{') {
                flush_literal();
                in_expr = true;
                brace_depth = 1;
            } else {
                cur += raw[i];
            }
        } else {
            if (raw[i] == '{') {
                brace_depth++;
                expr_buf += raw[i];
            } else if (raw[i] == '}') {
                brace_depth--;
                if (brace_depth == 0) {
                    flush_expr(expr_buf);
                    expr_buf.clear();
                    in_expr = false;
                } else {
                    expr_buf += raw[i];
                }
            } else {
                expr_buf += raw[i];
            }
        }
    }
    if (in_expr && !expr_buf.empty()) flush_expr(expr_buf);
    flush_literal();

    if (!have_result) return "std::string(\"\")";
    return result;
}

static std::string lower_lambda(const ASTNode& n, IRBuilder& b);
static std::string lower_pulse_value(const ASTNode& n, IRBuilder& b);
static void lower_block(const ASTNode& blk, IRBuilder& b);

// Reference to a source name in the current function: a scoped local
// / probe binding / capture resolves through binding_aliases first
// (a local shadows an imported pulse of the same name), then a
// `use Realm::name` alias, then the plain name (parameter, global).
static std::string lower_name_ref(const std::string& name, IRBuilder& b) {
    // Forge field default: spawn-site locals/parameters do not
    // exist here; a bare name is the forge-realm/module global
    // (or a `use` import), never the spawn site's binding.
    if (b.name_isolation) {
        std::string q = b.resolve_module_global(name);
        if (!q.empty()) return "%" + q;
        auto uit = b.use_aliases.find(name);
        if (uit != b.use_aliases.end()) return "%" + uit->second;
        for (auto& prefix : b.realm_prefixes_here()) {
            std::string candidate = prefix + "::" + name;
            if (b.known_globals.count(candidate))
                return "%" + candidate;
        }
        return "%" + name;
    }
    auto bit = b.binding_aliases.find(name);
    if (bit != b.binding_aliases.end()) return "%" + bit->second;
    auto uit = b.use_aliases.find(name);
    if (uit != b.use_aliases.end()) return "%" + uit->second;
    // Bare global reference inside a realm pulse/method resolves
    // to that realm's own const/flux/atom (Geo::LIMIT), not the
    // first same-named global in another realm. A parameter/local
    // of the same name shadows it (is_locally_bound tracks those;
    // var_types alone leaks across functions).
    if (name.find("::") == std::string::npos &&
        !b.is_locally_bound(name)) {
        for (auto& prefix : b.realm_prefixes_here()) {
            std::string candidate = prefix + "::" + name;
            if (b.known_globals.count(candidate) ||
                b.module_globals.count(candidate))
                return "%" + candidate;
        }
    }
    return "%" + name;
}

// Qualify a bare enum name with the enclosing pulse's realm
// (`Shape` inside `Geometry::area` -> `Geometry::Shape`) when
// that realm declares it: IR enum declarations carry the
// qualified name, so probe/spawn extras must too, and two
// realms may declare same-named enums.
static std::string qualify_enum_name(const std::string& en, IRBuilder& b) {
    if (en.find("::") != std::string::npos) return en;
    for (auto& prefix : b.realm_prefixes_here()) {
        std::string candidate = prefix + "::" + en;
        if (b.known_enums.count(candidate)) return candidate;
    }
    return en;
}

static std::string lower_expr(const ASTNode& n, IRBuilder& b);

// True when `n` is the implicit method receiver itself: inside an
// impl method `self` is a genuine pointer parameter (IRType::Ptr),
// while the source language treats bare `self` as the receiver
// VALUE (return self, shadow c = self, take(self)). A local that
// shadows the name `self` is an ordinary binding, not the receiver.
static bool is_receiver_self(const ASTNode& n, IRBuilder& b) {
    return n.kind == NodeKind::Identifier && n.value == "self" &&
           b.self_is_ptr && !b.name_isolation &&
           !b.binding_aliases.count("self");
}

// Lower a node that is used as a PLACE base (field access, method
// receiver, GEPAddr base): the receiver stays the pointer register
// so field provenance (self->field) and mutation reach the real
// object. Every other node lowers as a value.
static std::string lower_place_base(const ASTNode& n, IRBuilder& b) {
    if (is_receiver_self(n, b)) return "%self";
    return lower_expr(n, b);
}

static std::string lower_expr(const ASTNode& n, IRBuilder& b) {
    switch (n.kind) {
        case NodeKind::IntLit:
        case NodeKind::FloatLit: {
            // typed (sized) literal: `<value>@<type>`, rendered by the emitter
            auto t = n.attrs.find("ty");
            return t != n.attrs.end() ? n.value + "@" + t->second : n.value;
        }
        case NodeKind::CharLit:
            return n.value + "@char";
        case NodeKind::BoolLit:
            return n.value;
        case NodeKind::StringLit:
            // Emitted as std::string("...") rather than a bare quoted
            // literal (which the same C++ generation, if pasted
            // directly, would produce as `const char[N]`/`const
            // char*` — not std::string). Bare char-array literals
            // don't have a `.c_str()` method, don't support operator+
            // with another std::string on the left in every overload
            // resolution context, and don't match the std::string
            // type this IR's inference treats every string value as.
            // Concretely, this was breaking any string literal passed
            // as an argument to an extern "C" function (`native_greet
            // ("Nahid")` lowered to a bare `"Nahid"` operand, then the
            // extern-call .c_str()-wrapping logic tried to call
            // .c_str() on a const char[6], which doesn't compile).
            // Matches the AST transpiler's identical convention (see
            // its StringLit case: `"std::string(\"" + escape + "\")"`).
            return xp_cpp_string_literal(n.value);
        case NodeKind::FStringLit: {
            // Re-lex + re-parse each {expr} interpolation segment into
            // a real sub-expression and lower it through the normal
            // IR expression path, concatenating literal text segments
            // and lowered sub-expressions with string-concat Add
            // instructions. Previously this just forwarded the raw,
            // unparsed f-string source text as a single opaque Call
            // operand — which meant "calc={result}" was emitted
            // *verbatim* into the generated C++ as
            // `xp_fstring_format(calc={result})`, which isn't even
            // syntactically valid C++, let alone functionally correct.
            return lower_fstring(n.value, b, n.span.line, &n.children);
        }
        case NodeKind::NullLit:
            return "null";
        case NodeKind::Identifier: {
            // A named pulse used as a closure value (sema annotated
            // it): materialise the wrapper closure.
            if (n.attrs.count("pulse_value")) return lower_pulse_value(n, b);
            // Bare `self` as a value: load the receiver. Without
            // this, `return self` / `shadow c = self` handed the
            // backends the receiver POINTER where the forge value
            // belongs (XIL generated `Counter c = self;` and did
            // not compile). Place contexts (self.field,
            // self.method(), self = ...) keep the pointer via
            // lower_place_base / the assignment path. No pointee
            // type tag: like the closure-capture snapshot, the
            // native backend reads an untagged load of an
            // aggregate operand as the aggregate word itself.
            if (is_receiver_self(n, b)) {
                std::string r = b.new_reg();
                b.emit(IROpcode::Load, r, {"%self"}, "", n.span.line);
                return r;
            }
            return lower_name_ref(n.value, b);
        }
        case NodeKind::PropagateExpr: {
            // `expr?` — unwrap the success value, or RETURN the failure from
            // the enclosing pulse at once. Built entirely from existing
            // pieces: EnumMatch (tag test + payload binding), BrCond, Spawn
            // (variant construction) and Ret.
            //
            //     %subj = <operand>
            //     %c    = EnumMatch %subj, <errbind>, Op.Err      ; failure?
            //     BrCond %c -> q_fail, q_ok
            //   q_fail:  %e = Spawn Ret::Err(%errbind) ; Ret %e
            //   q_ok:    EnumMatch %subj, <valbind>, Op.Ok        ; bind payload
            //            (value of the whole expression is %valbind)
            //
            // The failure is rebuilt in the FUNCTION's return type, so the
            // error payload is carried through unchanged.
            if (n.children.empty() || !n.children[0]) return "%<lowering-error>";
            std::string subj = lower_expr(*n.children[0], b);

            // enum type of the enclosing pulse's return value
            std::string fn_enum;
            if (b.cur_fn) {
                auto fr = b.fn_ret_types.find(b.cur_fn->name);
                fn_enum = fr != b.fn_ret_types.end() ? fr->second : b.cur_fn->ret_type_name;
            }
            auto fe = b.known_enums.find(fn_enum);
            if (fe == b.known_enums.end() || enum_try_kind(*fe->second) == 0) {
                throw std::runtime_error("`?` used in a pulse whose return type `" + fn_enum +
                                         "` is not a Result-like or Option-like enum");
            }
            const int kind = enum_try_kind(*fe->second);

            // enum type of the OPERAND: a call to a known pulse, or a
            // variable whose type was tracked; otherwise assume it is the
            // same enum as the function returns (a C++ compile error, not a
            // silent miscompile, when that guess is wrong).
            std::string op_enum;
            const ASTNode& operand = *n.children[0];
            if (operand.kind == NodeKind::CallExpr && !operand.children.empty() && operand.children[0] &&
                operand.children[0]->kind == NodeKind::Identifier) {
                auto cr = b.fn_ret_types.find(operand.children[0]->value);
                if (cr != b.fn_ret_types.end()) op_enum = cr->second;
            } else if (operand.kind == NodeKind::Identifier) {
                auto vt = b.var_types.find(operand.value);
                if (vt != b.var_types.end()) op_enum = vt->second;
            }
            if (!b.known_enums.count(op_enum)) op_enum = fn_enum;

            const std::string fail_variant = kind == 1 ? "Err" : "None";
            const std::string succ_variant = kind == 1 ? "Ok"  : "Some";
            const std::string uid          = std::to_string(b.propagate_counter++);
            const std::string errbind      = kind == 1 ? "_q_err" + uid : "";
            const std::string valbind      = "_q_val" + uid;

            std::string lbl_fail = b.new_lbl("q_fail");
            std::string lbl_ok   = b.new_lbl("q_ok");
            std::string cond = b.new_reg();
            b.emit(IROpcode::EnumMatch, cond, {subj, errbind, "0"}, op_enum + "." + fail_variant, n.span.line);
            b.emit(IROpcode::BrCond, "", {cond, lbl_fail, lbl_ok}, "", n.span.line);

            b.cur_blk = &b.cur_fn->new_block(lbl_fail);
            std::string fail_val = b.new_reg();
            if (kind == 1) b.emit(IROpcode::Spawn, fail_val, {"%" + errbind}, fn_enum + "::" + fail_variant, n.span.line);
            else           b.emit(IROpcode::Spawn, fail_val, {},              fn_enum + "::" + fail_variant, n.span.line);
            b.emit_capsule_exits(0, n.span.line);
            b.emit(IROpcode::Ret, "", {fail_val}, "", n.span.line);

            b.cur_blk = &b.cur_fn->new_block(lbl_ok);
            std::string ok_cond = b.new_reg();
            b.emit(IROpcode::EnumMatch, ok_cond, {subj, valbind, "0"}, op_enum + "." + succ_variant, n.span.line);
            return "%" + valbind;
        }

        case NodeKind::PathExpr: {
            // Realm::pulse / Type::assoc_fn used as a closure value.
            if (n.attrs.count("pulse_value")) return lower_pulse_value(n, b);
            // Realm::Enum::Variant fieldless construction.
            {
                size_t cc = n.value.rfind("::");
                if (cc != std::string::npos &&
                    b.known_enums.count(n.value.substr(0, cc))) {
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Spawn, r, {}, n.value, n.span.line);
                    return r;
                }
            }
            // Realm::path (e.g. "Geometry::length_sq", "App::rank")
            // uses the same "%"-prefixed value-reference convention
            // as a plain Identifier; the qualified name itself was
            // already assembled by the parser.
            return "%" + n.value;
        }
        case NodeKind::BinaryOp: {
            if (n.children.size() < 2) return "%<lowering-error>";
            // `a && b` / `a || b` short-circuit: the right operand is lowered
            // into its OWN block, reached only when the left one does not
            // already decide the result. IR registers are hoisted mutable
            // locals here (see the EnumMatch emission), so the result
            // register is assigned from the left operand first and then
            // overwritten from the right operand inside that block.
            // Previously both operands were lowered up front and combined
            // with a single And/Or, so `flag && risky()` ran risky() — and
            // any `?` inside it returned early — even when flag was false.
            {
                const std::string& lop = n.value;
                const bool is_and = (lop == "&&" || lop == "and");
                const bool is_or  = (lop == "||" || lop == "or");
                if ((is_and || is_or) && b.cur_fn) {
                    std::string Lv = lower_expr(*n.children[0], b);
                    std::string res = b.new_reg();
                    b.emit(IROpcode::And, res, {Lv, "true"}, "&&", n.span.line);   // res = Lv (as bool)
                    std::string lbl_rhs = b.new_lbl(is_and ? "and_rhs" : "or_rhs");
                    std::string lbl_end = b.new_lbl(is_and ? "and_end" : "or_end");
                    if (is_and) b.emit(IROpcode::BrCond, "", {res, lbl_rhs, lbl_end}, "", n.span.line);
                    else        b.emit(IROpcode::BrCond, "", {res, lbl_end, lbl_rhs}, "", n.span.line);
                    b.cur_blk = &b.cur_fn->new_block(lbl_rhs);
                    std::string Rv = lower_expr(*n.children[1], b);
                    b.emit(IROpcode::And, res, {Rv, "true"}, "&&", n.span.line);   // res = Rv (as bool)
                    b.emit(IROpcode::Br, "", {lbl_end});
                    b.cur_blk = &b.cur_fn->new_block(lbl_end);
                    return res;
                }
            }
            std::string L = lower_expr(*n.children[0], b);
            std::string R = lower_expr(*n.children[1], b);
            std::string r = b.new_reg();
            IROpcode op = IROpcode::Add;
            const std::string& opv = n.value;
            if (opv == "+")  op = IROpcode::Add;
            else if (opv == "-")  op = IROpcode::Sub;
            else if (opv == "*")  op = IROpcode::Mul;
            else if (opv == "/")  op = IROpcode::Div;
            else if (opv == "%")  op = IROpcode::Mod;
            else if (opv == "==") op = IROpcode::Eq;
            else if (opv == "!=") op = IROpcode::Ne;
            else if (opv == "<")  op = IROpcode::Lt;
            else if (opv == "<=") op = IROpcode::Le;
            else if (opv == ">")  op = IROpcode::Gt;
            else if (opv == ">=") op = IROpcode::Ge;
            else if (opv == "&&" || opv == "and") op = IROpcode::And;
            else if (opv == "||" || opv == "or")  op = IROpcode::Or;
            b.emit(op, r, {L, R}, opv, n.span.line);
            {
                // sized operands: the instruction computes (and wraps) in that type
                auto ot = n.attrs.find("opty");
                if (ot != n.attrs.end() && (op == IROpcode::Add || op == IROpcode::Sub || op == IROpcode::Mul ||
                                            op == IROpcode::Div || op == IROpcode::Mod))
                    b.cur_blk->instrs.back().ty = ot->second;
            }
            return r;
        }

        case NodeKind::UnaryOp: {
            if (n.children.empty()) return "%<lowering-error>";
            if (n.value == "&") {
                // Address-of a plain variable (sema enforces the
                // shape): the variable's own register, addressed.
                std::string V = lower_expr(*n.children[0], b);
                std::string r = b.new_reg();
                b.emit(IROpcode::AddrOf, r, {V}, "", n.span.line);
                return r;
            }
            if (n.value == "*") {
                // Dereference a raw pointer: a plain load, tagged
                // with the pointee type so emitters can type the
                // destination register.
                std::string V = lower_expr(*n.children[0], b);
                std::string r = b.new_reg();
                b.emit(IROpcode::Load, r, {V}, "", n.span.line);
                std::string src = fntype::strip_qualifiers(
                    resolve_expr_type(*n.children[0], b));
                if (src.compare(0, 5, "*mut ") == 0)
                    b.cur_blk->instrs.back().ty = src.substr(5);
                else if (src.compare(0, 7, "*const ") == 0)
                    b.cur_blk->instrs.back().ty = src.substr(7);
                return r;
            }
            std::string V = lower_expr(*n.children[0], b);
            std::string r = b.new_reg();
            // Every unary operator (!, -, ~) was previously lowered
            // to IROpcode::Not unconditionally — n.value (the actual
            // operator, "!" / "-" / "~") was captured in extra but
            // never consulted, so `-5.0` silently became logical-NOT
            // of 5.0 instead of numeric negation (`!(5.0)` in the
            // generated C++, which evaluates to `false`/0 — this is
            // what broke `abs(-5.0)` when the math stdlib was first
            // exercised through XIL). There's no dedicated IR opcode
            // for negation or bitwise-not, so:
            //   - "-" lowers to Sub with a literal "0" left operand
            //     (0 - x), which is exact for both integer and
            //     floating-point negation.
            //   - "~" reuses IROpcode::Not, but tagged via `extra`
            //     ("bitwise") so the C++ emitter can tell it apart
            //     from "!" and emit the bitwise operator (~) instead
            //     of the logical one (!).
            //   - "!" (the common/original case) is unchanged.
            if (n.value == "-") {
                bool float_operand = false;
                auto tit = n.attrs.find("ty");
                if (tit != n.attrs.end() &&
                    (tit->second == "float" || tit->second == "f32" || tit->second == "double"))
                    float_operand = true;
                {
                    std::string ct = resolve_expr_type(*n.children[0], b);
                    if (ct == "float" || ct == "f32" || ct == "double")
                        float_operand = true;
                }
                if (!V.empty() && V[0] == '%') {
                    auto vit = b.var_types.find(V.substr(1));
                    if (vit != b.var_types.end() &&
                        (vit->second == "float" || vit->second == "f32" || vit->second == "double"))
                        float_operand = true;
                } else if (V.find('.') != std::string::npos ||
                           V.find("@f32") != std::string::npos) {
                    float_operand = true;
                }
                if (float_operand)
                    b.emit(IROpcode::Mul, r, {"-1.0", V}, "*", n.span.line);
                else
                    b.emit(IROpcode::Sub, r, {"0", V}, "-", n.span.line);
            } else if (n.value == "~") {
                b.emit(IROpcode::Not, r, {V}, "bitwise", n.span.line);
            } else {
                b.emit(IROpcode::Not, r, {V}, n.value, n.span.line);
            }
            {
                auto t = n.attrs.find("ty");
                if (t != n.attrs.end() && (n.value == "-" || n.value == "~"))
                    b.cur_blk->instrs.back().ty = t->second;
            }
            return r;
        }

        case NodeKind::CallExpr: {
            if (n.children.empty()) return "%<lowering-error>";
            // `EnumName.Variant(args...)` (a data-carrying variant
            // construction, e.g. `Status.Error("msg")`) — the callee
            // is a MemberExpr whose own left side is a bare
            // Identifier matching a known enum name. Intercepted here
            // (before the generic callee-lowering path below) rather
            // than left to fall through MemberExpr's own enum check,
            // since MemberExpr alone can't tell "Status.Error" (used
            // here as a call target) apart from "Status.Ok" (a
            // complete, no-payload construction) — only CallExpr
            // knows whether a "(" followed, which is exactly the
            // difference between "construct with these arguments" and
            // "construct with no arguments".
            if (n.children[0]->kind == NodeKind::MemberExpr &&
                !n.children[0]->children.empty() &&
                (n.children[0]->children[0]->kind == NodeKind::Identifier ||
                 n.children[0]->children[0]->kind == NodeKind::PathExpr)) {
                auto eit = b.known_enums.find(n.children[0]->children[0]->value);
                if (eit != b.known_enums.end()) {
                    std::vector<std::string> args;
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Spawn, r, args,
                           qualify_enum_name(n.children[0]->children[0]->value, b) + "::" + n.children[0]->value,
                           n.span.line);
                    return r;
                }
            }
            // Realm::Enum::Variant(args...) path construction.
            if (n.children[0]->kind == NodeKind::PathExpr) {
                size_t cc = n.children[0]->value.rfind("::");
                if (cc != std::string::npos &&
                    b.known_enums.count(n.children[0]->value.substr(0, cc))) {
                    std::vector<std::string> args;
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Spawn, r, args, n.children[0]->value,
                           n.span.line);
                    return r;
                }
            }
            // obj.method(args...) — a real method call, distinguished
            // from ordinary field access by whether the resolved
            // "Type::method" name is a known impl method (see
            // IRBuilder::known_methods/var_types). This was
            // previously entirely unhandled: MemberExpr's generic
            // fallthrough lowered `obj.method` to a plain GEP field
            // access, which was then "called" as if it were a
            // function pointer — meaningless, and simply never worked
            // for any impl method call on this backend before this
            // fix (confirmed by testing a plain, non-generic
            // `impl Counter { increment(self) -> int {...} }` through
            // --backend=xil, which failed the same way). Lowered to
            // an ordinary Call against the mangled "Type::method"
            // function (matching how ImplDecl itself names the
            // function it lowers each method to), with the object's
            // address prepended as the first argument — implicit self
            // is a real pointer parameter in this backend's
            // lowering (unlike the AST transpiler's reference-based
            // `auto& self = *this`), so &obj is what the method
            // signature actually expects.
            if (n.children[0]->kind == NodeKind::MemberExpr &&
                !n.children[0]->children.empty()) {
                auto& obj_node = n.children[0]->children[0];
                std::string method_name = n.children[0]->value;
                // resolve_expr_type recurses through MemberExpr chains
                // (obj.field.method()), not just a bare Identifier or
                // inline SpawnExpr — this is what makes a real impl
                // method or a Vec/Map/Set method reachable through a
                // struct field (e.g. `b.items.push(x)`, or a genuine
                // `h.c.increment()` impl-method call), which previously
                // fell through to meaningless field-access-then-call
                // lowering on both fronts (confirmed by testing both
                // shapes independently before this fix).
                std::string obj_type = resolve_expr_type(*obj_node, b);
                if (!obj_type.empty() &&
                    b.known_methods.count(obj_type + "::" + method_name)) {
                    std::string obj_ptr;
                    if (obj_node->kind == NodeKind::MemberExpr &&
                        !obj_node->children.empty() && obj_node->children[0]) {
                        // obj_node itself is a field access (e.g. `c`
                        // in `h.c.increment()`) — take the address of
                        // the real field directly via GEPAddr, rather
                        // than lower_expr+AddrOf, which would take the
                        // address of a throwaway value-copy instead
                        // (see GEPAddr's own comment in ir.hpp for why
                        // this matters: a mutating method call through
                        // this path would otherwise silently mutate
                        // the copy, not the original field).
                        std::string base_reg = lower_place_base(*obj_node->children[0], b);
                        obj_ptr = b.new_reg();
                        b.emit(IROpcode::GEPAddr, obj_ptr, {base_reg}, obj_node->value, n.span.line);
                    } else if (is_receiver_self(*obj_node, b)) {
                        // Inside a method, `self` IS the receiver pointer (XIL's
                        // implicit-self is a genuine pointer parameter). Taking
                        // its address would pass a `T**` where the callee wants
                        // `T*` — so a method calling another method on `self`
                        // (`self.log(...)` from a default method, the most
                        // ordinary use of nexus default methods) did not compile.
                        obj_ptr = "%self";
                    } else if (obj_node->kind == NodeKind::CallExpr) {
                        // Receiver is a call result: value semantics
                        // say the method mutates a COPY (v.get(0).bump()
                        // must not mutate the element in v — the C++
                        // backends copy on get). Some lowerings hand
                        // back an aliasing register for a call result
                        // (native $coll get), so store into a fresh
                        // slot first: Store clones aggregates, giving
                        // every backend the same copy.
                        std::string obj_reg = lower_expr(*obj_node, b);
                        std::string tmp = b.new_reg();
                        b.emit(IROpcode::Alloca, tmp, {}, obj_type, n.span.line);
                        b.emit(IROpcode::Store, "", {obj_reg, tmp},
                               "method_receiver_copy", n.span.line);
                        obj_ptr = b.new_reg();
                        b.emit(IROpcode::AddrOf, obj_ptr, {tmp}, "", n.span.line);
                    } else {
                        std::string obj_reg = lower_expr(*obj_node, b);
                        obj_ptr = b.new_reg();
                        b.emit(IROpcode::AddrOf, obj_ptr, {obj_reg}, "", n.span.line);
                    }
                    std::vector<std::string> args = {obj_ptr};
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Call, r, args, obj_type + "::" + method_name, n.span.line);
                    return r;
                }
                // obj.method(args...) where obj's tracked type is a
                // builtin Vec<T>/Map<K,V>/Set<T> collection (see
                // monomorphize.cpp's instantiate_generic_type — these
                // stay bracket-structured, e.g. "Vec<int>", rather than
                // being flat-mangled like a real user generic). No
                // "Type::method" free function exists for these (no
                // ForgeDecl/impl was ever generated — see Part -6/-7 of
                // XIL_RESTORE_STATUS.md), so this can't go through
                // known_methods above. Instead, tag the Call's extra
                // with a "$coll:" marker the emitter recognizes
                // specially (see transpiler.cpp) and emits as a genuine
                // C++ member-call (obj.push_back(x), obj.at(k), ...)
                // rather than a free-function call. "$" can never
                // collide with a real "Type::method" name — the lexer
                // never produces an identifier starting with "$" (see
                // lexer.cpp's lex_word: only alpha/'_' start a word),
                // so this marker is unambiguous. The object itself
                // (not &object — unlike the real-method-call case
                // above, since std::vector/map/set methods are called
                // on the value/reference directly, with no XIL-style
                // pointer-self convention to match) is operands[0],
                // followed by the call's own arguments.
                if (!obj_type.empty() &&
                    (obj_type.compare(0, 4, "Vec<") == 0 ||
                     obj_type.compare(0, 4, "Map<") == 0 ||
                     obj_type.compare(0, 4, "Set<") == 0)) {
                    std::string obj_reg;
                    bool obj_is_ptr = false;
                    if (obj_node->kind == NodeKind::MemberExpr &&
                        !obj_node->children.empty() && obj_node->children[0]) {
                        // Same copy problem as the real-impl-method
                        // case above: obj_node is itself a field
                        // access (e.g. `items` in `b.items.push(x)`),
                        // so lower_expr(*obj_node, b) would GEP-copy
                        // the field into a throwaway register and
                        // push/set/etc. would mutate the copy, not the
                        // real field. Use GEPAddr for the pointer
                        // instead — operands[0] stays a plain register
                        // reference (never itself prefixed/decorated,
                        // so every other operands[0] consumer —
                        // infer_operand_type, used_as_operand tracking,
                        // etc. — keeps working unmodified); the
                        // "$collptr:" extra prefix (vs. plain
                        // "$coll:") tells the emitter this particular
                        // operands[0] is a pointer needing "*"/"->"
                        // dereference, matching how GEP's own is_ptr
                        // detection already distinguishes pointer vs.
                        // value receivers elsewhere in this file.
                        std::string base_reg = lower_place_base(*obj_node->children[0], b);
                        obj_reg = b.new_reg();
                        b.emit(IROpcode::GEPAddr, obj_reg, {base_reg}, obj_node->value, n.span.line);
                        obj_is_ptr = true;
                    } else if (obj_node->kind == NodeKind::CallExpr ||
                               obj_node->kind == NodeKind::IndexExpr) {
                        // Receiver is a call/index result: value
                        // semantics say the method mutates a COPY
                        // (m.get(k).push(x) must not mutate the
                        // stored Vec — the C++ backends copy on
                        // get). Native $coll get hands back an
                        // aliasing register, so store into a fresh
                        // slot first: Store clones aggregates,
                        // giving every backend the same copy (the
                        // impl-method receiver above does the same).
                        std::string src_reg = lower_expr(*obj_node, b);
                        obj_reg = b.new_reg();
                        b.emit(IROpcode::Alloca, obj_reg, {}, obj_type, n.span.line);
                        b.emit(IROpcode::Store, "", {src_reg, obj_reg},
                               "method_receiver_copy", n.span.line);
                    } else {
                        obj_reg = lower_expr(*obj_node, b);
                    }
                    std::vector<std::string> args = {obj_reg};
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    // ty carries the receiver type: proof-based
                    // bounds-check elimination (below) may only
                    // rewrite Vec get/at, never Map/Set get.
                    b.emit(IROpcode::Call, r, args,
                           (obj_is_ptr ? "$collptr:" : "$coll:") + method_name,
                           n.span.line).ty =
                        fntype::strip_qualifiers(obj_type);
                    return r;
                }
            }
            // Call through a closure value: `f(x)` where f's type
            // is `pulse(...) -> ...` (a local/parameter/field/Vec
            // element/call result/immediate lambda). Checked after
            // the method/collection dispatch above, so a real
            // method wins over a same-named closure field exactly
            // as sema resolves it, and before the generic named-
            // pulse call below, so a local closure shadows a pulse
            // of the same name.
            {
                std::string callee_type = resolve_expr_type(*n.children[0], b);
                if (fntype::is_fn_type(callee_type)) {
                    std::string callee_reg = lower_expr(*n.children[0], b);
                    std::vector<std::string> args = {callee_reg};
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    b.emit(IROpcode::CallClosure, r, args,
                           fntype::canonical(callee_type), n.span.line);
                    return r;
                }
            }
            std::string fn = lower_expr(*n.children[0], b);
            // A plain identifier callee (the common case, e.g. `mul(6,7)`)
            // lowers through the generic Identifier rule, which prefixes
            // every identifier with "%" for use as an SSA-style value
            // reference (e.g. "%mul"). That's correct for a value being
            // loaded, but a Call's `extra` field holds the callee as a
            // literal function *name* to be emitted directly as a C++
            // call target — so the "%" must be stripped here, or the
            // emitter would happily accept the non-empty string and
            // produce invalid C++ like `%mul(6, 7)`. Same applies to a
            // qualified realm call (`Geometry::length_sq(v)`), which
            // lowers through PathExpr using that same "%"-prefixed
            // convention — the function's real (mangled) name is
            // "Geometry::length_sq" (matching how RealmDecl lowering
            // qualifies the declaration), so this must be stripped
            // here too, not left as-is.
            if ((n.children[0]->kind == NodeKind::Identifier ||
                 n.children[0]->kind == NodeKind::PathExpr) &&
                !fn.empty() && fn[0] == '%') {
                fn = fn.substr(1);
            }
            // Unqualified call inside a realm resolves to that
            // realm's own member: the enclosing pulse's name is
            // already qualified (`Geo::via_unqualified`), so try
            // its realm prefix (innermost outward) before the
            // bare name. Same-named members in other realms are
            // distinct pulses and must not be called by mistake.
            if (n.children[0]->kind == NodeKind::Identifier &&
                fn.find("::") == std::string::npos) {
                for (auto& prefix : b.realm_prefixes_here()) {
                    std::string candidate = prefix + "::" + fn;
                    if (b.known_fns.count(candidate)) { fn = candidate; break; }
                }
            }
            std::vector<std::string> args;
            for (size_t i = 1; i < n.children.size(); i++) {
                if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
            }
            std::string r = b.new_reg();
            b.emit(IROpcode::Call, r, args, fn, n.span.line);
            return r;
        }

        case NodeKind::MemberExpr: {
            if (n.children.empty()) return "%" + n.value;
            // `EnumName.Variant` (no payload, e.g. `Status.Ok`) is
            // enum-variant construction, not struct field access —
            // recognized by checking whether the left side is a bare
            // Identifier matching a name collected by known_enums
            // (see the collect_enums pre-pass in lower_to_ir). Without
            // this check, `Status.Ok` previously lowered as a GEP
            // treating "Status" as an object instance with a field
            // named "Ok", which is meaningless (Status is a type, not
            // a value) and would never have produced working code —
            // enum support had no representation anywhere before this.
            if (n.children[0]->kind == NodeKind::Identifier ||
                n.children[0]->kind == NodeKind::PathExpr) {
                auto eit = b.known_enums.find(n.children[0]->value);
                if (eit != b.known_enums.end()) {
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Spawn, r, {},
                           qualify_enum_name(n.children[0]->value, b) + "::" + n.value, n.span.line);
                    return r;
                }
            }
            std::string obj = lower_place_base(*n.children[0], b);
            std::string r   = b.new_reg();
            b.emit(IROpcode::GEP, r, {obj}, n.value, n.span.line);
            return r;
        }

        case NodeKind::IndexExpr: {
            // `v[i]` is exactly `v.get(i)`: lowered as the builtin
            // $coll:get call the emitter already handles (with the
            // same bounds-checked emission as .get). Previously
            // IndexExpr had no case here at all and produced an
            // 'undef' register — a generated-C++ compile error —
            // while the other backends silently returned defaults.
            // A non-Vec receiver is rejected by sema (XP2059) before
            // lowering when its type is known there; if a known
            // non-Vec type still reaches lowering, fail with the same
            // clear message instead of an 'undef' placeholder register
            // that surfaces as a generated-C++ compile error.
            if (n.children.size() < 2) return "%<lowering-error>";
            std::string obj_type = resolve_expr_type(*n.children[0], b);
            if (obj_type.compare(0, 4, "Vec<") != 0) {
                if (!obj_type.empty() && obj_type != "auto")
                    throw std::runtime_error("[] indexing is only supported on Vec "
                                             "(use .get(i)); for str use byte_at/char_at/slice");
                return "%<lowering-error>";
            }
            auto& obj_node = n.children[0];
            std::string obj_reg;
            bool obj_is_ptr = false;
            if (obj_node->kind == NodeKind::MemberExpr &&
                !obj_node->children.empty() && obj_node->children[0]) {
                // Field receiver (b.items[i]): address the real field,
                // exactly as the $coll method-call case above does.
                std::string base_reg = lower_place_base(*obj_node->children[0], b);
                obj_reg = b.new_reg();
                b.emit(IROpcode::GEPAddr, obj_reg, {base_reg}, obj_node->value, n.span.line);
                obj_is_ptr = true;
            } else {
                obj_reg = lower_expr(*obj_node, b);
            }
            std::string idx_reg = lower_expr(*n.children[1], b);
            std::string r = b.new_reg();
            b.emit(IROpcode::Call, r, {obj_reg, idx_reg},
                   (obj_is_ptr ? "$collptr:" : "$coll:") + std::string("get"),
                   n.span.line).ty = fntype::strip_qualifiers(obj_type);
            return r;
        }

        case NodeKind::PipelineExpr: {
            if (n.children.size() < 2) return "%<lowering-error>";
            std::string lhs = lower_expr(*n.children[0], b);
            // `x |> f` where f is a closure value (or a named pulse
            // used as one): a closure call with x as the argument.
            std::string target_type = resolve_expr_type(*n.children[1], b);
            if (fntype::is_fn_type(target_type)) {
                std::string callee_reg = lower_expr(*n.children[1], b);
                std::string r = b.new_reg();
                b.emit(IROpcode::CallClosure, r, {callee_reg, lhs},
                       fntype::canonical(target_type), n.span.line);
                return r;
            }
            std::string fn  = lower_expr(*n.children[1], b);
            // Same callee-name issue as CallExpr: a bare identifier
            // pipeline target (`x |> mul`) must not carry the "%" SSA
            // reference prefix into Call.extra.
            if ((n.children[1]->kind == NodeKind::Identifier ||
                 n.children[1]->kind == NodeKind::PathExpr) &&
                !fn.empty() && fn[0] == '%') {
                fn = fn.substr(1);
            }
            std::string r   = b.new_reg();
            b.emit(IROpcode::Call, r, {lhs}, fn, n.span.line);
            return r;
        }

        case NodeKind::LambdaExpr:
            return lower_lambda(n, b);

        case NodeKind::ProcExpr: {
            std::string cmd = n.children.empty() ? "" :
                              lower_expr(*n.children[0], b);
            std::string r = b.new_reg();
            b.emit(IROpcode::Proc, r, {cmd}, "", n.span.line);
            return r;
        }

        case NodeKind::EnvExpr: {
            std::string r = b.new_reg();
            b.emit(IROpcode::Env, r, {}, n.value, n.span.line);
            return r;
        }

        case NodeKind::AwaitExpr: {
            if (n.children.empty()) return "%<lowering-error>";
            std::string fut = lower_expr(*n.children[0], b);
            std::string r   = b.new_reg();
            b.emit(IROpcode::Await, r, {fut}, "", n.span.line);
            return r;
        }

        case NodeKind::AssignExpr: {
            if (n.children.size() < 2) return "%<lowering-error>";
            const ASTNode& lhs_node = *n.children[0];
            const std::string& op = n.value;   // "=", "+=", ...
            const bool compound = op.size() >= 2 && op.back() == '=' && op != "==";
            const std::string base_op = compound ? op.substr(0, 1) : "";
            auto compound_binary = [&](const std::string& cur,
                                       const std::string& rhs) {
                // `x op= v` as a binary op + plain store, so the
                // assignment's VALUE is the new value (the old
                // Store-with-operator form returned the rhs, and
                // had no spelling at all for a flux global, which
                // has no C++ operator+=). Sized operands wrap via
                // the instruction's `ty`, exactly as BinaryOp does.
                std::string binop = base_op;
                if (op == "<<=") binop = "<<";
                if (op == ">>=") binop = ">>";
                IROpcode iop = IROpcode::Add;
                if (binop == "-") iop = IROpcode::Sub;
                else if (binop == "*") iop = IROpcode::Mul;
                else if (binop == "/") iop = IROpcode::Div;
                else if (binop == "%") iop = IROpcode::Mod;
                std::string r = b.new_reg();
                b.emit(iop, r, {cur, rhs}, binop, n.span.line);
                auto ot = n.attrs.find("opty");
                if (ot != n.attrs.end()) b.cur_blk->instrs.back().ty = ot->second;
                return r;
            };
            // String append fast path: `s += rhs` and
            // `s = s + rhs` (pure rhs) lower to a Store tagged
            // "str_append" (or a $str_append_at call for a Vec
            // element), which each backend emits as an in-place
            // append with geometric capacity growth instead of a
            // whole-string copy: the C++ backend as `s += rhs`,
            // the native backend as xprt_str_append_assign. Sound
            // because str copies are independent buffers on every
            // backend and the target is exactly the left
            // operand's slot. The purity restriction on the
            // `s = s + rhs` spelling matches the LLVM backend:
            // the general form reads s before evaluating rhs.
            auto pure_expr = [](const ASTNode& e, auto&& self) -> bool {
                if (e.kind == NodeKind::CallExpr ||
                    e.kind == NodeKind::AssignExpr ||
                    e.kind == NodeKind::ProcExpr ||
                    e.kind == NodeKind::AwaitExpr)
                    return false;
                for (auto& c : e.children)
                    if (c && !self(*c, self)) return false;
                return true;
            };
            auto same_place = [](const ASTNode& a, const ASTNode& b,
                                 auto&& self) -> bool {
                if (a.kind != b.kind) return false;
                if (a.kind == NodeKind::Identifier)
                    return a.value == b.value;
                if (a.kind == NodeKind::MemberExpr)
                    return a.value == b.value &&
                           a.children.size() == 1 && b.children.size() == 1 &&
                           a.children[0] && b.children[0] &&
                           self(*a.children[0], *b.children[0], self);
                if (a.kind == NodeKind::IndexExpr)
                    return a.children.size() == 2 && b.children.size() == 2 &&
                           a.children[0] && b.children[0] &&
                           a.children[1] && b.children[1] &&
                           self(*a.children[0], *b.children[0], self) &&
                           a.children[1]->kind == b.children[1]->kind &&
                           a.children[1]->value == b.children[1]->value &&
                           (a.children[1]->kind == NodeKind::Identifier ||
                            a.children[1]->kind == NodeKind::IntLit);
                return false;
            };
            const ASTNode* append_rhs_node = nullptr;
            if (op == "+=") {
                append_rhs_node = n.children[1].get();
            } else if (op == "=") {
                const ASTNode& r = *n.children[1];
                if (r.kind == NodeKind::BinaryOp && r.value == "+" &&
                    r.children.size() == 2 && r.children[0] &&
                    r.children[1] &&
                    same_place(lhs_node, *r.children[0], same_place) &&
                    pure_expr(*r.children[1], pure_expr))
                    append_rhs_node = r.children[1].get();
            }
            // `v[i] = x` / `v[i] op= x`: write through $coll:set.
            // The old path lowered the lhs IndexExpr to a $coll:get
            // copy and Stored into that temporary, silently losing
            // the write on this backend.
            if (lhs_node.kind == NodeKind::IndexExpr &&
                lhs_node.children.size() >= 2 && lhs_node.children[0] &&
                lhs_node.children[1]) {
                std::string obj_type = resolve_expr_type(*lhs_node.children[0], b);
                if (fntype::strip_qualifiers(obj_type).compare(0, 4, "Vec<") != 0)
                    throw std::runtime_error(
                        "[] assignment is only supported on Vec (use .set(i, x))");
                std::string elem_type = fntype::strip_qualifiers(
                    resolve_expr_type(lhs_node, b));
                bool str_append = append_rhs_node &&
                    (elem_type == "str" || elem_type == "string");
                std::string rhs = lower_expr(
                    str_append ? *append_rhs_node : *n.children[1], b);
                auto& obj_node = lhs_node.children[0];
                std::string obj_reg;
                bool obj_is_ptr = false;
                if (obj_node->kind == NodeKind::MemberExpr &&
                    !obj_node->children.empty() && obj_node->children[0]) {
                    std::string base_reg = lower_place_base(*obj_node->children[0], b);
                    obj_reg = b.new_reg();
                    b.emit(IROpcode::GEPAddr, obj_reg, {base_reg},
                           obj_node->value, n.span.line);
                    obj_is_ptr = true;
                } else {
                    obj_reg = lower_expr(*obj_node, b);
                }
                std::string idx_reg = lower_expr(*lhs_node.children[1], b);
                if (str_append) {
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Call, r, {obj_reg, idx_reg, rhs},
                           obj_is_ptr ? "$str_append_at_ptr"
                                      : "$str_append_at",
                           n.span.line);
                    return r;
                }
                std::string value = rhs;
                if (compound) {
                    std::string cur = b.new_reg();
                    b.emit(IROpcode::Call, cur, {obj_reg, idx_reg},
                           (obj_is_ptr ? "$collptr:" : "$coll:") +
                               std::string("get"), n.span.line).ty =
                        fntype::strip_qualifiers(obj_type);
                    value = compound_binary(cur, rhs);
                }
                std::string r = b.new_reg();
                b.emit(IROpcode::Call, r, {obj_reg, idx_reg, value},
                       (obj_is_ptr ? "$collptr:" : "$coll:") +
                           std::string("set"), n.span.line);
                return r;
            }
            {
                std::string lhs_type = fntype::strip_qualifiers(
                    resolve_expr_type(lhs_node, b));
                if (append_rhs_node &&
                    (lhs_type == "str" || lhs_type == "string") &&
                    (lhs_node.kind == NodeKind::Identifier ||
                     lhs_node.kind == NodeKind::MemberExpr)) {
                    std::string rhs = lower_expr(*append_rhs_node, b);
                    std::string lhs = lower_expr(lhs_node, b);
                    b.emit(IROpcode::Store, "", {rhs, lhs},
                           "str_append", n.span.line);
                    return lhs;
                }
            }
            std::string rhs = lower_expr(*n.children[1], b);
            // `self = value` writes through the receiver pointer:
            // the destination is the %self place, not the loaded
            // snapshot a value use of bare `self` produces.
            std::string lhs = lower_place_base(lhs_node, b);
            if (compound) {
                std::string value = compound_binary(lhs, rhs);
                b.emit(IROpcode::Store, "", {value, lhs}, "", n.span.line);
                return value;
            }
            b.emit(IROpcode::Store, "", {rhs, lhs}, "", n.span.line);
            return rhs;
        }

        case NodeKind::CastExpr: {
            // cast(x, T): a call of the pseudo-function `$cast`; the emitter picks
            // the conversion from the SOURCE type (sign/zero-extend, float -> int
            // saturates) and the target `ty`. Previously fell to a placeholder register.
            if (n.children.empty()) return "%<lowering-error>";
            std::string V = lower_expr(*n.children[0], b);
            std::string r = b.new_reg();
            b.emit(IROpcode::Call, r, {V}, "$cast", n.span.line);
            auto& ins = b.cur_blk->instrs.back();
            ins.ty = n.extra;
            auto f = n.attrs.find("from");
            if (f != n.attrs.end()) ins.from_ty = f->second;
            return r;
        }

        case NodeKind::SpawnExpr: {
            // Previously fell through to the default case and lowered
            // to the literal placeholder register name — struct
            // construction had no XIL representation at all.
            //
            // Lowering strategy (mirrors the AST transpiler's model):
            //   1. allocate a temporary struct register, tagged with
            //      the concrete type name so later GEP/type-inference
            //      passes know what it is;
            //   2. for each field initializer, compute the value and
            //      store it into a GEP'd member of the temp register;
            //   3. yield the temp register as the expression result.
            std::string r = b.new_reg();
            // `extra` on the Alloca carries the concrete struct type
            // name (e.g. "Result", "AppConfig") so the C++ emitter's
            // pre-declaration pass can size/type this register
            // correctly instead of defaulting to int via bare `auto`.
            std::string spawn_type = b.qualify_type_here(n.value);
            b.emit(IROpcode::Alloca, r, {}, "struct:" + spawn_type, n.span.line);
            for (auto& child : n.children) {
                if (!child) continue;
                std::string fname = child->attrs.count("field")
                                   ? child->attrs.at("field") : "";
                std::string val = lower_expr(*child, b);
                std::string field_reg = b.new_reg();
                b.emit(IROpcode::GEP, field_reg, {r}, fname, child->span.line);
                b.emit(IROpcode::Store, "", {val, field_reg}, fname, child->span.line);
            }
            // Fields the spawn did not mention take their declared default.
            auto ord = b.known_struct_field_order.find(spawn_type);
            if (ord != b.known_struct_field_order.end()) {
                std::unordered_set<std::string> given;
                for (auto& child : n.children)
                    if (child && child->attrs.count("field")) given.insert(child->attrs.at("field"));
                for (auto& fname : ord->second) {
                    if (given.count(fname)) continue;
                    auto dit = b.known_struct_defaults.find(spawn_type + "::" + fname);
                    if (dit == b.known_struct_defaults.end()) continue;
                    // The default was written in the forge's scope,
                    // not the spawn site's: lower it isolated from
                    // spawn-site locals/parameters/captures, with
                    // bare names resolving against the forge's
                    // realm. Without this, `shadow counter = 999`
                    // at the spawn site leaked into a default
                    // closure (snapshot-capturing the local) and
                    // into plain default reads, while the
                    // transpiler's struct-scope initializer reads
                    // the live global.
                    auto saved_aliases = b.binding_aliases;
                    auto saved_var_types = b.var_types;
                    auto saved_live = b.live_global_aliases;
                    auto saved_frames = b.scope_frames;
                    bool saved_isolation = b.name_isolation;
                    std::string saved_realm = b.isolated_realm;
                    bool saved_self_ptr = b.self_is_ptr;
                    b.binding_aliases.clear();
                    b.var_types.clear();
                    b.live_global_aliases.clear();
                    b.scope_frames.clear();
                    b.name_isolation = true;
                    auto rit = b.known_struct_default_realms.find(
                        spawn_type + "::" + fname);
                    b.isolated_realm = rit != b.known_struct_default_realms.end()
                        ? rit->second
                        : IRBuilder::realm_prefix_of(spawn_type);
                    b.self_is_ptr = false;
                    std::string val = lower_expr(*dit->second, b);
                    b.binding_aliases = std::move(saved_aliases);
                    b.var_types = std::move(saved_var_types);
                    b.live_global_aliases = std::move(saved_live);
                    b.scope_frames = std::move(saved_frames);
                    b.name_isolation = saved_isolation;
                    b.isolated_realm = std::move(saved_realm);
                    b.self_is_ptr = saved_self_ptr;
                    std::string field_reg = b.new_reg();
                    b.emit(IROpcode::GEP, field_reg, {r}, fname, n.span.line);
                    b.emit(IROpcode::Store, "", {val, field_reg}, fname, n.span.line);
                }
            }
            return r;
        }

        case NodeKind::TupleExpr: {
            // (e0, e1, ...) — construct via IROpcode::Spawn tagged
            // "tuple" (distinct from the "EnumName::Variant" and
            // "struct:TypeName" uses of the same opcode elsewhere in
            // this file — Spawn is a general "construct a value via
            // means other than a plain literal/arithmetic op"
            // opcode, disambiguated by its extra string's prefix).
            // Unlike SpawnExpr, a tuple's element types aren't named
            // anywhere in the source (no field names, no declared
            // struct) — they're inferred purely from each operand's
            // own value, the same way the C++ emitter already infers
            // types for Add/arithmetic results from their operands.
            // Passing every element as a Spawn operand (rather than
            // the Alloca+GEP+Store-per-field pattern SpawnExpr uses)
            // keeps this a single instruction the emitter can turn
            // directly into `std::make_tuple(e0, e1, ...)`.
            std::vector<std::string> elems;
            for (auto& child : n.children) {
                if (child) elems.push_back(lower_expr(*child, b));
            }
            std::string r = b.new_reg();
            b.emit(IROpcode::Spawn, r, elems, "tuple", n.span.line);
            return r;
        }

        default:
            return "%<lowering-undef>";
    }
}

// ── Statement lowering ────────────────────────────────────────
// XPhage type of an initializer expression, for tracking a declared
// variable's type (so `atom f = make_adder(5); f(1)` and
// `atom ks = m.keys(); ks.len()` dispatch correctly). This is just
// resolve_expr_type, which now covers calls, methods, collections,
// closures and propagation uniformly.
static std::string init_type_of(const ASTNode& e, const IRBuilder& b) {
    return resolve_expr_type(e, const_cast<IRBuilder&>(b));
}

static void lower_stmt(const ASTNode& n, IRBuilder& b);

static void lower_block(const ASTNode& blk, IRBuilder& b) {
    b.push_scope();
    for (auto& child : blk.children) {
        if (child) lower_stmt(*child, b);
    }
    b.pop_scope();
}

static void lower_stmt(const ASTNode& n, IRBuilder& b) {
    switch (n.kind) {
        case NodeKind::AtomDecl:
        case NodeKind::ShadowDecl:
        case NodeKind::ConstDecl: {
            // The initializer is lowered BEFORE the new binding is
            // declared, so `shadow n = n + 1` (and a closure
            // capturing an outer `n`) reads the outer n.
            std::string type = b.qualify_type_here(n.extra);
            if (type.empty() && !n.children.empty() && n.children[0]) {
                if (n.children[0]->kind == NodeKind::SpawnExpr)
                    type = b.qualify_type_here(n.children[0]->value);
                else
                    type = init_type_of(*n.children[0], b);
            }
            std::string val;
            bool has_init = !n.children.empty() && n.children[0];
            if (has_init) val = lower_expr(*n.children[0], b);
            std::string uniq = b.declare_local(
                n.value, fntype::strip_qualifiers(type));
            std::string r = "%" + uniq;
            b.emit(IROpcode::Alloca, r, {}, type, n.span.line);
            if (has_init)
                b.emit(IROpcode::Store, "", {val, r}, n.value, n.span.line);
            break;
        }

        case NodeKind::TupleDestructure: {
            // atom (lo, hi) = min_max(numbers) — children[0..n-2] are
            // the bound Identifier names, children[n-1] is the
            // initializer. Evaluate the initializer once into a temp
            // register, then Alloca+GEP+Store each bound name (a
            // unique IR name per binding, like every local) from the
            // corresponding tuple element.
            if (n.children.empty()) break;
            size_t init_idx = n.children.size() - 1;
            std::string init_type = init_type_of(*n.children[init_idx], b);
            std::vector<std::string> elem_types;
            if (init_type.size() >= 2 && init_type.front() == '(' &&
                init_type.back() == ')')
                elem_types = fntype::split_top_level(
                    init_type.substr(1, init_type.size() - 2));
            std::string tuple_val = lower_expr(*n.children[init_idx], b);
            std::string tmp = b.new_reg();
            b.emit(IROpcode::Alloca, tmp, {}, init_type, n.span.line);
            b.emit(IROpcode::Store, "", {tuple_val, tmp},
                   "tuple_destructure_init", n.span.line);
            for (size_t i = 0; i < init_idx; i++) {
                if (!n.children[i]) continue;
                const std::string& bound_name = n.children[i]->value;
                std::string et = i < elem_types.size() ? elem_types[i] : "";
                std::string uniq = b.declare_local(bound_name, et);
                std::string r = "%" + uniq;
                b.emit(IROpcode::Alloca, r, {}, et, n.span.line);
                std::string elem = b.new_reg();
                b.emit(IROpcode::GEP, elem, {tmp}, std::to_string(i),
                       n.span.line);
                b.emit(IROpcode::Store, "", {elem, r}, bound_name,
                       n.span.line);
            }
            break;
        }

        case NodeKind::FluxDecl: {
            // Flux<T> in statement position: alloca + store + mark
            // reactive. (Top-level flux is an IRGlobal; see
            // lower_top.) The initializer reads the outer binding
            // of the same name, if any, before this one is declared.
            std::string val;
            bool has_init = !n.children.empty() && n.children[0];
            if (has_init) val = lower_expr(*n.children[0], b);
            std::string ftype = b.qualify_type_here(n.extra);
            std::string uniq = b.declare_local(
                n.value, fntype::strip_qualifiers(ftype));
            std::string r = "%" + uniq;
            b.emit(IROpcode::Alloca, r, {}, "flux:" + ftype, n.span.line);
            if (has_init)
                b.emit(IROpcode::Store, "", {val, r}, "flux_init", n.span.line);
            break;
        }

        case NodeKind::BeamStmt: {
            std::string val = n.children.empty() ? "\"\"" :
                              lower_expr(*n.children[0], b);
            b.emit(IROpcode::Beam, "", {val}, "", n.span.line);
            break;
        }

        case NodeKind::BypassStmt: {
            std::string cmd = n.children.empty() ? "\"\"" :
                              lower_expr(*n.children[0], b);
            b.emit(IROpcode::Bypass, "", {cmd}, "", n.span.line);
            break;
        }

        case NodeKind::ReturnStmt: {
            std::string val = n.children.empty() ? "void" :
                              lower_expr(*n.children[0], b);
            b.emit_capsule_exits(0, n.span.line);
            b.emit(IROpcode::Ret, "", {val}, "", n.span.line);
            break;
        }

        case NodeKind::BreakStmt:
            if (!b.loop_stack.empty()) {
                b.emit_capsule_exits(b.loop_capsule_depths.back(), n.span.line);
                b.emit(IROpcode::Br, "", {b.loop_stack.back().second}, "", n.span.line);
            } else b.emit(IROpcode::Br, "", {}, "break", n.span.line);
            break;

        case NodeKind::ContinueStmt:
            if (!b.loop_stack.empty()) {
                b.emit_capsule_exits(b.loop_capsule_depths.back(), n.span.line);
                b.emit(IROpcode::Br, "", {b.loop_stack.back().first}, "", n.span.line);
            } else b.emit(IROpcode::Br, "", {}, "continue", n.span.line);
            break;

        case NodeKind::IfStmt: {
            if (n.children.size() < 2) break;
            std::string cond = lower_expr(*n.children[0], b);
            std::string lbl_then = b.new_lbl("then");
            std::string lbl_else = b.new_lbl("else");
            std::string lbl_end  = b.new_lbl("end");
            b.emit(IROpcode::BrCond, "", {cond, lbl_then, lbl_else}, "", n.span.line);

            b.cur_blk = &b.cur_fn->new_block(lbl_then);
            lower_block(*n.children[1], b);
            b.emit(IROpcode::Br, "", {lbl_end});

            b.cur_blk = &b.cur_fn->new_block(lbl_else);
            for (size_t i = 2; i < n.children.size(); i++) {
                if (!n.children[i]) continue;
                if (n.children[i]->kind == NodeKind::ElifStmt) {
                    std::string c2 = lower_expr(*n.children[i]->children[0], b);
                    std::string lt2 = b.new_lbl("elif_then");
                    std::string le2 = b.new_lbl("elif_else");
                    b.emit(IROpcode::BrCond, "", {c2, lt2, le2});
                    b.cur_blk = &b.cur_fn->new_block(lt2);
                    lower_block(*n.children[i]->children[1], b);
                    b.emit(IROpcode::Br, "", {lbl_end});
                    b.cur_blk = &b.cur_fn->new_block(le2);
                } else if (n.children[i]->kind == NodeKind::ElseStmt) {
                    lower_block(*n.children[i]->children[0], b);
                }
            }
            b.emit(IROpcode::Br, "", {lbl_end});
            b.cur_blk = &b.cur_fn->new_block(lbl_end);
            break;
        }

        case NodeKind::WhileStmt: {
            if (n.children.size() < 2) break;
            std::string lbl_cond = b.new_lbl("while_cond");
            std::string lbl_body = b.new_lbl("while_body");
            std::string lbl_end  = b.new_lbl("while_end");
            b.emit(IROpcode::Br, "", {lbl_cond});
            b.cur_blk = &b.cur_fn->new_block(lbl_cond);
            std::string cond = lower_expr(*n.children[0], b);
            b.emit(IROpcode::BrCond, "", {cond, lbl_body, lbl_end});
            b.cur_blk = &b.cur_fn->new_block(lbl_body);
            b.loop_stack.push_back({lbl_cond, lbl_end});
            b.loop_capsule_depths.push_back(b.capsule_depth);
            lower_block(*n.children[1], b);
            b.loop_stack.pop_back();
            b.loop_capsule_depths.pop_back();
            b.emit(IROpcode::Br, "", {lbl_cond});
            b.cur_blk = &b.cur_fn->new_block(lbl_end);
            break;
        }

        case NodeKind::ForStmt: {
            if (n.children.size() < 2) break;
            // The iterable is lowered in the OUTER scope first, so
            // `for v in v` reads the outer v; then the loop variable
            // is declared (unique IR name, scoped to the loop).
            const bool is_range = n.children[0] &&
                n.children[0]->kind == NodeKind::RangeExpr;
            std::string iter_type = is_range ? "int"
                : fntype::strip_qualifiers(resolve_expr_type(*n.children[0], b));
            std::string start_val, end_val, vec_reg, elem_type = "int";
            if (is_range) {
                auto& range = *n.children[0];
                start_val = range.children.size() > 0 && range.children[0]
                          ? lower_expr(*range.children[0], b) : "0";
                end_val   = range.children.size() > 1 && range.children[1]
                          ? lower_expr(*range.children[1], b) : "0";
            } else if (iter_type.compare(0, 4, "Vec<") == 0 &&
                       iter_type.back() == '>') {
                // `for x in v`: snapshot the Vec once, then index
                // through the snapshot. (This shape previously fell
                // into the range path and produced invalid C++.)
                auto args = fntype::split_top_level(
                    iter_type.substr(4, iter_type.size() - 5));
                if (args.size() == 1) elem_type = args[0];
                vec_reg = lower_expr(*n.children[0], b);
                std::string snap = b.new_reg();
                b.emit(IROpcode::Alloca, snap, {}, iter_type, n.span.line);
                b.emit(IROpcode::Store, "", {vec_reg, snap},
                       "for_snapshot", n.span.line);
                vec_reg = snap;
                start_val = "0";
                end_val = b.new_reg();
                b.emit(IROpcode::Call, end_val, {vec_reg}, "$coll:len",
                       n.span.line).ty =
                    fntype::strip_qualifiers(iter_type);
            } else {
                throw std::runtime_error(
                    "for loop iterable of type '" +
                    (iter_type.empty() ? std::string("unknown") : iter_type) +
                    "' is not supported (iterate a Vec or a range a..b)");
            }
            std::string lbl_cond = b.new_lbl("for_cond");
            std::string lbl_body = b.new_lbl("for_body");
            std::string lbl_end  = b.new_lbl("for_end");
            std::string lbl_step = b.new_lbl("for_step");
            b.push_scope();
            std::string var_uniq = b.declare_local(n.value, elem_type);
            std::string var = "%" + var_uniq;
            b.emit(IROpcode::Alloca, var, {}, elem_type, n.span.line);
            std::string idx_uniq = b.declare_local("$for_idx", "int");
            std::string idx = "%" + idx_uniq;
            if (!is_range) {
                b.emit(IROpcode::Alloca, idx, {}, "int", n.span.line);
                b.emit(IROpcode::Store, "", {start_val, idx},
                       "for_init", n.span.line);
            } else {
                b.emit(IROpcode::Store, "", {start_val, var},
                       "for_init", n.span.line);
            }
            b.emit(IROpcode::Br, "", {lbl_cond});
            b.cur_blk = &b.cur_fn->new_block(lbl_cond);
            std::string cond = b.new_reg();
            b.emit(IROpcode::Call, cond,
                   {is_range ? var : idx, end_val},
                   "iter_has_next", n.span.line);
            b.emit(IROpcode::BrCond, "", {cond, lbl_body, lbl_end});
            b.cur_blk = &b.cur_fn->new_block(lbl_body);
            if (!is_range) {
                std::string elem = b.new_reg();
                b.emit(IROpcode::Call, elem, {vec_reg, idx},
                       "$coll:get", n.span.line).ty =
                    fntype::strip_qualifiers(iter_type);
                b.emit(IROpcode::Store, "", {elem, var},
                       "for_elem", n.span.line);
            }
            // `continue` must still advance the loop variable, so it
            // targets the step block between body and condition.
            b.loop_stack.push_back({lbl_step, lbl_end});
            b.loop_capsule_depths.push_back(b.capsule_depth);
            lower_block(*n.children[1], b);
            b.loop_stack.pop_back();
            b.loop_capsule_depths.pop_back();
            b.emit(IROpcode::Br, "", {lbl_step});
            b.cur_blk = &b.cur_fn->new_block(lbl_step);
            {
                std::string counter = is_range ? var : idx;
                std::string next = b.new_reg();
                b.emit(IROpcode::Add, next, {counter, "1"}, "+",
                       n.span.line);
                b.emit(IROpcode::Store, "", {next, counter},
                       "for_step", n.span.line);
            }
            b.emit(IROpcode::Br, "", {lbl_cond});
            b.cur_blk = &b.cur_fn->new_block(lbl_end);
            b.pop_scope();
            break;
        }

        case NodeKind::QuantumStmt: {
            if (!n.children.empty() && n.children[0]) {
                // Capture body instrs in IR
                b.emit(IROpcode::Quantum, b.new_reg(), {}, "thread_spawn", n.span.line);
                lower_block(*n.children[0], b);
            }
            break;
        }

        case NodeKind::EmitStmt: {
            // n.value is the raw event-name string (e.g. `login`,
            // from `emit "login" {}`) — it must be rendered as a C++
            // string literal, not a bare identifier reference, or the
            // generated call `EventBus::global().emit(login)` fails
            // to compile since no variable named `login` exists.
            std::string ev_lit = "\"" + n.value + "\"";
            b.emit(IROpcode::Emit, "", {ev_lit}, n.value, n.span.line);
            break;
        }

        case NodeKind::AbsorbStmt: {
            // `absorb "event" { body }` registers a handler. Two bugs
            // fixed here vs. the previous version:
            //   1. n.value (the event name) was passed unquoted as an
            //      Absorb operand, so the emitter rendered it as a
            //      bare (nonexistent) C++ identifier instead of a
            //      string literal.
            //   2. The handler body (children[0]) was never lowered
            //      at all — `absorb "login" { beam f"..." }` silently
            //      dropped its entire body, registering a handler
            //      that does nothing.
            // XIL doesn't have a natural way to lower an inline C++
            // lambda body from block-structured IR instructions (the
            // body may itself contain gotos/labels, which can't
            // legally nest inside a lambda the way this emitter
            // currently structures function bodies). Rather than
            // silently drop the body (the old, wrong behavior) or
            // half-implement lambda-scoped codegen here, lower the
            // absorb body as its own top-level handler function and
            // register *that* with EventBus, which reuses all of the
            // existing function-lowering machinery correctly.
            std::string ev_lit = "\"" + n.value + "\"";
            std::string handler_name = b.new_lbl("absorb_handler");
            if (!n.children.empty() && n.children[0]) {
                // Lower the handler body as an independent void()
                // function, then swap back to the original
                // cur_fn/cur_blk so the enclosing statement stream
                // (e.g. more top-level statements, or the rest of
                // main) isn't disrupted.
                IRFunction* saved_fn  = b.cur_fn;
                IRBlock*    saved_blk = b.cur_blk;
                auto saved_var_types = b.var_types;
                auto saved_aliases = b.binding_aliases;
                auto saved_loops = b.loop_stack;
                int saved_capsule_depth = b.capsule_depth;
                auto saved_loop_capsule = b.loop_capsule_depths;
                auto saved_frames = b.scope_frames;
                auto saved_live = b.live_global_aliases;
                bool saved_isolation = b.name_isolation;
                std::string saved_realm = b.isolated_realm;
                bool saved_self_ptr = b.self_is_ptr;
                b.var_types.clear();
                b.binding_aliases.clear();
                b.live_global_aliases.clear();
                b.name_isolation = false;
                b.loop_stack.clear();
                b.capsule_depth = 0;
                b.loop_capsule_depths.clear();
                b.scope_frames.clear();
                b.self_is_ptr = false;
                b.begin_function(handler_name, IRType::Void, {});
                lower_block(*n.children[0], b);
                b.emit(IROpcode::Ret, "", {"void"});
                b.cur_fn  = saved_fn;
                b.cur_blk = saved_blk;
                b.var_types = std::move(saved_var_types);
                b.binding_aliases = std::move(saved_aliases);
                b.live_global_aliases = std::move(saved_live);
                b.name_isolation = saved_isolation;
                b.isolated_realm = std::move(saved_realm);
                b.loop_stack = std::move(saved_loops);
                b.capsule_depth = saved_capsule_depth;
                b.loop_capsule_depths = std::move(saved_loop_capsule);
                b.scope_frames = std::move(saved_frames);
                b.self_is_ptr = saved_self_ptr;
            }
            b.emit(IROpcode::Absorb, b.new_reg(), {ev_lit}, handler_name, n.span.line);
            break;
        }

        case NodeKind::VortexStmt: {
            // try/catch: simplified — mark range
            if (!n.children.empty()) lower_block(*n.children[0], b);
            break;
        }

        case NodeKind::YieldStmt: {
            std::string val = n.children.empty() ? "void" :
                              lower_expr(*n.children[0], b);
            b.emit(IROpcode::Yield, "", {val}, "", n.span.line);
            break;
        }

        case NodeKind::ChronosStmt: {
            std::string ms = n.children.empty() ? "0" :
                             lower_expr(*n.children[0], b);
            b.emit(IROpcode::Chronos, "", {ms}, "", n.span.line);
            break;
        }

        case NodeKind::ProbeStmt: {
            if (n.children.empty()) break;
            std::string subj = lower_expr(*n.children[0], b);
            std::string lbl_end = b.new_lbl("probe_end");
            for (size_t i = 1; i < n.children.size(); i++) {
                auto& arm = n.children[i];
                if (!arm || arm->kind != NodeKind::ProbeArm) continue;
                std::string lbl_arm  = b.new_lbl("arm");
                std::string lbl_next = b.new_lbl("arm_next");
                // An enum-qualified pattern ("EnumName.Variant",
                // optionally with bindings attrs["bindings"] for a
                // data-carrying variant — see parse_probe_stmt) needs
                // a tag comparison against the subject's concrete
                // enum representation, not a plain value-equality
                // check the way a literal/identifier pattern uses.
                // Detected by checking whether the pattern's prefix
                // (before the first '.') names a known enum — the
                // same known_enums lookup CallExpr/MemberExpr use for
                // variant construction.
                // Per-binding scoped state for this arm (payload type in
                // var_types + unique-name alias), restored after the arm
                // body is lowered.
                struct SavedBind { std::string src; bool had_type; std::string prev_type;
                                   bool had_alias; std::string prev_alias; };
                std::vector<SavedBind> saved_binds;
                size_t dot = arm->value.find('.');
                bool is_enum_pattern = false;
                if (dot != std::string::npos) {
                    std::string enum_name = arm->value.substr(0, dot);
                    if (b.known_enums.count(enum_name)) is_enum_pattern = true;
                }
                if (is_enum_pattern) {
                    std::string cond = b.new_reg();
                    // Wire through EVERY binding of the pattern, not just
                    // the first: a multi-field variant (`Point(x, y)`)
                    // used to bind only x (to the whole payload — see the
                    // XIL emitter's EnumMatch case) and never declare y
                    // at all. One EnumMatch is emitted per binding; the
                    // third operand is the binding's payload FIELD index
                    // so the emitter can extract that field (the first
                    // field for the single-binding instructions `?`
                    // emits, which carry no third operand). Only the
                    // first EnumMatch's condition drives the branch —
                    // the rest recompute the same tag test purely to
                    // perform their guarded extraction.
                    std::vector<std::string> binds;
                    auto bit = arm->attrs.find("bindings");
                    if (bit != arm->attrs.end() && !bit->second.empty()) {
                        const std::string& joined = bit->second;
                        size_t start = 0;
                        while (start <= joined.size()) {
                            size_t comma = joined.find(',', start);
                            std::string nm = joined.substr(start, comma == std::string::npos
                                    ? std::string::npos : comma - start);
                            size_t b0 = nm.find_first_not_of(" \t");
                            size_t b1 = nm.find_last_not_of(" \t");
                            binds.push_back(b0 == std::string::npos ? "" : nm.substr(b0, b1 - b0 + 1));
                            if (comma == std::string::npos) break;
                            start = comma + 1;
                        }
                    }
                    // The matched variant's AST node, for payload types.
                    const ASTNode* variant_node = nullptr;
                    {
                        std::string en = qualify_enum_name(arm->value.substr(0, dot), b),
                                    vn = arm->value.substr(dot + 1);
                        auto eit = b.known_enums.find(en);
                        if (eit != b.known_enums.end()) {
                            for (auto& vv : eit->second->children) {
                                if (vv && vv->kind == NodeKind::EnumVariant && vv->value == vn) {
                                    variant_node = vv.get(); break;
                                }
                            }
                        }
                    }
                    bool first_emitted = true;
                    for (size_t j = 0; j < binds.size(); j++) {
                        if (binds[j].empty() || binds[j] == "_") continue;
                        // Fresh IR name per binding occurrence (see
                        // IRBuilder::binding_aliases for why reusing the
                        // source name breaks when two probes in one
                        // function bind it to different payload types).
                        std::string ir_name = binds[j] + "__pb" + std::to_string(++b.probe_bind_counter);
                        std::string c = first_emitted ? cond : b.new_reg();
                        first_emitted = false;
                        b.emit(IROpcode::EnumMatch, c, {subj, ir_name, std::to_string(j)},
                               qualify_enum_name(arm->value.substr(0, dot), b) +
                                   arm->value.substr(dot),
                               arm->span.line);
                        SavedBind sb; sb.src = binds[j];
                        auto prev = b.var_types.find(binds[j]);
                        sb.had_type = prev != b.var_types.end();
                        if (sb.had_type) sb.prev_type = prev->second;
                        auto pa = b.binding_aliases.find(binds[j]);
                        sb.had_alias = pa != b.binding_aliases.end();
                        if (sb.had_alias) sb.prev_alias = pa->second;
                        saved_binds.push_back(sb);
                        b.binding_aliases[binds[j]] = ir_name;
                        // The binding takes the payload type of its
                        // field of the matched variant, for the duration
                        // of this arm — so `v.len()` on an
                        // `Option.Some(v)` whose payload is a Vec<int>
                        // is recognised as a Vec method. Restored after
                        // the arm so the name cannot outlive it.
                        if (variant_node && j < variant_node->children.size() &&
                            variant_node->children[j] && !variant_node->children[j]->extra.empty())
                            b.var_types[binds[j]] = variant_node->children[j]->extra;
                    }
                    if (first_emitted) {
                        // No bindings at all: still need the tag test.
                        b.emit(IROpcode::EnumMatch, cond, {subj, ""},
                               qualify_enum_name(arm->value.substr(0, dot), b) +
                                   arm->value.substr(dot), arm->span.line);
                    }
                    b.emit(IROpcode::BrCond, "", {cond, lbl_arm, lbl_next});
                    b.cur_blk = &b.cur_fn->new_block(lbl_arm);
                } else if (arm->value != "_") {
                    std::string cond = b.new_reg();
                    b.emit(IROpcode::Eq, cond, {subj, arm->value}, "==", arm->span.line);
                    b.emit(IROpcode::BrCond, "", {cond, lbl_arm, lbl_next});
                    b.cur_blk = &b.cur_fn->new_block(lbl_arm);
                } else {
                    b.cur_blk = &b.cur_fn->new_block(lbl_arm);
                }
                if (!arm->children.empty()) {
                    if (arm->children[0]->kind == NodeKind::Block)
                        lower_block(*arm->children[0], b);
                    else lower_expr(*arm->children[0], b);
                }
                for (auto sb = saved_binds.rbegin(); sb != saved_binds.rend(); ++sb) {
                    if (sb->had_type) b.var_types[sb->src] = sb->prev_type;
                    else              b.var_types.erase(sb->src);
                    if (sb->had_alias) b.binding_aliases[sb->src] = sb->prev_alias;
                    else               b.binding_aliases.erase(sb->src);
                }
                b.emit(IROpcode::Br, "", {lbl_end});
                b.cur_blk = &b.cur_fn->new_block(lbl_next);
            }
            b.cur_blk = &b.cur_fn->new_block(lbl_end);
            break;
        }

        case NodeKind::ExprStmt:
            if (!n.children.empty() && n.children[0])
                lower_expr(*n.children[0], b);
            break;

        case NodeKind::Block:
            lower_block(n, b);
            break;

        // Skip linkage/import stmts in IR
        case NodeKind::LinkStmt:
        case NodeKind::UseDecl:
            break;

        // unsafe { ... } is transparent to IR — lower the inner block
        // as if the unsafe wrapper weren't there at all.
        case NodeKind::UnsafeBlock:
            if (!n.children.empty() && n.children[0])
                lower_block(*n.children[0], b);
            break;

        // Capsule arena region (Lysogen Phase 2).
        case NodeKind::CapsuleBlock: {
            b.emit(IROpcode::CapsuleEnter, "", {}, n.value, n.span.line);
            b.capsule_depth++;
            if (!n.children.empty() && n.children[0])
                lower_block(*n.children[0], b);
            b.capsule_depth--;
            b.emit(IROpcode::CapsuleExit, "", {}, n.value, n.span.line);
            break;
        }

        // extern "C" pulse decls carry no body to lower here; they are
        // registered as external function declarations during the
        // top-level pass (see lower_top_level), so a bare statement-
        // position occurrence (e.g. inside a realm) is a no-op.
        case NodeKind::ExternDecl:
            break;

        default:
            b.emit(IROpcode::Nop, "", {}, "unknown_stmt", n.span.line);
            break;
    }
}

// ── Closures (Stage 4) ────────────────────────────────────────
// A lambda is lifted to a real IRFunction whose first parameter is
// the environment; captures are snapshot BY VALUE at creation into
// that environment (MakeClosure operands), and every copy of the
// closure value shares the one environment — so mutating a captured
// shadow persists across calls through any copy, while the original
// local is untouched. See include/xphage/fn_type.hpp for the type
// syntax and ir.hpp for the MakeClosure/CallClosure encoding.
//
// Module-level globals (flux or otherwise) are the exception:
// they are LIVE inside closures, not snapshot captures. They
// already have module storage every copy of the closure can
// reach, so sema listing one in a lambda's captures must not
// build an env slot for it — the body resolves the name to the
// global itself (matching the transpiler). A local, parameter or
// outer capture of the same name is a real capture and snapshots
// as usual.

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
};

static BuilderState save_state(IRBuilder& b) {
    return {b.cur_fn, b.cur_blk, b.var_types, b.binding_aliases,
            b.live_global_aliases, b.name_isolation, b.isolated_realm,
            b.loop_stack, b.scope_frames, b.self_is_ptr,
            b.capsule_depth, b.loop_capsule_depths};
}
static void restore_state(IRBuilder& b, BuilderState&& st) {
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
}

static std::string fresh_closure_name(IRBuilder& b, const char* base) {
    for (;;) {
        std::string nm = std::string(base) + "_" +
                         std::to_string(b.closure_counter++);
        bool taken = b.fn_ret_types.count(nm) > 0;
        for (auto& fn : b.mod.functions) if (fn.name == nm) taken = true;
        if (!taken) return nm;
    }
}

static std::string lower_lambda(const ASTNode& n, IRBuilder& b) {
    auto ft = n.attrs.find("fn_type");
    if (ft == n.attrs.end())
        throw std::runtime_error(
            "closure reached XIL lowering without a signature "
            "(semantic analysis should have annotated or rejected it)");
    const std::string fn_type = fntype::canonical(ft->second);
    std::vector<std::string> param_types;
    std::string ret_type;
    if (!fntype::split_fn_type(fn_type, param_types, ret_type))
        throw std::runtime_error("malformed closure type '" + fn_type + "'");
    auto all_captures = fntype::parse_captures(
        n.attrs.count("captures") ? n.attrs.at("captures") : "");
    for (auto& c : all_captures) c.second = fntype::strip_qualifiers(c.second);

    // Parameter names from the FieldDecl children (body is last).
    std::vector<std::string> param_names;
    for (size_t i = 0; i + 1 < n.children.size(); i++)
        if (n.children[i] && n.children[i]->kind == NodeKind::FieldDecl)
            param_names.push_back(n.children[i]->value);
    if (param_names.size() != param_types.size())
        throw std::runtime_error(
            "closure parameter count does not match its type '" +
            fn_type + "'");

    // Partition sema's capture list: a name that resolves to a
    // module-level global here — and is not shadowed by a local,
    // parameter or outer capture, and is not the closure's own
    // parameter — is live, not captured. It gets no env slot and
    // no MakeClosure operand; the body aliases it straight to the
    // qualified global (below). Everything else snapshots.
    std::vector<std::pair<std::string, std::string>> captures;
    // (bare name, qualified global, declared type)
    std::vector<std::tuple<std::string, std::string, std::string>> live_globals;
    for (auto& c : all_captures) {
        std::string qualified;
        if (c.first != "self" && !b.is_locally_bound(c.first) &&
            std::find(param_names.begin(), param_names.end(), c.first) ==
                param_names.end())
            qualified = b.resolve_module_global(c.first);
        if (!qualified.empty())
            live_globals.push_back({c.first, qualified, c.second});
        else
            captures.push_back(c);
    }

    // Capture values are read in the OUTER context, before the
    // lifted function's scope exists. Capturing `self` inside a
    // method snapshots *self (the receiver value), not the pointer.
    std::vector<std::string> capture_regs;
    for (auto& c : captures) {
        if (c.first == "self" && b.self_is_ptr) {
            std::string r = b.new_reg();
            b.emit(IROpcode::Load, r, {"%self"}, "", n.span.line);
            capture_regs.push_back(r);
        } else {
            capture_regs.push_back(lower_name_ref(c.first, b));
        }
    }

    // Environment parameter name must not collide with a capture or
    // parameter of the closure itself.
    std::string env_name = "_xp_env";
    auto name_taken = [&](const std::string& nm) {
        for (auto& c : captures) if (c.first == nm) return true;
        for (auto& g : live_globals) if (std::get<0>(g) == nm) return true;
        for (auto& pn : param_names) if (pn == nm) return true;
        return false;
    };
    while (name_taken(env_name)) env_name += "_";

    std::string lifted = fresh_closure_name(b, "xp_closure");
    std::vector<IRParam> params;
    {
        IRParam env;
        env.name = env_name;
        env.type = IRType::Ptr;
        env.type_name = "$env:";
        for (size_t i = 0; i < captures.size(); i++) {
            if (i) env.type_name += ";";
            env.type_name += captures[i].second;
        }
        params.push_back(std::move(env));
    }
    for (size_t i = 0; i < param_names.size(); i++) {
        IRParam prm;
        prm.name = param_names[i];
        prm.type = map_type(fntype::strip_qualifiers(param_types[i]));
        prm.type_name = preserved_type_name(prm.type, param_types[i]);
        params.push_back(std::move(prm));
    }
    IRType ret = map_type(fntype::strip_qualifiers(ret_type));

    BuilderState saved = save_state(b);
    b.var_types.clear();
    b.binding_aliases.clear();
    b.live_global_aliases.clear();
    b.name_isolation = false;
    b.loop_stack.clear();
    b.capsule_depth = 0;
    b.loop_capsule_depths.clear();
    b.scope_frames.clear();
    b.self_is_ptr = false;
    for (auto& c : captures) {
        b.binding_aliases[c.first] = c.first;  // env slot, by name
        b.var_types[c.first] = c.second;
    }
    for (auto& g : live_globals) {
        // Live global: every reference lowers to the qualified
        // global itself (%Geo::counter), so reads, writes and
        // method calls act on module storage. The declared type
        // is registered so method dispatch still resolves; the
        // global's own recorded type wins when it has one (the
        // capture type is the same declaration's, realm-qualified
        // here where the capture spelling may be bare).
        b.binding_aliases[std::get<0>(g)] = std::get<1>(g);
        b.live_global_aliases[std::get<0>(g)] = std::get<1>(g);
        auto git = b.global_types.find(std::get<1>(g));
        b.var_types[std::get<0>(g)] =
            git != b.global_types.end() && !git->second.empty()
                ? git->second : std::get<2>(g);
    }
    for (size_t i = 0; i < param_names.size(); i++)
        b.var_types[param_names[i]] =
            fntype::strip_qualifiers(param_types[i]);

    b.begin_function(lifted, ret, params, false,
                     preserved_type_name(ret, ret_type));
    b.cur_fn->captures = fntype::encode_captures(captures);
    if (!n.children.empty() && n.children.back()) {
        const ASTNode& body = *n.children.back();
        if (body.kind == NodeKind::Block) {
            lower_block(body, b);
            if (ret == IRType::Void)
                b.emit(IROpcode::Ret, "", {"void"}, "", n.span.line);
        } else if (ret == IRType::Void) {
            lower_expr(body, b);
            b.emit(IROpcode::Ret, "", {"void"}, "", n.span.line);
        } else {
            std::string v = lower_expr(body, b);
            b.emit(IROpcode::Ret, "", {v}, "", n.span.line);
        }
    } else if (ret == IRType::Void) {
        b.emit(IROpcode::Ret, "", {"void"}, "", n.span.line);
    }
    restore_state(b, std::move(saved));

    std::string r = b.new_reg();
    b.emit(IROpcode::MakeClosure, r, capture_regs,
           lifted + "\n" + fn_type + "\n" +
               fntype::encode_captures(captures),
           n.span.line);
    return r;
}

// A named pulse used as a closure value: a cached wrapper lifted
// function (environment ignored) that forwards to the pulse, then
// an ordinary MakeClosure with no captures. An associated function
// `Type::fn` was hoisted by lower_assoc_functions to the free
// function `Type__fn` (realm-qualified `Realm::Type__fn`).
static std::string lower_pulse_value(const ASTNode& n, IRBuilder& b) {
    const std::string fn_type =
        fntype::canonical(n.attrs.at("pulse_value"));
    std::string name = n.attrs.count("pulse_name")
                           ? n.attrs.at("pulse_name") : n.value;
    const bool assoc = n.attrs.count("pulse_kind") &&
                       n.attrs.at("pulse_kind") == "assoc";
    std::string target = name;
    if (assoc) {
        std::vector<std::string> segs;
        size_t pos = 0;
        while (true) {
            size_t cc = name.find("::", pos);
            if (cc == std::string::npos) { segs.push_back(name.substr(pos)); break; }
            segs.push_back(name.substr(pos, cc - pos));
            pos = cc + 2;
        }
        if (segs.size() >= 2) {
            target = "";
            for (size_t i = 0; i + 2 < segs.size(); i++)
                target += segs[i] + "::";
            target += segs[segs.size() - 2] + "__" + segs.back();
        }
    } else if (name.find("::") == std::string::npos) {
        auto uit = b.use_aliases.find(name);
        if (uit != b.use_aliases.end()) target = uit->second;
    }

    std::string key = target + "|" + fn_type;
    auto wit = b.pulse_value_wrappers.find(key);
    std::string wrapper;
    if (wit != b.pulse_value_wrappers.end()) {
        wrapper = wit->second;
    } else {
        std::vector<std::string> param_types;
        std::string ret_type;
        if (!fntype::split_fn_type(fn_type, param_types, ret_type))
            throw std::runtime_error("malformed closure type '" +
                                     fn_type + "'");
        wrapper = fresh_closure_name(b, "xp_pulse_value");
        std::vector<IRParam> params;
        {
            IRParam env;
            env.name = "_xp_env";
            env.type = IRType::Ptr;
            env.type_name = "$env:";
            params.push_back(std::move(env));
        }
        std::vector<std::string> arg_regs;
        for (size_t i = 0; i < param_types.size(); i++) {
            IRParam prm;
            prm.name = "_xp_a" + std::to_string(i);
            prm.type = map_type(fntype::strip_qualifiers(param_types[i]));
            prm.type_name = preserved_type_name(prm.type, param_types[i]);
            params.push_back(std::move(prm));
            arg_regs.push_back("%_xp_a" + std::to_string(i));
        }
        IRType ret = map_type(fntype::strip_qualifiers(ret_type));
        BuilderState saved = save_state(b);
        b.begin_function(wrapper, ret, params, false,
                         preserved_type_name(ret, ret_type));
        std::string r = b.new_reg();
        b.emit(IROpcode::Call, r, arg_regs, target, n.span.line);
        if (ret == IRType::Void) b.emit(IROpcode::Ret, "", {"void"});
        else b.emit(IROpcode::Ret, "", {r});
        restore_state(b, std::move(saved));
        b.pulse_value_wrappers[key] = wrapper;
    }
    std::string r = b.new_reg();
    b.emit(IROpcode::MakeClosure, r, {}, wrapper + "\n" + fn_type + "\n",
           n.span.line);
    return r;
}

// ── Proof-based bounds-check elimination (Lysogen Phase 5) ────
// A $coll:get / $collptr:get (Vec index read) is rewritten to
// the *_unchecked form only when this pass PROVES
// 0 <= index < len(vec) at that point; otherwise the checked
// form — and its panic contract — stays. No proof, no removal.
//
// Proof sources (all conservative, intra-procedural):
//   * a dominating guard compare against $coll:len of the same
//     vec identity (`if i >= v.len() { return } ... v[i]`,
//     `while i < v.len() { v[i] }`), combined with a lower-bound
//     guard (`i < 0` early-return) or a non-negative index
//     (constant, len(), or a slot only ever stored non-negative
//     values such as a counted loop variable);
//   * an earlier checked get of the same (vec, index) pair on
//     every path (the check that already succeeded is the proof).
// Identities normalise field accesses: two gep/gepaddr temps of
// `w.slots` are the same vec, two gep temps of `h.index` the
// same index. Facts are killed by a store to the index/vec (or
// a field of either), by a shrinking container operation
// (pop/remove_at/clear), and by capsule exit. Calls kill
// selectively (summary survival): a call to a known pulse whose
// summary proves it cannot mutate globals keeps facts about
// caller locals, except facts about identities passed by
// ref/mut_ref; unknown/extern/closure calls kill everything.
// Loop check propagation (Gupta; Wuerthinger et al.): a counted
// loop guard `k < 100` plus a dominating `100 <= v.len()` proof
// (or a checked v[99]) eliminates v[k] inside the loop — the
// check is hoisted into the two dominating facts, and the
// panic contract is preserved exactly. push/set keep the upper
// fact: len only grows or stays. The analysis is a
// must-analysis over the block CFG (intersection at joins), so
// a fact holds only when every path establishes it.
namespace bce {

using Pair = std::pair<std::string, std::string>; // (index id, vec id)
struct Facts {
    std::set<Pair> upper;        // index < len(vec)
    std::set<std::string> lower; // index >= 0
    // Loop check propagation: index < bound (counted-loop guard)
    // and len(vec) >= n (dominating length proof). Together with
    // bound <= n they prove index < len(vec) inside the loop.
    std::set<std::pair<std::string, long long>> below;
    std::set<std::pair<std::string, long long>> len_at_least;
    bool operator==(const Facts& o) const {
        return upper == o.upper && lower == o.lower &&
               below == o.below && len_at_least == o.len_at_least;
    }
    void clear_all() {
        upper.clear(); lower.clear();
        below.clear(); len_at_least.clear();
    }
};

// Per-pulse summary for fact survival across calls: whether the
// callee may mutate global storage (transitively), and which
// parameters alias caller storage (ref/mut_ref).
struct FnSummary {
    bool known = false;
    bool mutates_globals = true;
    bool kills_all = false; // e.g. unbalanced capsule exit
    std::vector<char> param_ref;
};
static bool is_pure_callee(const std::string& name) {
    static const std::set<std::string> kPure = {
        "$cast", "iter_has_next", "xp_to_string",
        "xp_str_len", "xp_str_char_len_at", "panic"};
    return kPure.count(name) > 0;
}
struct ModuleFacts {
    std::unordered_map<std::string, FnSummary> fns;
    std::set<std::string> globals;
};

static bool is_reg(const std::string& s) {
    return !s.empty() && s[0] == '%';
}
static std::string reg_name(const std::string& s) {
    return is_reg(s) ? s.substr(1) : s;
}
static bool parse_const(const std::string& s, long long& v) {
    if (s.empty() || is_reg(s)) return false;
    char* end = nullptr;
    v = std::strtoll(s.c_str(), &end, 10);
    return end && *end == '\0';
}
static bool coll_method(const std::string& extra, std::string& method) {
    if (extra.compare(0, 6, "$coll:") == 0) {
        method = extra.substr(6);
        return true;
    }
    if (extra.compare(0, 9, "$collptr:") == 0) {
        method = extra.substr(9);
        return true;
    }
    return false;
}

struct FnFacts {
    // reg name -> identity (field temps fold to base.field)
    std::unordered_map<std::string, std::string> ident;
    // temp reg name -> defining instruction (for len/compare/add)
    std::unordered_map<std::string, const IRInstr*> def;
    std::set<std::string> nonneg; // identities proven >= 0

    std::string id_of(const std::string& operand) const {
        if (!is_reg(operand)) return operand;
        auto it = ident.find(reg_name(operand));
        return it != ident.end() ? it->second : reg_name(operand);
    }
    // Vec identity when `operand` is a $coll:len result temp.
    bool len_vec(const std::string& operand, std::string& vec) const {
        if (!is_reg(operand)) return false;
        auto it = def.find(reg_name(operand));
        if (it == def.end() || it->second->op != IROpcode::Call)
            return false;
        std::string m;
        if (!coll_method(it->second->extra, m)) return false;
        if (m != "len" && m != "size") return false;
        // Only a Vec length bounds an index; Map/Set len does not
        // prove anything about a key lookup.
        if (it->second->ty.compare(0, 4, "Vec<") != 0) return false;
        if (it->second->operands.empty()) return false;
        vec = id_of(it->second->operands[0]);
        return true;
    }
    bool operand_nonneg(const std::string& operand) const {
        long long v;
        if (parse_const(operand, v)) return v >= 0;
        if (!is_reg(operand)) return false;
        if (nonneg.count(id_of(operand))) return true;
        std::string vec;
        return len_vec(operand, vec);
    }
};

static void kill_id(Facts& f, const std::string& id) {
    for (auto it = f.upper.begin(); it != f.upper.end();) {
        const std::string& idx = it->first;
        const std::string& vec = it->second;
        bool hit = idx == id || vec == id ||
                   idx.compare(0, id.size() + 1, id + ".") == 0 ||
                   vec.compare(0, id.size() + 1, id + ".") == 0;
        if (hit) it = f.upper.erase(it);
        else ++it;
    }
    for (auto it = f.lower.begin(); it != f.lower.end();) {
        if (*it == id ||
            it->compare(0, id.size() + 1, id + ".") == 0)
            it = f.lower.erase(it);
        else ++it;
    }
    for (auto it = f.below.begin(); it != f.below.end();) {
        if (it->first == id ||
            it->first.compare(0, id.size() + 1, id + ".") == 0)
            it = f.below.erase(it);
        else ++it;
    }
    for (auto it = f.len_at_least.begin();
         it != f.len_at_least.end();) {
        if (it->first == id ||
            it->first.compare(0, id.size() + 1, id + ".") == 0)
            it = f.len_at_least.erase(it);
        else ++it;
    }
}
static std::string fact_root(const std::string& id) {
    size_t cut = id.find('.');
    return cut == std::string::npos ? id : id.substr(0, cut);
}
static void kill_global_facts(Facts& f, const ModuleFacts& mf) {
    for (auto it = f.upper.begin(); it != f.upper.end();)
        if (mf.globals.count(fact_root(it->first)) ||
            mf.globals.count(fact_root(it->second)))
            it = f.upper.erase(it);
        else ++it;
    for (auto it = f.lower.begin(); it != f.lower.end();)
        if (mf.globals.count(fact_root(*it))) it = f.lower.erase(it);
        else ++it;
    for (auto it = f.below.begin(); it != f.below.end();)
        if (mf.globals.count(fact_root(it->first)))
            it = f.below.erase(it);
        else ++it;
    for (auto it = f.len_at_least.begin();
         it != f.len_at_least.end();)
        if (mf.globals.count(fact_root(it->first)))
            it = f.len_at_least.erase(it);
        else ++it;
}

// Apply one instruction's effect to `f`. When `mark` is set, a
// proven get is rewritten in place and counted.
static void transfer(const FnFacts& ff, const ModuleFacts& mf,
                     IRInstr& ins, Facts& f,
                     bool mark, int& eliminated, int& total) {
    std::string method;
    bool is_coll = ins.op == IROpcode::Call &&
                   coll_method(ins.extra, method);
    if (is_coll && (method == "get" || method == "at") &&
        ins.ty.compare(0, 4, "Vec<") == 0 &&
        ins.operands.size() >= 2) {
        std::string vec = ff.id_of(ins.operands[0]);
        std::string idx = ff.id_of(ins.operands[1]);
        long long cv;
        bool idx_const = parse_const(ins.operands[1], cv);
        bool lower = ff.operand_nonneg(ins.operands[1]) ||
                     f.lower.count(idx) > 0;
        bool upper = f.upper.count({idx, vec}) > 0;
        if (!upper) {
            // Counted-loop propagation: idx < bound and
            // len(vec) >= bound prove idx < len(vec).
            for (auto& b : f.below) {
                if (b.first != idx) continue;
                for (auto& la : f.len_at_least)
                    if (la.first == vec && la.second >= b.second)
                        upper = true;
            }
        }
        if (mark) {
            total++;
            if (lower && upper && !idx_const) {
                ins.extra += "_unchecked";
                eliminated++;
            } else if (lower && upper && idx_const && cv >= 0) {
                ins.extra += "_unchecked";
                eliminated++;
            }
        }
        // The checked get itself proves the pair from here on
        // (execution only continues past it when in bounds).
        if (!idx_const) {
            f.upper.insert({idx, vec});
            f.lower.insert(idx);
        } else if (cv >= 0) {
            f.len_at_least.insert({vec, cv + 1});
        }
        return;
    }
    if (is_coll) {
        // Pure reads keep every fact. push/add/set keep the
        // upper fact (len grows or is unchanged); shrinking
        // operations kill facts about that vec.
        if (method == "len" || method == "size" ||
            method == "is_empty" || method == "has" ||
            method == "get_or" || method == "keys" ||
            method == "values" || method == "to_vec" ||
            method == "push" || method == "add" ||
            method == "reserve" ||
            method == "set" || method == "get_unchecked" ||
            method == "at_unchecked" || method == "get" ||
            method == "at")
            return;
        if (!ins.operands.empty())
            kill_id(f, ff.id_of(ins.operands[0]));
        return;
    }
    switch (ins.op) {
        case IROpcode::Store:
            if (ins.operands.size() == 2)
                kill_id(f, ff.id_of(ins.operands[1]));
            break;
        case IROpcode::Call:
        case IROpcode::TailCall: {
            // Summary survival: a known pulse that cannot
            // mutate globals keeps facts about caller locals;
            // facts about ref/mut_ref arguments die (the callee
            // aliases that storage), as do global facts when
            // the callee may mutate globals. Unknown, extern
            // and signature-only callees kill everything.
            if (is_pure_callee(ins.extra)) break;
            auto it = mf.fns.find(ins.extra);
            if (it == mf.fns.end() || !it->second.known ||
                it->second.kills_all) {
                f.clear_all();
                break;
            }
            const FnSummary& sum = it->second;
            for (size_t i = 0; i < sum.param_ref.size() &&
                               i < ins.operands.size(); i++)
                if (sum.param_ref[i])
                    kill_id(f, ff.id_of(ins.operands[i]));
            if (sum.mutates_globals) kill_global_facts(f, mf);
            break;
        }
        case IROpcode::CallClosure:
        case IROpcode::CapsuleExit:
            // Unknown aliasing / arena release.
            f.clear_all();
            break;
        default:
            break;
    }
}

// Edge facts from a block-final brcond on a compare: what the
// true/false successor may assume.
static void edge_facts(const FnFacts& ff, const IRBlock& blk,
                       Facts& on_true, Facts& on_false) {
    if (blk.instrs.empty()) return;
    const IRInstr& last = blk.instrs.back();
    if (last.op != IROpcode::BrCond || last.operands.empty()) return;
    if (!is_reg(last.operands[0])) return;
    auto it = ff.def.find(reg_name(last.operands[0]));
    if (it == ff.def.end()) return;
    const IRInstr& cmp = *it->second;
    if (cmp.operands.size() != 2) return;
    const std::string& a = cmp.operands[0];
    const std::string& b = cmp.operands[1];
    std::string vec;
    // index ? len(vec)
    auto upper_on = [&](bool true_branch, const std::string& idx_op,
                        const std::string& vec_id) {
        long long cv;
        if (parse_const(idx_op, cv)) return;
        (true_branch ? on_true : on_false)
            .upper.insert({ff.id_of(idx_op), vec_id});
    };
    if (ff.len_vec(b, vec)) {
        if (cmp.op == IROpcode::Lt) upper_on(true, a, vec);
        else if (cmp.op == IROpcode::Ge) upper_on(false, a, vec);
    } else if (ff.len_vec(a, vec)) {
        if (cmp.op == IROpcode::Gt) upper_on(true, b, vec);
        else if (cmp.op == IROpcode::Le) upper_on(false, b, vec);
    }
    // index ? 0  (lower bound)
    long long cv;
    auto lower_on = [&](bool true_branch, const std::string& idx_op) {
        long long c;
        if (parse_const(idx_op, c)) return;
        (true_branch ? on_true : on_false).lower.insert(ff.id_of(idx_op));
    };
    if (parse_const(b, cv) && cv == 0) {
        if (cmp.op == IROpcode::Ge) lower_on(true, a);
        else if (cmp.op == IROpcode::Lt) lower_on(false, a);
    } else if (parse_const(a, cv) && cv == 0) {
        if (cmp.op == IROpcode::Le) lower_on(true, b);
        else if (cmp.op == IROpcode::Gt) lower_on(false, b);
    }
    // Counted-loop guard: index < bound on one edge.
    auto below_on = [&](bool true_branch, const std::string& idx_op,
                        long long bound) {
        long long c;
        if (parse_const(idx_op, c)) return;
        (true_branch ? on_true : on_false)
            .below.insert({ff.id_of(idx_op), bound});
    };
    if (parse_const(b, cv)) {
        if (cmp.op == IROpcode::Lt) below_on(true, a, cv);
        else if (cmp.op == IROpcode::Le) below_on(true, a, cv + 1);
        else if (cmp.op == IROpcode::Ge) below_on(false, a, cv);
        else if (cmp.op == IROpcode::Gt) below_on(false, a, cv + 1);
    } else if (parse_const(a, cv)) {
        if (cmp.op == IROpcode::Gt) below_on(true, b, cv);
        else if (cmp.op == IROpcode::Ge) below_on(true, b, cv + 1);
        else if (cmp.op == IROpcode::Le) below_on(false, b, cv);
        else if (cmp.op == IROpcode::Lt) below_on(false, b, cv + 1);
    }
    // Dominating length proof: len(vec) >= n on one edge.
    auto len_on = [&](bool true_branch, const std::string& vec_id,
                      long long n) {
        if (n <= 0) return;
        (true_branch ? on_true : on_false)
            .len_at_least.insert({vec_id, n});
    };
    std::string vec2;
    if (ff.len_vec(b, vec2) && parse_const(a, cv)) {
        // cv ? len(vec)
        if (cmp.op == IROpcode::Le) len_on(true, vec2, cv);
        else if (cmp.op == IROpcode::Lt) len_on(true, vec2, cv + 1);
        else if (cmp.op == IROpcode::Gt) len_on(false, vec2, cv);
        else if (cmp.op == IROpcode::Ge) len_on(false, vec2, cv + 1);
    } else if (ff.len_vec(a, vec2) && parse_const(b, cv)) {
        // len(vec) ? cv
        if (cmp.op == IROpcode::Ge) len_on(true, vec2, cv);
        else if (cmp.op == IROpcode::Gt) len_on(true, vec2, cv + 1);
        else if (cmp.op == IROpcode::Lt) len_on(false, vec2, cv);
        else if (cmp.op == IROpcode::Le) len_on(false, vec2, cv + 1);
    }
}

static void run_function(IRFunction& fn, const ModuleFacts& mf,
                         int& eliminated, int& total) {
    if (fn.blocks.empty()) return;
    FnFacts ff;
    for (auto& p : fn.params) ff.ident[p.name] = p.name;
    for (auto& blk : fn.blocks)
        for (auto& ins : blk.instrs) {
            if (!ins.dest.empty() && is_reg(ins.dest))
                ff.def[reg_name(ins.dest)] = &ins;
            if ((ins.op == IROpcode::GEP || ins.op == IROpcode::GEPAddr) &&
                !ins.dest.empty() && !ins.operands.empty())
                ff.ident[reg_name(ins.dest)] =
                    ff.id_of(ins.operands[0]) + "." + ins.extra;
        }
    // Non-negative identities: a slot is >= 0 when EVERY store
    // to it stores a provably non-negative value (constant,
    // len(), non-negative slot, or non-negative + constant).
    // Must-analysis: start optimistic, drop on any bad store.
    {
        std::set<std::string> cand;
        for (auto& blk : fn.blocks)
            for (auto& ins : blk.instrs)
                if (ins.op == IROpcode::Store && ins.operands.size() == 2 &&
                    is_reg(ins.operands[1]))
                    cand.insert(ff.id_of(ins.operands[1]));
        ff.nonneg = cand;
        auto src_nonneg = [&](const std::string& src) {
            if (ff.operand_nonneg(src)) return true;
            if (!is_reg(src)) return false;
            auto it = ff.def.find(reg_name(src));
            if (it == ff.def.end()) return false;
            const IRInstr& d = *it->second;
            if (d.op == IROpcode::Add && d.operands.size() == 2) {
                long long v;
                if (parse_const(d.operands[1], v) && v >= 0 &&
                    ff.operand_nonneg(d.operands[0])) return true;
                if (parse_const(d.operands[0], v) && v >= 0 &&
                    ff.operand_nonneg(d.operands[1])) return true;
            }
            return false;
        };
        bool changed = true;
        while (changed) {
            changed = false;
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs) {
                    if (ins.op != IROpcode::Store ||
                        ins.operands.size() != 2) continue;
                    std::string dst = ff.id_of(ins.operands[1]);
                    if (!ff.nonneg.count(dst)) continue;
                    // Compound store dst += k keeps non-negativity
                    // for k >= 0; other compounds do not.
                    bool ok;
                    if (ins.extra == "+=") {
                        long long v;
                        ok = parse_const(ins.operands[0], v) && v >= 0;
                    } else if (ins.extra == "-=" || ins.extra == "*=" ||
                               ins.extra == "/=" || ins.extra == "%=" ||
                               ins.extra == "&=" || ins.extra == "|=" ||
                               ins.extra == "^=" || ins.extra == "<<=" ||
                               ins.extra == ">>=") {
                        ok = false;
                    } else {
                        ok = src_nonneg(ins.operands[0]);
                    }
                    if (!ok) {
                        ff.nonneg.erase(dst);
                        changed = true;
                    }
                }
        }
        // A slot never stored to in this function (parameter,
        // field) is not proven: cand only held stored slots,
        // but a stored slot whose identity is a field of a
        // parameter could be mutated by a callee between guard
        // and get — call invalidation covers that. A slot with
        // no store at all never entered cand.
    }
    // CFG + must-analysis.
    int nb = (int)fn.blocks.size();
    std::unordered_map<std::string, int> blk_idx;
    for (int i = 0; i < nb; i++) blk_idx[fn.blocks[i].label] = i;
    struct Edge { int from; bool is_true; bool is_cond; };
    std::vector<std::vector<Edge>> preds(nb);
    for (int i = 0; i < nb; i++) {
        for (auto& ins : fn.blocks[i].instrs) {
            // Only the first terminator is a real edge: lowering
            // emits unreachable instructions after a ret (the
            // join br of an if whose arm returned), and treating
            // that br as a path would intersect away the guard
            // fact the returning arm never reaches the join with.
            if (ins.op == IROpcode::Ret) break;
            if (ins.op == IROpcode::Br && !ins.operands.empty()) {
                auto it = blk_idx.find(ins.operands[0]);
                if (it != blk_idx.end())
                    preds[it->second].push_back({i, true, false});
            } else if (ins.op == IROpcode::BrCond &&
                       ins.operands.size() >= 3) {
                auto t = blk_idx.find(ins.operands[1]);
                auto f = blk_idx.find(ins.operands[2]);
                if (t != blk_idx.end())
                    preds[t->second].push_back({i, true, true});
                if (f != blk_idx.end())
                    preds[f->second].push_back({i, false, true});
            }
            if (ins.op == IROpcode::Br || ins.op == IROpcode::BrCond)
                break;
        }
        // Fall-through to the next block when no terminator.
        bool has_term = false;
        for (auto& ins : fn.blocks[i].instrs)
            if (ins.op == IROpcode::Br || ins.op == IROpcode::BrCond ||
                ins.op == IROpcode::Ret)
                has_term = true;
        if (!has_term && i + 1 < nb)
            preds[i + 1].push_back({i, true, false});
    }
    // Universe for the optimistic initialisation.
    Facts universe;
    {
        std::set<std::string> idxs, vecs;
        std::set<long long> bounds;
        for (auto& blk : fn.blocks)
            for (auto& ins : blk.instrs) {
                std::string m;
                if (ins.op == IROpcode::Call &&
                    coll_method(ins.extra, m) &&
                    (m == "get" || m == "at") &&
                    ins.operands.size() >= 2) {
                    universe.upper.insert({ff.id_of(ins.operands[1]),
                                           ff.id_of(ins.operands[0])});
                    universe.lower.insert(ff.id_of(ins.operands[1]));
                    idxs.insert(ff.id_of(ins.operands[1]));
                    vecs.insert(ff.id_of(ins.operands[0]));
                    long long c;
                    if (parse_const(ins.operands[1], c))
                        bounds.insert(c + 1);
                }
                if ((ins.op == IROpcode::Lt || ins.op == IROpcode::Le ||
                     ins.op == IROpcode::Gt || ins.op == IROpcode::Ge) &&
                    ins.operands.size() == 2) {
                    long long c;
                    if (parse_const(ins.operands[0], c)) {
                        bounds.insert(c); bounds.insert(c + 1);
                    }
                    if (parse_const(ins.operands[1], c)) {
                        bounds.insert(c); bounds.insert(c + 1);
                    }
                }
            }
        for (auto& i : idxs)
            for (long long b : bounds) universe.below.insert({i, b});
        for (auto& v : vecs)
            for (long long b : bounds)
                universe.len_at_least.insert({v, b});
    }
    std::vector<Facts> entry(nb, universe), exit_f(nb, universe);
    entry[0] = Facts{};
    auto intersect = [](const Facts& a, const Facts& b) {
        Facts r;
        for (auto& p : a.upper) if (b.upper.count(p)) r.upper.insert(p);
        for (auto& s : a.lower) if (b.lower.count(s)) r.lower.insert(s);
        for (auto& p : a.below) if (b.below.count(p)) r.below.insert(p);
        for (auto& p : a.len_at_least)
            if (b.len_at_least.count(p)) r.len_at_least.insert(p);
        return r;
    };
    for (int iter = 0; iter < 100; iter++) {
        bool changed = false;
        for (int i = 0; i < nb; i++) {
            if (i != 0 && !preds[i].empty()) {
                Facts acc;
                bool first = true;
                for (auto& e : preds[i]) {
                    Facts ef = exit_f[e.from];
                    if (e.is_cond) {
                        Facts on_true, on_false;
                        edge_facts(ff, fn.blocks[e.from], on_true, on_false);
                        const Facts& add = e.is_true ? on_true : on_false;
                        ef.upper.insert(add.upper.begin(), add.upper.end());
                        ef.lower.insert(add.lower.begin(), add.lower.end());
                        ef.below.insert(add.below.begin(), add.below.end());
                        ef.len_at_least.insert(add.len_at_least.begin(),
                                               add.len_at_least.end());
                    }
                    acc = first ? ef : intersect(acc, ef);
                    first = false;
                }
                if (!(acc == entry[i])) { entry[i] = acc; changed = true; }
            }
            Facts f = entry[i];
            int dummy_e = 0, dummy_t = 0;
            for (auto& ins : fn.blocks[i].instrs)
                transfer(ff, mf, ins, f, false, dummy_e, dummy_t);
            if (!(f == exit_f[i])) { exit_f[i] = f; changed = true; }
        }
        if (!changed) break;
    }
    // Marking pass with the converged entry facts.
    for (int i = 0; i < nb; i++) {
        Facts f = entry[i];
        for (auto& ins : fn.blocks[i].instrs)
            transfer(ff, mf, ins, f, true, eliminated, total);
    }
}

} // namespace bce

static bce::ModuleFacts compute_module_facts(IRModule& mod) {
    bce::ModuleFacts mf;
    for (auto& g : mod.globals) mf.globals.insert(g.name);
    static const std::set<std::string> kMutating = {
        "push", "pop", "set", "clear", "remove", "remove_at",
        "reserve", "add", "insert", "sort", "reverse"};
    std::unordered_map<std::string, IRFunction*> by_name;
    for (auto& fn : mod.functions) by_name[fn.name] = &fn;
    for (auto& fn : mod.functions) {
        bce::FnSummary sum;
        sum.known = !fn.blocks.empty();
        sum.mutates_globals = false;
        for (auto& p : fn.params)
            sum.param_ref.push_back(
                (p.type_name.rfind("ref ", 0) == 0 ||
                 p.type_name.rfind("mut_ref ", 0) == 0) ? 1 : 0);
        if (sum.known) {
            // Identity roots, mirroring FnFacts.
            std::unordered_map<std::string, std::string> ident;
            std::set<std::string> params;
            for (auto& p : fn.params) {
                ident[p.name] = p.name;
                params.insert(p.name);
            }
            auto id_of = [&](const std::string& op) {
                if (!bce::is_reg(op)) return op;
                auto it = ident.find(bce::reg_name(op));
                return it == ident.end() ? bce::reg_name(op)
                                         : it->second;
            };
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs)
                    if ((ins.op == IROpcode::GEP ||
                         ins.op == IROpcode::GEPAddr) &&
                        !ins.dest.empty() && !ins.operands.empty())
                        ident[bce::reg_name(ins.dest)] =
                            id_of(ins.operands[0]) + "." + ins.extra;
            int capsule_depth = 0;
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs) {
                    if (ins.op == IROpcode::CapsuleEnter)
                        capsule_depth++;
                    else if (ins.op == IROpcode::CapsuleExit) {
                        if (--capsule_depth < 0) sum.kills_all = true;
                    } else if (ins.op == IROpcode::Store &&
                               ins.operands.size() == 2) {
                        std::string root =
                            bce::fact_root(id_of(ins.operands[1]));
                        if (mf.globals.count(root))
                            sum.mutates_globals = true;
                        // A store through an unknown root (call
                        // result, deref) may reach a global.
                        else if (!params.count(root) &&
                                 ident.find(root) == ident.end() &&
                                 root.rfind("$", 0) != 0 &&
                                 id_of(ins.operands[1]).find('.') !=
                                     std::string::npos)
                            sum.mutates_globals = true;
                    } else if (ins.op == IROpcode::CallClosure) {
                        sum.mutates_globals = true;
                    } else if (ins.op == IROpcode::Call ||
                               ins.op == IROpcode::TailCall) {
                        std::string m;
                        if (bce::coll_method(ins.extra, m)) {
                            if (kMutating.count(m) &&
                                !ins.operands.empty()) {
                                std::string root = bce::fact_root(
                                    id_of(ins.operands[0]));
                                if (mf.globals.count(root))
                                    sum.mutates_globals = true;
                            }
                        } else if (!bce::is_pure_callee(ins.extra) &&
                                   !by_name.count(ins.extra)) {
                            sum.mutates_globals = true;
                        }
                    }
                }
        }
        mf.fns[fn.name] = sum;
    }
    // Transitive closure over the call graph.
    bool changed = true;
    while (changed) {
        changed = false;
        for (auto& fn : mod.functions) {
            auto& sum = mf.fns[fn.name];
            if (!sum.known) continue;
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs) {
                    if (ins.op != IROpcode::Call &&
                        ins.op != IROpcode::TailCall) continue;
                    auto it = mf.fns.find(ins.extra);
                    if (it == mf.fns.end()) continue;
                    if ((it->second.mutates_globals ||
                         !it->second.known) &&
                        !sum.mutates_globals) {
                        sum.mutates_globals = true;
                        changed = true;
                    }
                    if (it->second.kills_all && !sum.kills_all) {
                        sum.kills_all = true;
                        changed = true;
                    }
                }
        }
    }
    return mf;
}

static void eliminate_proven_bounds_checks(IRModule& mod) {
    int eliminated = 0, total = 0;
    bce::ModuleFacts mf = compute_module_facts(mod);
    for (auto& fn : mod.functions)
        bce::run_function(fn, mf, eliminated, total);
    mod.meta["bce_eliminated"] = std::to_string(eliminated);
    mod.meta["bce_total_gets"] = std::to_string(total);
}


// ── Module lowering ───────────────────────────────────────────
IRModule lower_to_ir(const Program& ast, const std::string& module_name) {
    IRBuilder builder(module_name);

    // Pre-pass: collect every `use Realm::member` alias in the whole
    // program (including inside nested realms, though `use` normally
    // appears at top level) before any real lowering happens, so
    // Identifier lowering can always resolve an alias regardless of
    // where `use` appears relative to its call sites.
    std::function<void(const ASTNodePtr&)> collect_uses;
    collect_uses = [&](const ASTNodePtr& node) {
        if (!node) return;
        if (node->kind == NodeKind::UseDecl) {
            const std::string& path = node->value;
            bool is_wildcard = path.size() >= 3 && path.substr(path.size()-3) == "::*";
            if (!is_wildcard) {
                size_t last = path.rfind("::");
                if (last != std::string::npos) {
                    std::string bare = path.substr(last + 2);
                    if (!bare.empty()) builder.use_aliases[bare] = path;
                }
            }
            // Wildcard `use Realm::*` isn't resolvable without a full
            // symbol table of the realm's members at this point in
            // lowering; left unhandled here deliberately rather than
            // guessed at, since a wrong guess (e.g. silently matching
            // the wrong overload) is worse than a clear compile error
            // pointing at the missing qualification.
        }
        for (auto& c : node->children) collect_uses(c);
    };
    for (auto& top : ast) collect_uses(top);

    // Pre-pass: record every `enum Name { ... }` declaration in the
    // whole program (walking into realms too, since an enum can be
    // declared inside one) before any expression lowering happens —
    // see IRBuilder::known_enums for why this needs to run first.
    {
        std::vector<std::string> tp;
        std::function<void(const ASTNodePtr&)> collect_types;
        collect_types = [&](const ASTNodePtr& node) {
            if (!node) return;
            if ((node->kind == NodeKind::ForgeDecl ||
                 node->kind == NodeKind::EnumDecl) && !node->value.empty()) {
                std::string q;
                for (auto& r : tp) q += r + "::";
                builder.known_types.insert(node->value);
                builder.known_types.insert(q + node->value);
            }
            const bool is_realm = node->kind == NodeKind::RealmDecl;
            if (is_realm) tp.push_back(node->value);
            for (auto& c : node->children) collect_types(c);
            if (is_realm) tp.pop_back();
        };
        for (auto& top : ast) collect_types(top);
    }
    std::vector<std::string> enum_realm_path;
    std::function<void(const ASTNodePtr&)> collect_enums;
    collect_enums = [&](const ASTNodePtr& node) {
        if (!node) return;
        if (node->kind == NodeKind::EnumDecl && !node->value.empty()) {
            if (builder.known_enums.find(node->value) == builder.known_enums.end())
                builder.known_enums[node->value] = node;
            if (!enum_realm_path.empty()) {
                std::string q;
                for (auto& r : enum_realm_path) q += r + "::";
                builder.known_enums[q + node->value] = node;
            }
        }
        if ((node->kind == NodeKind::ConstDecl || node->kind == NodeKind::AtomDecl ||
             node->kind == NodeKind::ShadowDecl || node->kind == NodeKind::FluxDecl ||
             node->kind == NodeKind::GlobalDecl) && !node->value.empty()) {
            std::string q;
            for (auto& r : enum_realm_path) q += r + "::";
            if (!q.empty()) builder.known_globals.insert(q + node->value);
            std::string gt = node->kind == NodeKind::GlobalDecl
                                 ? std::string("str")
                                 : builder.qualify_type(
                                       node->extra,
                                       q.empty() ? q : q.substr(0, q.size() - 2));
            if (!gt.empty()) {
                builder.global_types[q + node->value] = gt;
                if (!builder.global_types.count(node->value))
                    builder.global_types[node->value] = gt;
            }
        }
        if ((node->kind == NodeKind::PulseDecl || node->kind == NodeKind::AsyncPulseDecl ||
             node->kind == NodeKind::ExternDecl) &&
            !node->value.empty()) {
            builder.known_fns.insert(node->value);
            std::string q;
            for (auto& r : enum_realm_path) q += r + "::";
            if (!q.empty()) builder.known_fns.insert(q + node->value);
            if (!node->extra2.empty()) {
                std::string rt = builder.qualify_type(
                    node->extra2, q.empty() ? q : q.substr(0, q.size() - 2));
                builder.fn_ret_types[node->value] = rt;
                if (!q.empty()) builder.fn_ret_types[q + node->value] = rt;
            }
        }
        const bool is_realm = node->kind == NodeKind::RealmDecl;
        if (is_realm) enum_realm_path.push_back(node->value);
        for (auto& c : node->children) collect_enums(c);
        if (is_realm) enum_realm_path.pop_back();
    };
    for (auto& top : ast) collect_enums(top);

    // Pre-pass: the module-level globals (see
    // IRBuilder::module_globals). Only declarations at module or
    // realm scope count — a local atom/shadow/flux inside a pulse
    // is not global storage, however the global_types walk above
    // records it — so this walk descends into realms (and a
    // top-level unsafe block, which lower_top re-dispatches) and
    // nowhere else. The atom/shadow rule mirrors sema's
    // is_global_storage: scalar/str type, pure-literal or absent
    // initializer; flux/const/global always have real storage.
    {
        std::function<bool(const ASTNodePtr&)> pure_literal =
            [&](const ASTNodePtr& e) -> bool {
            if (!e) return true;
            switch (e->kind) {
                case NodeKind::IntLit: case NodeKind::FloatLit:
                case NodeKind::BoolLit: case NodeKind::StringLit:
                case NodeKind::CharLit: case NodeKind::NullLit:
                    return true;
                case NodeKind::UnaryOp:
                    return !e->children.empty() && pure_literal(e->children[0]);
                case NodeKind::BinaryOp:
                    return e->children.size() == 2 &&
                           pure_literal(e->children[0]) &&
                           pure_literal(e->children[1]);
                default:
                    return false;
            }
        };
        std::function<void(const ASTNodePtr&, const std::string&)>
            collect_module_globals;
        collect_module_globals = [&](const ASTNodePtr& node,
                                     const std::string& prefix) {
            if (!node || node->value.empty()) {
                if (node && node->kind == NodeKind::UnsafeBlock &&
                    !node->children.empty() && node->children[0])
                    for (auto& inner : node->children[0]->children)
                        collect_module_globals(inner, prefix);
                return;
            }
            switch (node->kind) {
                case NodeKind::RealmDecl: {
                    std::string inner = prefix.empty()
                        ? node->value : prefix + "::" + node->value;
                    for (auto& c : node->children)
                        collect_module_globals(c, inner);
                    break;
                }
                case NodeKind::UnsafeBlock:
                    if (!node->children.empty() && node->children[0])
                        for (auto& inner : node->children[0]->children)
                            collect_module_globals(inner, prefix);
                    break;
                case NodeKind::FluxDecl:
                case NodeKind::ConstDecl:
                case NodeKind::GlobalDecl:
                    builder.module_globals.insert(
                        prefix.empty() ? node->value
                                       : prefix + "::" + node->value);
                    break;
                case NodeKind::AtomDecl:
                case NodeKind::ShadowDecl: {
                    std::string bt = fntype::strip_qualifiers(node->extra);
                    if (bt.empty() && !node->children.empty() &&
                        node->children[0]) {
                        // Un-annotated: sema infers the literal's type.
                        switch (node->children[0]->kind) {
                            case NodeKind::StringLit:
                            case NodeKind::FStringLit: bt = "str"; break;
                            case NodeKind::IntLit:   bt = "int"; break;
                            case NodeKind::FloatLit: bt = "float"; break;
                            case NodeKind::BoolLit:  bt = "bool"; break;
                            case NodeKind::CharLit:  bt = "char"; break;
                            default: break;
                        }
                    }
                    bool scalar = bt == "int" || bt == "float" ||
                        bt == "bool" || bt == "str" || bt == "char" ||
                        bt == "i8" || bt == "i16" || bt == "i32" ||
                        bt == "isize" || bt == "u8" || bt == "u16" ||
                        bt == "u32" || bt == "u64" || bt == "usize" ||
                        bt == "f32";
                    if (scalar && (node->children.empty() ||
                                   pure_literal(node->children[0])))
                        builder.module_globals.insert(
                            prefix.empty() ? node->value
                                           : prefix + "::" + node->value);
                    break;
                }
                default:
                    break;
            }
        };
        for (auto& top : ast) collect_module_globals(top, "");
    }

    // Pre-pass: record every `impl Type { ... }` / `impl Nexus for
    // Type { ... }` block's method names into known_methods, keyed
    // "Type::method" — see IRBuilder::known_methods for why. Also
    // walks into realms.
    std::vector<std::string> impl_realm_path;
    std::function<void(const ASTNodePtr&)> collect_impls;
    collect_impls = [&](const ASTNodePtr& node) {
        if (!node) return;
        if (node->kind == NodeKind::ImplDecl && !node->extra.empty()) {
            // A method of a realm member is called through the qualified
            // receiver type (`Zoo::Lion::sound`) while the declaration only
            // carries `Lion`; register both spellings, or a method call inside
            // (or onto) a realm type is not recognised as a method at all.
            std::vector<std::string> recvs = {node->extra};
            if (!impl_realm_path.empty()) {
                std::string q;
                for (auto& r : impl_realm_path) q += r + "::";
                recvs.push_back(q + node->extra);
            }
            for (auto& recv : recvs) {
                for (auto& method : node->children) {
                    if (method && !method->value.empty()) {
                        builder.known_methods.insert(recv + "::" + method->value);
                        if (!method->extra2.empty())
                            builder.method_ret_types[recv + "::" + method->value] =
                                builder.qualify_type(
                                    method->extra2,
                                    IRBuilder::realm_prefix_of(recv));
                    }
                }
            }
        }
        const bool is_realm = node->kind == NodeKind::RealmDecl;
        if (is_realm) impl_realm_path.push_back(node->value);
        for (auto& c : node->children) collect_impls(c);
        if (is_realm) impl_realm_path.pop_back();
    };
    for (auto& top : ast) collect_impls(top);

    // Pre-pass: record every `forge Type { field: FieldType, ... }`
    // declaration's field types into known_struct_fields, keyed
    // "Type::field" — see IRBuilder::known_struct_fields for why.
    // Also walks into realms, matching collect_enums/collect_impls.
    std::vector<std::string> struct_realm_path;
    std::function<void(const ASTNodePtr&)> collect_struct_fields;
    collect_struct_fields = [&](const ASTNodePtr& node) {
        if (!node) return;
        if (node->kind == NodeKind::ForgeDecl && !node->value.empty()) {
            // Register under the bare name AND the realm-qualified one: a
            // spawn/type reference to a realm member is written
            // `Realm::Type`, while the declaration node itself only
            // carries `Type`.
            std::vector<std::string> names = {node->value};
            if (!struct_realm_path.empty()) {
                std::string q;
                for (auto& r : struct_realm_path) q += r + "::";
                names.push_back(q + node->value);
            }
            for (auto& nm : names) {
                for (auto& field : node->children) {
                    if (!field || field->kind != NodeKind::FieldDecl || field->value.empty()) continue;
                    if (!field->extra.empty())
                        builder.known_struct_fields[nm + "::" + field->value] =
                            builder.qualify_type(
                                field->extra,
                                IRBuilder::realm_prefix_of(nm));
                    builder.known_struct_field_order[nm].push_back(field->value);
                    if (!field->children.empty() && field->children[0]) {
                        builder.known_struct_defaults[nm + "::" + field->value] = field->children[0].get();
                        std::string realm;
                        for (size_t ri = 0; ri < struct_realm_path.size(); ri++) {
                            if (ri) realm += "::";
                            realm += struct_realm_path[ri];
                        }
                        builder.known_struct_default_realms[nm + "::" + field->value] = realm;
                    }
                }
            }
        }
        const bool is_realm = node->kind == NodeKind::RealmDecl;
        if (is_realm) struct_realm_path.push_back(node->value);
        for (auto& c : node->children) collect_struct_fields(c);
        if (is_realm) struct_realm_path.pop_back();
    };
    for (auto& top : ast) collect_struct_fields(top);

    std::function<void(const ASTNodePtr&)> lower_top;
    lower_top = [&](const ASTNodePtr& top) {
        if (!top) return;

        switch (top->kind) {

            case NodeKind::LinkStmt:
                builder.mod.imports.push_back(top->value);
                break;

            case NodeKind::GlobalDecl: {
                IRGlobal g;
                g.name      = top->value;
                g.type      = IRType::String;
                g.is_const  = false;
                if (!top->children.empty() && top->children[0])
                    g.init_value = top->children[0]->value;
                builder.mod.globals.push_back(g);
                break;
            }

            // Top-level ConstDecl/AtomDecl/ShadowDecl were previously
            // missing from this switch entirely, so they fell into the
            // `default:` branch below and got wrapped in an implicit
            // main(). That silently reordered the program (declarations
            // got hoisted ahead of/interleaved with real top-level
            // functions depending on section-splitter grouping) and, in
            // the worst case, caused a *second* implicit main() to be
            // created once a real PulseDecl/executable statement reset
            // cur_fn afterward — a hard "redefinition of int main()"
            // compile failure. Math constants (PI, E, PHI, ...) in
            // library/*.xh are exactly this shape: top-level AtomDecls.
            case NodeKind::ConstDecl:
            case NodeKind::AtomDecl:
            case NodeKind::ShadowDecl: {
                bool has_init = !top->children.empty() && top->children[0];
                bool is_pure_literal = has_init && (
                    top->children[0]->kind == NodeKind::IntLit   ||
                    top->children[0]->kind == NodeKind::FloatLit ||
                    top->children[0]->kind == NodeKind::BoolLit  ||
                    top->children[0]->kind == NodeKind::StringLit ||
                    top->children[0]->kind == NodeKind::NullLit  ||
                    // A unary/binary op over only literals (e.g. -1,
                    // 1e308) is still safely a global initializer —
                    // it doesn't call into any not-yet-defined
                    // function or read runtime state.
                    top->children[0]->kind == NodeKind::UnaryOp  ||
                    top->children[0]->kind == NodeKind::BinaryOp
                );

                if (!has_init || is_pure_literal) {
                    // Pure literal (or no initializer at all): safe to
                    // emit as a real global rather than a statement
                    // inside main.
                    IRGlobal g;
                    g.name     = top->value;
                    std::string qextra = builder.qualify_type(
                        top->extra, IRBuilder::realm_prefix_of(top->value));
                    if (qextra.empty() && has_init)
                        qextra = infer_literal_type(*top->children[0]);
                    g.type     = map_type(qextra);
                    g.type_name = preserved_type_name(g.type, qextra);
                    g.is_const = (top->kind == NodeKind::ConstDecl);
                    if (has_init) {
                        // init_value is literal text: a unary/binary
                        // op node carries only the operator in
                        // ->value, so render the whole literal
                        // expression (e.g. -1, not "-"). FluxDecl
                        // below folds the sign the same way; without
                        // this, `shadow x: int = -1` emitted
                        // `= -;` on XIL and hard-errored on
                        // Lysogen while transpiler/LLVM worked.
                        std::function<std::string(const ASTNode&)> lit =
                            [&](const ASTNode& n) -> std::string {
                            if (n.kind == NodeKind::UnaryOp &&
                                !n.children.empty() && n.children[0])
                                return n.value + lit(*n.children[0]);
                            if (n.kind == NodeKind::BinaryOp &&
                                n.children.size() == 2 &&
                                n.children[0] && n.children[1])
                                return "(" + lit(*n.children[0]) + " " +
                                       n.value + " " +
                                       lit(*n.children[1]) + ")";
                            return n.value;
                        };
                        g.init_value = lit(*top->children[0]);
                    }
                    builder.mod.globals.push_back(g);
                } else {
                    // Computed atom: initializer depends on executable
                    // function calls / runtime state, so it can't be a
                    // plain C++ global initializer. Route it through
                    // the normal implicit-main statement path instead
                    // of silently misclassifying it as a global.
                    if (builder.cur_fn == nullptr ||
                        builder.cur_fn->name != "main") {
                        builder.begin_implicit_main();
                    }
                    lower_stmt(*top, builder);
                }
                break;
            }

            case NodeKind::TupleDestructure: {
                // atom (lo, hi) = min_max(numbers) at the top level —
                // always routed through the implicit-main statement
                // path (never treated as a global the way a plain
                // AtomDecl with a pure-literal initializer can be),
                // since a tuple destructure's initializer is
                // effectively always a real expression (a function
                // call in every current use), not a literal.
                if (builder.cur_fn == nullptr ||
                    builder.cur_fn->name != "main") {
                    builder.begin_implicit_main();
                }
                lower_stmt(*top, builder);
                break;
            }

            case NodeKind::FluxDecl: {
                IRGlobal g;
                g.name     = top->value;
                std::string qextra = builder.qualify_type(
                    top->extra, IRBuilder::realm_prefix_of(top->value));
                if (qextra.empty() && !top->children.empty() && top->children[0])
                    qextra = infer_literal_type(*top->children[0]);
                g.type     = map_type(qextra);
                g.type_name = preserved_type_name(g.type, qextra);
                g.is_flux  = true;
                if (!top->children.empty() && top->children[0]) {
                    const ASTNode& init = *top->children[0];
                    bool pure_literal =
                        init.kind == NodeKind::IntLit ||
                        init.kind == NodeKind::FloatLit ||
                        init.kind == NodeKind::BoolLit ||
                        init.kind == NodeKind::StringLit ||
                        init.kind == NodeKind::CharLit ||
                        init.kind == NodeKind::NullLit ||
                        (init.kind == NodeKind::UnaryOp &&
                         !init.children.empty() && init.children[0] &&
                         (init.children[0]->kind == NodeKind::IntLit ||
                          init.children[0]->kind == NodeKind::FloatLit));
                    if (pure_literal) {
                        // Unary minus: init_value holds the literal
                        // text only, so fold the sign in here.
                        g.init_value = init.kind == NodeKind::UnaryOp
                            ? init.value + init.children[0]->value
                            : init.value;
                    } else {
                        // Aggregate/computed initializer: run it at
                        // main entry (see pending_global_inits).
                        builder.pending_global_inits.push_back(
                            {top->value, qextra, top->children[0]});
                    }
                }
                builder.mod.globals.push_back(g);
                break;
            }

            case NodeKind::ForgeDecl: {
                IRTypeDecl td;
                td.name        = top->value;
                td.is_abstract = false;
                for (auto& field : top->children) {
                    if (!field) continue;
                    IRParam f;
                    f.name = field->value;
                    std::string qf = builder.qualify_type(
                        field->extra, IRBuilder::realm_prefix_of(top->value));
                    f.type = map_type(qf);
                    // Preserve the concrete struct name for nested
                    // struct fields (e.g. a field of type Address
                    // inside a Person forge) — IRType::Struct alone
                    // is lossy and left GEP-based member access unable
                    // to infer the right C++ type further down the
                    // chain.
                    f.type_name = preserved_type_name(f.type, qf);
                    td.fields.push_back(std::move(f));
                }
                builder.mod.types.push_back(td);
                break;
            }

            case NodeKind::EnumDecl: {
                IREnumDecl ed;
                ed.name = top->value;
                for (auto& variant : top->children) {
                    if (!variant || variant->kind != NodeKind::EnumVariant) continue;
                    IREnumVariant v;
                    v.name = variant->value;
                    for (auto& payload_type : variant->children) {
                        if (!payload_type) continue;
                        IRParam p;
                        std::string qp = builder.qualify_type(
                            payload_type->extra,
                            IRBuilder::realm_prefix_of(top->value));
                        // Payload slots are positional (no source-
                        // level name — a variant declares only
                        // types, e.g. `Error(str)`), so name them
                        // _0, _1, ... matching the struct-field
                        // naming the C++ emitter uses for variant
                        // payload storage.
                        p.name = "_" + std::to_string(v.payload.size());
                        p.type = map_type(qp);
                        p.type_name = preserved_type_name(p.type, qp);
                        v.payload.push_back(std::move(p));
                    }
                    ed.variants.push_back(std::move(v));
                }
                builder.mod.enums.push_back(std::move(ed));
                break;
            }

            case NodeKind::NexusDecl: {
                IRTypeDecl td;
                td.name        = top->value;
                td.is_abstract = true;
                for (auto& method : top->children) {
                    if (!method) continue;
                    td.methods.push_back(method->value);
                }
                builder.mod.types.push_back(td);
                break;
            }

            case NodeKind::RealmDecl: {
                // realm Name { members... } — a namespace. Previously
                // this only recorded a "marker" IRTypeDecl listing
                // member names as strings (for --emit=ir inspection),
                // but never actually lowered the realm's real members
                // (forge/pulse/const/flux/nested realm) into the
                // module at all — every type, function, and constant
                // declared inside any `realm` block was silently
                // absent from compiled output entirely.
                //
                // Fix: recursively re-dispatch each member through
                // this same top-level lowering pass, after qualifying
                // its declared name with "RealmName::" — since
                // parse_type_name() already produces fully-qualified
                // "Realm::Type" strings for any *reference* to a
                // qualified type (see the parser's IDENTIFIER +
                // COLON_COLON handling), the only rewriting needed
                // here is on the *declaration* site itself. A nested
                // `realm` recurses naturally, since re-dispatching a
                // nested RealmDecl through lower_top hits this same
                // case again and prefixes one more level (producing
                // e.g. "App::Models::User" for a doubly-nested realm).
                //
                // `const` handling: NOTE that a `const` declared
                // inside a realm (e.g. Geometry::PI) is referenced
                // unqualified from other pulses *in the same realm*
                // (`circle_area` uses bare `PI`, not `Geometry::PI`)
                // per the source grammar — so the const is qualified
                // for its own declaration (so App::Models nesting
                // doesn't collide with a same-named const elsewhere),
                // but call sites inside the realm still resolve via
                // the unqualified global lookup the emitter already
                // does. To keep both working, the const is emitted
                // under its qualified name only when a genuinely
                // nested/duplicate name exists; for the common case
                // (single realm, no name collision) leaving the
                // unqualified name intact keeps in-realm references
                // working without extra resolution machinery.
                std::string prefix = top->value;
                for (auto& member : top->children) {
                    if (!member) continue;
                    if (member->kind == NodeKind::ConstDecl ||
                        member->kind == NodeKind::AtomDecl   ||
                        member->kind == NodeKind::FluxDecl ||
                        member->kind == NodeKind::GlobalDecl) {
                        // Qualified declaration (Geo::LIMIT vs
                        // Physics::LIMIT are distinct globals; the
                        // old unqualified lowering emitted two C++
                        // globals with one name on XIL and silently
                        // aliased them on native). Bare references
                        // inside the realm resolve back through
                        // known_globals in lower_name_ref, and
                        // qualified references (Geo::LIMIT) name
                        // the same global directly.
                        auto qualified = std::make_shared<ASTNode>(*member);
                        qualified->value = prefix + "::" + member->value;
                        lower_top(qualified);
                        continue;
                    }
                    if (member->kind == NodeKind::ForgeDecl ||
                        member->kind == NodeKind::NexusDecl ||
                        member->kind == NodeKind::EnumDecl) {
                        auto qualified = std::make_shared<ASTNode>(*member);
                        qualified->value = prefix + "::" + member->value;
                        lower_top(qualified);
                        continue;
                    }
                    if (member->kind == NodeKind::PulseDecl ||
                        member->kind == NodeKind::AsyncPulseDecl) {
                        auto qualified = std::make_shared<ASTNode>(*member);
                        qualified->value = prefix + "::" + member->value;
                        lower_top(qualified);
                        continue;
                    }
                    if (member->kind == NodeKind::RealmDecl) {
                        // Nested realm: qualify its own name with the
                        // outer prefix, then let the recursive call
                        // qualify its members with the combined name.
                        auto qualified = std::make_shared<ASTNode>(*member);
                        qualified->value = prefix + "::" + member->value;
                        lower_top(qualified);
                        continue;
                    }
                    if (member->kind == NodeKind::ImplDecl) {
                        // impl Type { ... } inside a realm: qualify
                        // the receiver type name so methods land under
                        // e.g. "Geometry::Vector2::method" matching
                        // how the type itself was declared above.
                        auto qualified = std::make_shared<ASTNode>(*member);
                        if (member->extra.find("::") == std::string::npos)
                            qualified->extra = prefix + "::" + member->extra;
                        lower_top(qualified);
                        continue;
                    }
                    // LinkStmt/UseDecl/other: no declaration to
                    // qualify, dispatch as-is (most are no-ops at the
                    // top-level switch already).
                    lower_top(member);
                }
                break;
            }

            case NodeKind::PulseDecl:
            case NodeKind::AsyncPulseDecl: {
                std::string   fn_name   = top->value.empty() ? "main" : top->value;
                std::string   fn_prefix = IRBuilder::realm_prefix_of(fn_name);
                std::string   qret      = builder.qualify_type(top->extra2, fn_prefix);
                IRType        ret       = map_type(qret);
                std::vector<IRParam> params;
                bool has_body = false;
                for (auto& c : top->children) {
                    if (!c) continue;
                    if (c->kind == NodeKind::FieldDecl) {
                        IRParam p;
                        p.name = c->value;
                        std::string qp = builder.qualify_type(c->extra, fn_prefix);
                        p.type = map_type(qp);
                        p.type_name = preserved_type_name(p.type, qp);
                        params.push_back(std::move(p));
                    } else if (c->kind == NodeKind::Block) {
                        has_body = true;
                    }
                }
                bool is_async = (top->kind == NodeKind::AsyncPulseDecl);
                std::string ret_type_name = preserved_type_name(ret, qret);
                builder.begin_function(fn_name, ret, params, is_async, ret_type_name);

                if (!has_body) {
                    // Body-less pulse decl: this is a stdlib/runtime
                    // signature declaration (e.g. `pulse abs(x: float)
                    // -> float` in library/math/math.xh), NOT a real
                    // extern "C" FFI symbol. Marking these is_extern
                    // previously caused generated C++ to redeclare
                    // functions like abs() with a conflicting extern
                    // "C" signature, colliding with <cstdlib>. The
                    // implementation is supplied by the injected
                    // runtime, so the C++ emitter must skip emitting
                    // any declaration or body for it.
                    builder.cur_fn->is_signature_only = true;
                    builder.cur_fn  = nullptr;
                    builder.cur_blk = nullptr;
                    break;
                }

                // Typed parameters are variables with a known type too. var_types
                // used to be filled only from atom/shadow declarations, so inside
                // `pulse total(v: Vec<int>)` the receiver `v` had no tracked type
                // and `v.get(i)` / `v.len()` were not recognised as Vec methods
                // (lowered as ordinary calls, which left an unresolved register
                // and failed in C++). Register them before the body is lowered
                // and put the previous map back afterwards so one function's
                // parameter names never leak into the next.
                auto saved_var_types = builder.var_types;
                auto saved_aliases = builder.binding_aliases;
                auto saved_loops = builder.loop_stack;
                auto saved_frames = builder.scope_frames;
                auto saved_live = builder.live_global_aliases;
                bool saved_isolation = builder.name_isolation;
                bool saved_self_ptr = builder.self_is_ptr;
                builder.binding_aliases.clear();
                builder.live_global_aliases.clear();
                builder.name_isolation = false;
                builder.loop_stack.clear();
                builder.scope_frames.clear();
                builder.self_is_ptr = false;
                for (auto& c : top->children) {
                    if (!c || c->kind != NodeKind::FieldDecl || c->value.empty() || c->extra.empty()) continue;
                    std::string pty = builder.qualify_type(
                        c->extra, IRBuilder::realm_prefix_of(fn_name));
                    for (;;) {   // ownership qualifiers change passing, not the type
                        if (pty.compare(0, 4, "own ") == 0)          pty = pty.substr(4);
                        else if (pty.compare(0, 4, "ref ") == 0)     pty = pty.substr(4);
                        else if (pty.compare(0, 8, "mut_ref ") == 0) pty = pty.substr(8);
                        else break;
                    }
                    if (pty != "auto") builder.var_types[c->value] = pty;
                }
                // Lower body block
                for (auto& c : top->children) {
                    if (c && c->kind == NodeKind::Block) {
                        lower_block(*c, builder);
                    }
                }
                // Implicit return void if no return stmt
                if (ret == IRType::Void)
                    builder.emit(IROpcode::Ret, "", {"void"});
                builder.var_types = std::move(saved_var_types);
                builder.binding_aliases = std::move(saved_aliases);
                builder.live_global_aliases = std::move(saved_live);
                builder.name_isolation = saved_isolation;
                builder.loop_stack = std::move(saved_loops);
                builder.scope_frames = std::move(saved_frames);
                builder.self_is_ptr = saved_self_ptr;
                // Reset so the next top-level node (if it's a bare
                // statement, not another declaration) correctly
                // triggers creation of its own implicit main() rather
                // than silently appending into this function's last
                // block — that was a real bug: top-level statements
                // following any pulse decl would leak into whichever
                // function happened to be lowered immediately before
                // them, since cur_fn/cur_blk were never cleared.
                builder.cur_fn  = nullptr;
                builder.cur_blk = nullptr;
                break;
            }

            case NodeKind::ExternDecl: {
                // FFI declaration: register the symbol so callers can
                // reference it, but emit no blocks/body — the actual
                // definition lives in an externally linked object
                // (C library, Rust cdylib, etc.), not in this module.
                IRFunction fn;
                fn.name      = top->value;
                fn.ret_type  = map_type(top->extra2);
                fn.ret_type_name = preserved_type_name(fn.ret_type, top->extra2);
                fn.is_extern = true;
                // top->extra carries the ABI string parsed after the
                // `extern` keyword (see parse_extern_decl / extra =
                // abi), defaulting to "C" there already — mirror that
                // default here too rather than leaving it empty.
                fn.extern_abi = top->extra.empty() ? "C" : top->extra;
                for (auto& c : top->children) {
                    if (!c || c->kind != NodeKind::FieldDecl) continue;
                    IRParam p;
                    p.name = c->value;
                    p.type = map_type(c->extra);
                    p.type_name = preserved_type_name(p.type, c->extra);
                    fn.params.push_back(std::move(p));
                }
                builder.mod.functions.push_back(std::move(fn));
                break;
            }

            case NodeKind::UnsafeBlock: {
                // Top-level unsafe block: lower its contents as if the
                // wrapper weren't there. Declarations inside (e.g. an
                // extern decl wrapped in unsafe{}) are re-dispatched
                // through this same top-level pass.
                if (!top->children.empty() && top->children[0]) {
                    for (auto& inner : top->children[0]->children) {
                        if (inner) lower_top(inner);
                    }
                }
                break;
            }

            case NodeKind::ImplDecl: {
                for (auto& method : top->children) {
                    if (!method) continue;
                    std::string mname = top->extra + "::" + method->value;
                    std::string mprefix = IRBuilder::realm_prefix_of(top->extra);
                    std::string qmret = builder.qualify_type(method->extra2, mprefix);
                    IRType      mret  = map_type(qmret);
                    std::string mret_type_name = preserved_type_name(mret, qmret);
                    std::vector<IRParam> mparams;
                    IRParam self_p; self_p.name = "self"; self_p.type = IRType::Ptr;
                    self_p.type_name = top->extra; // implicit self, receiver's realm/type name
                    mparams.push_back(std::move(self_p));
                    for (auto& p : method->children) {
                        if (!p || p->kind != NodeKind::FieldDecl) continue;
                        // An explicit `self` parameter (now parseable
                        // — see parse_field_decl's SELF handling) is
                        // already covered by the implicit self_p
                        // injected above; including it a second time
                        // here would produce a method taking self
                        // twice. Whether the method was written with
                        // an explicit `self` or without one (both are
                        // valid — see the nexus method-declaration
                        // convention, which never writes it), exactly
                        // one self parameter should exist in the
                        // lowered signature.
                        if (p->value == "self") continue;
                        IRParam mp;
                        mp.name = p->value;
                        std::string qp = builder.qualify_type(p->extra, mprefix);
                        mp.type = map_type(qp);
                        mp.type_name = preserved_type_name(mp.type, qp);
                        mparams.push_back(std::move(mp));
                    }
                    builder.begin_function(mname, mret, mparams, false, mret_type_name);
                    auto saved_var_types = builder.var_types;
                    auto saved_aliases = builder.binding_aliases;
                    auto saved_loops = builder.loop_stack;
                    auto saved_frames = builder.scope_frames;
                    auto saved_live = builder.live_global_aliases;
                    bool saved_isolation = builder.name_isolation;
                    bool saved_self_ptr = builder.self_is_ptr;
                    builder.binding_aliases.clear();
                    builder.live_global_aliases.clear();
                    builder.name_isolation = false;
                    builder.loop_stack.clear();
                    builder.scope_frames.clear();
                    builder.self_is_ptr = true;
                    builder.var_types["self"] = top->extra; // for obj.method() resolution inside this method's own body
                    for (auto& prm : mparams) {
                        if (prm.name == "self" || prm.type_name.empty()) continue;
                        builder.var_types[prm.name] =
                            fntype::strip_qualifiers(prm.type_name);
                    }
                    for (auto& c : method->children) {
                        if (c && c->kind == NodeKind::Block) lower_block(*c, builder);
                    }
                    if (mret == IRType::Void) builder.emit(IROpcode::Ret, "", {"void"});
                    builder.var_types = std::move(saved_var_types);
                    builder.binding_aliases = std::move(saved_aliases);
                    builder.live_global_aliases = std::move(saved_live);
                    builder.name_isolation = saved_isolation;
                    builder.loop_stack = std::move(saved_loops);
                    builder.scope_frames = std::move(saved_frames);
                    builder.self_is_ptr = saved_self_ptr;
                    builder.cur_fn  = nullptr;
                    builder.cur_blk = nullptr;
                }
                break;
            }

            case NodeKind::Block: {
                // The only shape of top-level Block the parser
                // produces is the `extern "C" { pulse a(...)  pulse
                // b(...)  ... }` block form (see parse_extern_decl's
                // L_BRACE branch) — each child is its own ExternDecl.
                // This case was previously missing entirely from
                // lower_top, so a block-form extern group fell into
                // the generic `default:` branch below and got wrapped
                // in an implicit main() instead of being registered
                // as real function declarations — every symbol
                // declared inside `extern "C" { ... }` silently
                // vanished from compiled output (an unqualified call
                // to any of them then failed with "was not declared
                // in this scope", since no forward declaration for it
                // ever got emitted). The semantic analyzer already
                // had the equivalent unwrap logic (see its own
                // `case NodeKind::Block` in collect_one_declaration);
                // this brings IR lowering in line with it.
                for (auto& c : top->children) {
                    if (c && c->kind == NodeKind::ExternDecl) lower_top(c);
                }
                break;
            }

            // Top-level statements → wrap in implicit main
            default: {
                if (builder.cur_fn == nullptr ||
                    builder.cur_fn->name != "main") {
                    builder.begin_implicit_main();
                }
                lower_stmt(*top, builder);
                break;
            }
        }
    };

    for (auto& top : ast) {
        lower_top(top);
    }

    // Flux globals with aggregate/computed initializers: lower
    // them into __xp_init_globals() in declaration order and call
    // it first thing in main (explicit or implicit), so every
    // backend (XIL C++, native) initializes them before user code
    // runs — the same contract the LLVM backend's pending-init
    // prologue and the transpiler's deferred global emission give.
    if (!builder.pending_global_inits.empty()) {
        auto pending = builder.pending_global_inits;
        builder.pending_global_inits.clear();
        builder.begin_function("__xp_init_globals", IRType::Void, {}, false);
        auto saved_var_types = builder.var_types;
        auto saved_aliases = builder.binding_aliases;
        auto saved_live = builder.live_global_aliases;
        bool saved_isolation = builder.name_isolation;
        builder.binding_aliases.clear();
        builder.live_global_aliases.clear();
        builder.name_isolation = false;
        for (auto& p : pending) {
            // Bare references in the initializer resolve against
            // the global's own realm, as they would in source.
            std::string saved_name = builder.cur_fn->name;
            size_t cc = p.name.rfind("::");
            if (cc != std::string::npos)
                builder.cur_fn->name = p.name.substr(0, cc) + "::__xp_init_globals";
            std::string v = lower_expr(*p.init, builder);
            builder.cur_fn->name = saved_name;
            builder.emit(IROpcode::Store, "", {v, "%" + p.name},
                         "global_init");
        }
        builder.emit(IROpcode::Ret, "", {"void"});
        builder.var_types = std::move(saved_var_types);
        builder.binding_aliases = std::move(saved_aliases);
        builder.live_global_aliases = std::move(saved_live);
        builder.name_isolation = saved_isolation;
        builder.cur_fn = nullptr;
        builder.cur_blk = nullptr;
        // Call it at main entry; create the implicit main if the
        // program has none (declarations only).
        IRFunction* main_fn = nullptr;
        for (auto& f : builder.mod.functions)
            if (f.name == "main" && !f.blocks.empty()) { main_fn = &f; break; }
        if (!main_fn) {
            builder.begin_implicit_main();
            main_fn = builder.cur_fn;
            builder.cur_fn = nullptr;
            builder.cur_blk = nullptr;
        }
        IRInstr call;
        call.op = IROpcode::Call;
        call.dest = "%__xp_init_result";
        call.extra = "__xp_init_globals";
        main_fn->blocks[0].instrs.insert(
            main_fn->blocks[0].instrs.begin(), call);
    }

    // Implicit main return 0 (resumed even when a pulse declaration
    // was the last top-level node lowered).
    if (builder.implicit_main_idx >= 0) {
        builder.begin_implicit_main();
        builder.emit(IROpcode::Ret, "", {"0"});
    }

    eliminate_proven_bounds_checks(builder.mod);
    return builder.mod;
}

// ── IR Text Dump ─────────────────────────────────────────────
std::string dump_ir(const IRModule& mod) {
    std::ostringstream out;
    out << "; XPhage IR Module: " << mod.name << "\n";
    out << "; Generated by xphage_middle v" << xphage::VERSION << "\n\n";

    // Imports
    for (auto& imp : mod.imports)
        out << "@import \"" << imp << "\"\n";
    if (!mod.imports.empty()) out << "\n";

    // Types
    for (auto& td : mod.types) {
        out << (td.is_abstract ? "nexus " : "forge ") << td.name << " {\n";
        for (auto& f : td.fields)
            out << "  field " << ir_type_str(f.type) << " " << f.name << "\n";
        for (auto& m : td.methods)
            out << "  method " << m << "\n";
        out << "}\n\n";
    }

    // Globals
    for (auto& g : mod.globals) {
        out << (g.is_const ? "@const " : "@global ")
            << (g.is_flux ? "flux " : "")
            << ir_type_str(g.type) << " @" << g.name;
        if (!g.init_value.empty()) out << " = " << g.init_value;
        out << "\n";
    }
    if (!mod.globals.empty()) out << "\n";

    // Functions
    for (auto& fn : mod.functions) {
        out << (fn.is_async ? "async " : "") << "fn @" << fn.name << "(";
        bool first = true;
        for (auto& p : fn.params) {
            if (!first) out << ", ";
            out << ir_type_str(p.type) << " %" << p.name;
            first = false;
        }
        out << ") -> " << ir_type_str(fn.ret_type) << " {\n";

        for (auto& blk : fn.blocks) {
            out << blk.label << ":\n";
            for (auto& ins : blk.instrs) {
                out << "  ";
                if (!ins.dest.empty()) out << ins.dest << " = ";
                out << ir_opcode_name(ins.op);
                for (auto& op : ins.operands) out << " " << op;
                if (!ins.ty.empty()) out << " ; ty=" << ins.ty;
                if (!ins.from_ty.empty()) out << " ; from=" << ins.from_ty;
                if (!ins.extra.empty()) out << " ; " << ins.extra;
                out << "\n";
            }
        }
        out << "}\n\n";
    }
    return out.str();
}

} // namespace xphage::middle
