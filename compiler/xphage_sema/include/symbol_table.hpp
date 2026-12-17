#pragma once
// ============================================================
// XPhage Symbol Table
//
// Tracks every declared name (variable, function, type) across
// nested lexical scopes, for the semantic analyzer to resolve
// identifiers and function calls against. This is what makes
// "cannot find value `x` in this scope" and "did you mean `y`?"
// possible — without it, undefined-name errors only show up as
// whatever the downstream C++ compiler happens to say, pointing
// at the generated file.
// ============================================================
#include "xphage/ast.hpp"
#include <string>
#include <unordered_map>
#include <vector>
#include <memory>
#include <optional>
#include <map>
#include <set>

namespace xphage::sema {

enum class SymbolKind { Variable, Function, Type, Module, Enum };

// One <T> / <T: Bound> generic type parameter on a Function/Type/Enum
// symbol. `bound`, when non-empty, names a nexus (interface) the
// concrete type argument must implement — validated at each
// call/construction site (see SemanticAnalyzer::check_type_argument)
// rather than left as syntax-only, since accepting `T: Numeric` and
// then silently allowing `T = User` would make the bound annotation
// actively misleading rather than just incomplete.
struct TypeParamInfo {
    std::string name;   // e.g. "T"
    std::string bound;  // e.g. "Numeric" — empty if unbounded
};

struct FunctionSig {
    std::vector<std::string> param_types; // "int", "float", "str", "auto", ...
    std::string               return_type;
    bool                      is_async = false;
    bool                      is_extern = false; // extern "C" pulse: C ABI, not a closure value
    // Non-empty exactly when this function is generic (`pulse
    // identity<T>(x: T) -> T`). A parameter/return type in
    // param_types/return_type that matches one of these names by
    // string (e.g. "T") is a type-parameter reference, not a real
    // concrete type — see is_type_param_reference.
    std::vector<TypeParamInfo> type_params;
};

struct Symbol {
    std::string  name;
    // Every construction site in semantic_analyzer.cpp currently sets
    // this explicitly, but SymbolKind has no inherently "safe" zero
    // value the way a default-constructed enum silently becomes 0 —
    // and 0 here is Variable, which is a plausible-looking value to
    // read even when uninitialized, making a missed assignment easy
    // to overlook in review. Defaulting to Variable removes the
    // undefined-behavior risk from any future call site that forgets
    // to set it (reading an uninitialized enum is undefined behavior
    // in C++, not just "some garbage int" — this is worth closing off
    // even though every current site happens to set it correctly).
    SymbolKind   kind = SymbolKind::Variable;
    std::string  type;        // declared type, e.g. "int", "Player", "auto"
    Span         declared_at;
    bool         is_mutable = true;   // atom (immutable-by-convention) vs shadow
    bool         is_used    = false;  // for unused-variable warnings
    // Closure capture analysis (v0.1.1 Stage 4): a variable with real
    // file-scope storage (global/flux/const, or a top-level atom with a
    // pure-literal initializer) can be read from any pulse/absorb
    // handler, so a closure capturing it snapshots the global's value.
    // Any other variable lives in exactly one function-like boundary
    // (a pulse body, an absorb handler, or the implicit main), named
    // by decl_boundary; referencing it across a boundary — directly or
    // by capture — has no storage to refer to on any backend.
    bool         is_global_storage = false;
    int          decl_boundary = 0;
    // Ownership (Stage 5): set when this local is passed to an
    // `own` parameter — ownership crossed to the callee, so a later
    // use in the same pulse is XP3001 (use after move). Cleared by
    // a plain reassignment (`shadow` bindings only). This is a
    // linear, teaching check, not a full borrow checker: it does
    // not track moves across branches/loops precisely.
    bool         moved = false;
    Span         moved_at;
    // Lysogen Phase 1 partial moves: places under this root that
    // were moved individually (`take(h.items)`, `take(vv[0])`),
    // keyed by place path ("h.items", "vv[0]") with the move span.
    // Other fields/elements of the root stay usable; using the
    // whole root, or a moved place (or a sub-place of one), is
    // XP3001. A plain assignment to the place clears its entry.
    std::map<std::string, Span> moved_places;
    // Place path this borrow binding aliases ("xs", "h.items"),
    // when provable. Moving that place (or an ancestor of it)
    // invalidates the borrow: a later use is XP3008.
    std::string  origin_place;
    bool         borrow_invalidated = false;
    Span         invalidated_at;
    int          decl_loop_depth = 0; // loop nesting at declaration (XP3004)
    // Lysogen Phase 2: capsule nesting depth at declaration
    // (0 = outside any capsule). An aggregate assigned from a
    // deeper capsule into a shallower binding escapes the arena
    // that owns it: XP3009.
    int          capsule_depth = 0;
    bool         is_parameter = false; // pulse/closure parameter or self:
                                       // a ref/mut_ref parameter's storage
                                       // outlives the call (caller-owned),
                                       // unlike a local or a by-value/own
                                       // parameter copy (XP3005)
    // Ref provenance (XP3005 forwarded-ref tracking): when this
    // binding holds a ref/mut_ref result, the name of the local
    // (or by-value parameter copy) it ultimately borrows from,
    // or "<temporary>". Empty = borrows parameter/global storage
    // or provenance unknown. Set from the initializer/assignment
    // expression; see SemanticAnalyzer::ref_origin_of.
    std::string  ref_origin;
    // Borrowed provenance (XP3006): when this binding is a
    // ref/mut_ref parameter, `self`, or a ref binding/call result
    // rooted at one, the name of that borrowed root. Moving such
    // a value into an `own` parameter (or returning it as `own`)
    // would take ownership of the caller's storage — the callee
    // frees it and the caller frees it again. Empty = owned here
    // (local, by-value/own parameter copy, global) or unknown.
    std::string  borrowed_origin;
    // Container round-trip provenance (bounded Andersen-lite):
    // ref origins of aggregate values stored into this binding's
    // elements/fields (`box.push(pick(local))`, `box[0] = r`,
    // `h.items = r`). Field-insensitive and flow-insensitive
    // within the pulse, in the inclusion-constraint spirit of
    // Andersen's points-to analysis: every store adds its value's
    // origin to the container's set, and a read back out of the
    // container consults the set. An element read is a value
    // copy, so returning it as a ref borrows a temporary
    // (XP3005); the set lets the diagnostic name the local the
    // stored value was borrowed from when that is provable.
    std::set<std::string> elem_ref_origins;
    // Region inference for closures: when this binding is
    // initialised directly from a lambda literal (or copied
    // from such a binding) and never reassigned, the literal
    // is kept so the capsule checker can infer the closure's
    // region summary from its body instead of treating every
    // closure value as an unknown boundary. Any reassignment
    // clears it (the new value may be a different closure).
    ASTNodePtr lambda_literal;
    // Same idea one level down: closure-typed fields
    // initialised directly from a lambda literal in a
    // `spawn Forge { field: |..| .. }` (or copied with the
    // whole binding), field name -> literal. Calling
    // `h.field(..)` then gets the field closure's inferred
    // region summary. Reassigning the field or the whole
    // binding clears the entry.
    std::map<std::string, ASTNodePtr> field_lambda_literals;
    // Vec/Map element form of the same summary: when
    // every element this Vec/Map binding may hold is
    // visible and agrees on a closure field
    // (`hs.push(spawn Handler { score: |..| .. })`,
    // `m.set(k, h)` and no other element shape),
    // `hs.get(i).score(..)` / `m.get(k).score(..)`
    // summarises by that field
    // closure. Element-insensitive like the Andersen-lite
    // store set above: a pushed/stored element whose
    // field closure differs (or is not visible) drops
    // that path, and an unprovable mutation of the Vec
    // drops the whole map. A nested container element
    // contributes its own element summary under a `*.`
    // path prefix (`*.score` = every element's element
    // agrees on `score`), so
    // `outer.values().get(i).get(k).score(..)` summarises
    // by the same intersection; the store is a value
    // copy, so mutating the inner container afterwards
    // cannot reach the stored snapshot.
    // `elem_field_tracked` separates
    // a provably-empty/consistent Vec/Map from one whose
    // elements were never visible (a parameter, a call
    // result): only the former may gain summaries by
    // push.
    bool elem_field_tracked = false;
    bool elem_field_seen = false; // an element was merged
    std::map<std::string, ASTNodePtr>
        elem_field_lambda_literals;
    std::optional<FunctionSig> fn_sig; // populated when kind == Function
    // Populated when kind == Type or kind == Enum and the forge/enum
    // is generic (`forge Box<T> { ... }`, `enum Option<T> { ... }`).
    // Mirrors FunctionSig::type_params — kept as a separate field
    // rather than folding Type/Enum into fn_sig, since a forge/enum
    // symbol was never a function and giving it a FunctionSig just to
    // reach one field would be a confusing/misleading combination.
    std::vector<TypeParamInfo> type_params;
};

// A single lexical scope — a flat name→Symbol map, plus a link to
// its enclosing scope for outward lookup. Function bodies, blocks
// ({ }), and the top-level program each get their own Scope.
class Scope {
public:
    explicit Scope(Scope* parent = nullptr) : parent_(parent) {}

    void declare(Symbol sym) { symbols_[sym.name] = std::move(sym); }

    // Looks up a name in this scope, then walks outward through
    // parent scopes until found or the chain is exhausted.
    Symbol* lookup(const std::string& name) {
        auto it = symbols_.find(name);
        if (it != symbols_.end()) return &it->second;
        return parent_ ? parent_->lookup(name) : nullptr;
    }

    // Looks up a name in THIS scope only — used to detect a
    // shadowing re-declaration within the same block, which is
    // worth a warning even though XPhage doesn't forbid it.
    Symbol* lookup_local(const std::string& name) {
        auto it = symbols_.find(name);
        return it != symbols_.end() ? &it->second : nullptr;
    }

    Scope* parent() const { return parent_; }
    const std::unordered_map<std::string, Symbol>& symbols() const { return symbols_; }
    // Mutable iteration over this scope's own symbols (ownership
    // branch-join snapshots in the analyzer). unordered_map is
    // node-based, so Symbol* stays valid across later declares.
    template <typename F> void for_each_symbol(F&& f) {
        for (auto& [name, sym] : symbols_) f(&sym);
    }

private:
    Scope* parent_;
    std::unordered_map<std::string, Symbol> symbols_;
};

// Owns the full chain of scopes for one compilation. push_scope/
// pop_scope follow the AST's block structure during a single
// recursive-descent walk (the semantic analyzer drives this, not
// the symbol table itself — this class is just storage + lookup).
class SymbolTable {
public:
    SymbolTable() { scopes_.push_back(std::make_unique<Scope>(nullptr)); }

    Scope* current() { return scopes_.back().get(); }

    void push_scope() {
        scopes_.push_back(std::make_unique<Scope>(scopes_.back().get()));
    }
    void pop_scope() {
        if (scopes_.size() > 1) scopes_.pop_back();
    }

    void declare(Symbol sym) { current()->declare(std::move(sym)); }
    // Visit every symbol in every scope on the current chain.
    template <typename F> void for_each_visible(F&& f) {
        for (Scope* s = current(); s; s = s->parent()) s->for_each_symbol(f);
    }
    Symbol* lookup(const std::string& name) { return current()->lookup(name); }
    Symbol* lookup_local(const std::string& name) { return current()->lookup_local(name); }

    // True when no scope has been pushed beyond the initial one —
    // i.e. we're looking at top-level/module scope, not inside any
    // function body or block. Used to distinguish a top-level atom/
    // shadow declaration (already registered by the semantic
    // analyzer's declaration-collection pass) from a function-body-
    // local one (which only the body-checking pass ever sees).
    bool is_at_root_scope() const { return scopes_.size() == 1; }

    // Computes the Levenshtein edit distance between two strings —
    // used to power "did you mean `x`?" suggestions: when a name
    // isn't found, the closest declared name (by edit distance,
    // within a small threshold) is offered as a guess.
    static size_t edit_distance(const std::string& a, const std::string& b);

    // Searches every symbol visible from the current scope (walking
    // outward through parents) for the closest name match to
    // `target`, restricted to symbols of `kind`. Returns nullopt if
    // nothing is within a reasonable edit-distance threshold (to
    // avoid offering wildly unrelated suggestions).
    std::optional<std::string> suggest_similar(const std::string& target, SymbolKind kind);

private:
    std::vector<std::unique_ptr<Scope>> scopes_;
};

} // namespace xphage::sema
