#pragma once
// ============================================================
// XPhage Semantic Analyzer
//
// A standalone compiler pass, run after parsing and before XIL
// lowering:
//
//   Parser → AST → Semantic Analyzer → Verified AST → XIL Builder → Backend
//
// Responsibility is deliberately narrow and separate from lowering:
// this pass only resolves names, checks types, and validates call
// arity/argument types — it does not build any IR. Keeping these
// concerns apart (rather than checking-while-lowering) is what lets
// Smart Ownership, generics, and Fusion UI-specific checks be added
// later as their own passes over the same Verified AST, without
// entangling them with code generation the way an in-lowering check
// would.
//
// On success, the analyzer returns the same Program it was given
// (the AST itself isn't transformed — "Verified AST" means "AST
// that has passed this pass", not a different data structure). On
// failure, it returns the diagnostics collected, and the caller
// (interface.cpp) should stop before transpilation/lowering, the
// same way a parser error stops before semantic analysis today.
// ============================================================
#include "xphage/ast.hpp"
#include "diagnostic.hpp"
#include "symbol_table.hpp"
#include <vector>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <map>

namespace xphage::sema {

struct AnalysisResult {
    bool                          ok = true;
    std::vector<diag::Diagnostic> diagnostics; // errors AND warnings together;
                                                 // caller filters by severity
    // Lysogen Phase 2 allocation report: every aggregate binding
    // classified by inferred escape class (no-escape / capsule /
    // caller-escape / global-escape / thread-escape /
    // ffi-escape) with the allocation strategy that follows.
    // Printed by `xphage --allocation-report`.
    std::string                   allocation_report;
    // Inferred region summary per pulse/method (region
    // polymorphism, no annotation): keyed by pulse name,
    // realm-qualified name, and `Type::method`. The interface
    // layer consumes this for automatic capsule placement
    // around loop bodies that call region-safe pulses.
    struct RegionSummary {
        bool known = false;        // body was summarised
        bool calls_unknown = false; // closure/extern/unknown boundary inside
        bool allocates = false;    // allocates an aggregate in caller's region
        bool mutates_self = false;
        bool stores_self = false;
        int thread_share = 0;      // 2 = touches global storage
        std::set<int> stores_params;
        // Parameter stored only into another parameter's (or
        // self's, key -1) region: safe exactly when that target
        // region outlives the argument's region.
        std::map<int, std::set<int>> stores_params_into;
        // Conditional store via a closure parameter (see
        // PulseSummary::stores_params_via_closure).
        std::map<int, std::set<std::pair<int, int>>>
            stores_params_via_closure;
        std::set<int> mutates_params;
        std::vector<std::string> param_types;
        std::string return_type;
        // caller / param / self / global / unknown / none / mixed
        std::string return_region = "none";
    };
    std::unordered_map<std::string, RegionSummary> region_summaries;
};

class SemanticAnalyzer {
public:
    explicit SemanticAnalyzer(const std::string& source_text = "");

    // Runs the full analysis over a top-level program (the merged
    // AST that interface.cpp already produces — after stdlib
    // resolution, after `~link` merging, before transpile/lower).
    AnalysisResult analyze(Program& prog);

private:
    SymbolTable    symtab_;
    // Signature-only pulses from the declared-only stdlib modules
    // (ai/solver), name -> module. Calling one is XP2072, a clear
    // compile-time diagnostic, instead of the old linker error.
    std::unordered_map<std::string, std::string> declared_only_fns_;
    std::vector<diag::Diagnostic> diags_;
    std::string    source_text_; // for source-line snippets in diagnostics;
                                  // empty when analyzing a merged multi-file
                                  // program (snippets are best-effort, not
                                  // load-bearing — the file:line:col is the
                                  // part that must always be correct)

    // ── Pass 1: declaration collection ─────────────────────────
    // Walks top-level decls (forge/nexus/pulse/global/atom/extern)
    // and registers them in the symbol table BEFORE checking any
    // function bodies, so forward references and mutual recursion
    // between top-level functions resolve correctly (matching how
    // every real compiler handles top-level declarations — order
    // in the source doesn't matter for visibility).
    // Tri-modular signature/body split: a signature-only pulse
    // (.xh) plus a same-name pulse with a body (.xp0) is ONE
    // definition. Merges (drops the signature) before collection;
    // a signature that disagrees with the body is XP2021.
    void merge_signature_decls(std::vector<ASTNodePtr>& decls);
    void collect_declarations(const Program& prog);
    void collect_one_declaration(const ASTNodePtr& n);

    // ── Pass 2: body checking ──────────────────────────────────
    void check_program(const Program& prog);
    // `self_type` is the receiver type when the body is an impl method:
    // `self` is then in scope (typed as the receiver) whether the method
    // was written with an explicit `self` parameter or — the form the
    // language book uses throughout Chapter 8 — without one.
    void check_pulse_body(const ASTNodePtr& pulse_decl, const std::string& self_type = "");
    void check_stmt(const ASTNodePtr& stmt);
    void check_block(const ASTNodePtr& block);
    // Returns the inferred/declared type string for the expression,
    // or "auto" when it can't be determined (XPhage's lowering
    // already tolerates "auto" throughout, so an inference miss
    // degrades to "don't check this particular subexpression's
    // type" rather than a hard failure). `expected` is the type the
    // surrounding context wants (an annotation, a parameter type, a
    // return type): a lambda takes its unannotated parameter/return
    // types from it, which is what makes `apply(v, |x| x * 2)` work
    // when apply declares `f: pulse(int) -> int`.
    std::string check_expr(const ASTNodePtr& expr, const std::string& expected = "");

    // ── Specific checks ─────────────────────────────────────────
    void check_identifier(const ASTNodePtr& n);
    // Ownership teaching checks: XP3001 use-after-move, XP3002
    // double mutable borrow in one call, XP3003 mutation through
    // a `ref`, XP3008 invalidation. Provenance-based, with spans
    // and help — the compiler teaches rather than blocks (medium
    // learning curve).
    void note_value_use(Symbol* sym, const Span& span);
    // ── Lysogen Memory Model, Phase 1 (Proof Foundation) ───────
    // Per-pulse summary computed from the body before any body is
    // checked (fixpoint iteration, so recursion/mutual recursion
    // converge): where a returned borrow comes from, which
    // parameters the pulse mutates / stores (escapes) / moves,
    // whether a method mutates `self`, and a coarse thread-share
    // class for Echo (recorded only in Phase 1 — no new error).
    // This is alias/provenance information, not a lifetime proof:
    // no new syntax, no lifetime annotations, and ordinary code
    // stays exactly as written. Later Lysogen phases (capsules,
    // handles, trust zones, layout, check elimination) build on
    // these summaries; none of that is implemented here.
    struct PulseSummary {
        bool known = false;          // a body was available to summarise
        bool returns_borrow = false; // declared return is ref/mut_ref
        std::set<int> return_param_sources; // param indices the return borrows
        bool return_self = false;
        bool return_global = false;
        bool return_local = false;   // local / by-value copy / temporary
        bool return_unknown = false; // unprovable: callers stay conservative
        std::set<int> mutates_params;
        std::set<int> escapes_params; // stored into field/global/container/closure
        // Phase 2: parameters (any qualifier, by-value included)
        // whose value the pulse stores beyond the call. A capsule
        // argument to such a parameter would be arena-allocated
        // and stored past capsule exit: XP3009.
        std::set<int> stores_params;
        std::set<int> moves_params;
        bool mutates_self = false;
        // 0 = no sharing observed, 1 = snapshot-captured by a
        // closure, 2 = stored into global/field/container storage.
        int thread_share = 0;
        // ── Region polymorphism (inferred, no annotation) ──
        // Each aggregate parameter is quantified over its own
        // region variable r<i> (self is rself), assumed live for
        // the call; the summary states where an aggregate result
        // lives and whether the body allocates into the caller's
        // current region. This is the static half of the capsule
        // model: the runtime arena stack already lets any pulse
        // allocate into the caller's capsule, and these fields
        // let the checker and auto-capsule prove that is safe.
        // A body that calls through a closure value, an extern,
        // or an unresolved callee crosses an unknown region
        // boundary: such a callee may store an argument or an
        // arena allocation beyond the call, so callers stay
        // conservative (XP3009 in a capsule, no auto-capsule).
        bool allocates_aggregate = false;
        bool calls_unknown = false;
        bool stores_self = false; // method stores self beyond the call
        // stores_params_into[target] with target -1 = self,
        // otherwise a parameter index (see RegionSummary).
        std::map<int, std::set<int>> stores_params_into;
        // Conditional store through a closure parameter:
        // stores_params_via_closure[param] holds
        // (closure_param, arg_position) pairs — the pulse
        // passes `param` to that closure parameter at that
        // argument position, so whether `param` is stored
        // beyond the call depends on the closure the caller
        // actually supplies. The higher-order form of
        // region/effect inference (Tofte & Talpin, POPL
        // 1994: closures are first-class region values, a
        // function's effect is polymorphic in its closure
        // argument's effect), in summary form: at a call
        // site the supplied closure's inferred summary
        // decides, and an unresolvable closure stays
        // conservative (XP3009 in a capsule).
        std::map<int, std::set<std::pair<int, int>>>
            stores_params_via_closure;
        // Closure return summary: when the declared return
        // type is a closure type and every return path
        // yields the same visible lambda literal (directly,
        // through a let-bound binding, a closure field
        // (`return h.score`), or forwarded from a
        // callee with its own closure return summary), the
        // returned closure keeps that literal's inferred
        // region summary at the call site — closures are
        // first-class region values (Tofte & Talpin, POPL
        // 1994), so the summary travels with the value
        // across the return boundary like it travels
        // through a binding copy. Differing or unresolvable
        // return paths set return_lambda_unknown and
        // callers stay conservative (XP3009 in a capsule).
        ASTNodePtr return_lambda;
        bool return_lambda_unknown = false;
        // Parameter-field closure return summary: every
        // return path yields the same closure field of the
        // same parameter (`return h.score` where `h` is a
        // parameter, possibly through a let-bound copy or
        // forwarded from another pulse's parameter-field
        // summary). The closure itself is the caller's, so
        // the summary is polymorphic in it — region/effect
        // polymorphism in summary form (Talpin & Jouvelot,
        // JFP 1992): at the call site the argument's field
        // lambda decides, and an argument whose field has
        // no visible lambda stays conservative (XP3009).
        // The name is a field path of up to two segments
        // (`score`, `inner.score`): a closure field of a
        // field carries the same summary.
        int return_param_field_param = -1;
        std::string return_param_field_name;
        // Self-field closure return summary: a method whose
        // every return path yields the same closure field
        // of `self` (`return self.score`, through a
        // let-bound copy or forwarded from another method's
        // self-field summary on `self`). The receiver is
        // the caller's value, so like the parameter-field
        // summary this is polymorphic in the supplied
        // closure: at a method call site the receiver's
        // field lambda decides, and a receiver whose field
        // has no visible lambda stays conservative
        // (XP3009). Forwarding through a parameter
        // (`return h.extract()`) becomes that pulse's
        // parameter-field summary instead. Also a field
        // path (`self.inner.score`).
        std::string return_self_field_name;
        // Returned-receiver summary: every return path
        // yields exactly the receiver (-1) or exactly one
        // parameter (>= 0), directly, through a let-bound
        // copy, or forwarded from another returned-receiver
        // call. -2 = no return seen; differing or
        // unprovable paths set return_receiver_unknown.
        // This is stricter than the region sources below
        // (a by-value parameter return is also caller
        // region), which is what lets a caller keep the
        // supplied value's closure-field summaries across
        // `h.me()` / `pick(h)`.
        int return_receiver = -2;
        bool return_receiver_unknown = false;
        // Aggregate return region sources (empty = scalar/none):
        bool return_region_caller = false; // fresh value, caller's region
        std::set<int> return_region_params; // forwarded parameter region
        bool return_region_self = false;
        bool return_region_global = false;
        bool return_region_unknown = false;
        // Signature, for the allocation report's region lines.
        std::vector<std::string> param_types;
        std::string return_type;
        std::string decl_file;
    };
    void compute_summaries(const Program& prog);
    const PulseSummary* summary_for_call(const ASTNodePtr& callee);
    struct CallInfo {
        bool have_sig = false;
        std::vector<std::string> param_types;
        std::string return_type;
        const PulseSummary* summary = nullptr;
        bool is_method = false;
        bool mutates_self = false;
    };
    CallInfo call_info_of(const ASTNodePtr& call);
    // Qualifier lattice helpers. Qualifiers: "own" / "mut_ref" /
    // "ref" / "" (plain value). own/mut_ref may downgrade to ref;
    // ref -> mut_ref is XP3003 and ref/mut_ref -> own is XP3006.
    static std::string qualifier_of(const std::string& type);
    std::string expr_qualifier(const ASTNodePtr& expr);
    // Place path of an identifier/field/index chain ("h.items",
    // "vv[0]"), resolving a borrow binding to its origin place;
    // "" when not a provable place.
    std::string place_path_of(const ASTNodePtr& expr);
    std::string root_name_of(const ASTNodePtr& expr);
    // XP3003/XP3006 when `expr` flows into a sink declared with
    // qualifier `want` (a parameter, binding, return, field or
    // payload type). Returns true when an error was reported.
    bool check_qualifier_flow(const std::string& want_type,
                              const ASTNodePtr& expr, const char* context);
    // An `own` sink: XP3006 for borrowed storage, otherwise mark
    // the source moved (whole value or partial place), XP3004
    // when a loop-external value moves inside a loop.
    void apply_own_sink(const std::string& sink_type,
                        const ASTNodePtr& expr, const char* context);
    void mark_moved_place(Symbol* root, const std::string& place,
                          const Span& span);
    void note_place_use(const ASTNodePtr& expr);
    // XP3008: mutating/moving/assigning a container root that an
    // enclosing `for` is iterating (directly, or via keys()/values()).
    void check_iteration_invalidation(const std::string& root,
                                      const Span& span, const char* what);
    // Quiet type inference (no diagnostics, no moved-state
    // effects) for resolving a method receiver's type.
    std::string infer_type_quiet(const ASTNodePtr& expr);
    bool stmt_always_returns(const ASTNodePtr& stmt);
    // Branch-aware moved state (Stage 1b): snapshot the moved flag
    // of every visible variable before a branch, restore it for
    // each alternative branch, then join — a value counts as moved
    // after the branch point if ANY reachable path moved it (and
    // was not reassigned on that path). This removes the linear
    // walk's false positive (`if c { take(xs) } else { xs.len() }`)
    // while keeping use-after-possibly-moved an XP3001.
    struct MovedEntry {
        Symbol* sym; bool moved; Span moved_at;
        std::map<std::string, Span> moved_places;
        bool borrow_invalidated; Span invalidated_at;
    };
    using MovedState = std::vector<MovedEntry>;
    MovedState snapshot_moved();
    void restore_moved(const MovedState& state);
    void join_moved(const MovedState& entry,
                    const std::vector<MovedState>& ends);
    void apply_call_ownership(const std::vector<std::string>& param_types,
                              const ASTNodePtr& call);
    // XP3005 provenance: if `expr` evaluates to a ref borrowing
    // storage that dies when the current pulse returns, return
    // the root local's name ("<temporary>" for a spawn/call
    // temporary); "" when it borrows a ref/mut_ref parameter,
    // `self`, a global, or provenance is not provable. Tracks
    // refs forwarded through calls whose return type is
    // ref/mut_ref (the result borrows whichever ref argument
    // rooted at a local) and through bindings (Symbol::ref_origin).
    std::string ref_origin_of(const ASTNodePtr& expr);
    // XP3006 provenance: if `expr` is rooted at borrowed storage
    // (a ref/mut_ref parameter, `self`, a field/element of one, a
    // ref binding or ref-returning call rooted at one), return
    // the borrowed root's name; "" when owned here or unprovable.
    std::string borrowed_origin_of(const ASTNodePtr& expr);
    std::string check_call(const ASTNodePtr& n, const std::string& expected = "");
    std::string check_assign(const ASTNodePtr& n);
    std::string check_binary_op(const ASTNodePtr& n);

    // ── Closures / function values (v0.1.1 Stage 4) ─────────────
    // A closure type is written `pulse(int) -> int` (the existing
    // keyword as type constructor — see include/xphage/fn_type.hpp).
    // check_lambda type-checks a lambda against its expected type,
    // runs capture analysis, and annotates the node for every
    // backend: attrs["fn_type"] (canonical signature) and
    // attrs["captures"] ("name:type;name:type", snapshot order).
    // Captures are BY VALUE: at creation each captured variable's
    // current value is copied into a heap environment shared by
    // every copy of the closure, so mutating a captured `shadow`
    // inside the closure persists across calls (and through copies)
    // but never touches the original local. No dangling references.
    std::string check_lambda(const ASTNodePtr& expr, const std::string& expected);
    // Call through a function-typed value: arity + argument types.
    std::string check_closure_call(const ASTNodePtr& call, const std::string& fn_type,
                                   const std::string& callee_desc);
    // Reports XP2065 when a closure-typed value flows somewhere a
    // different signature is required. Non-closure mismatches stay
    // with the passes that own them (numeric typer, backends).
    bool check_assignable(const std::string& expected, const std::string& actual,
                          const Span& span, const char* context,
                          const std::vector<std::string>& abstract_names = {});
    // Type-string validation shared by every declaration site:
    // nexus-as-type anywhere inside, closure as Map key / Set element,
    // and XP3007 stored borrows. `borrow_boundary` is true only where
    // a top-level ref/mut_ref is a passing/binding qualifier (a
    // parameter, return type, or local binding annotation); stored
    // positions (forge field, enum payload, global/flux/const,
    // generic argument, tuple element, spawn/cast type) reject it.
    // A function type re-opens the boundary for its own parameters
    // and return type wherever the closure itself is stored.
    void validate_type_string(const std::string& type_str, const Span& span,
                              const char* what, bool borrow_boundary = false);
    // XP2076: closure shapes in an extern "C" signature (only a
    // `pulse() -> int` parameter crosses, as a task box).
    void check_extern_decl(const ASTNodePtr& n);
    void declare_sym(Symbol sym);
    // ── Lysogen Phase 2: capsule ownership ────────────────────
    // `capsule [name] { ... }` is a lexical arena region. The
    // checker proves no aggregate allocated inside escapes it
    // (XP3009): assignment/return/yield of an aggregate to
    // shallower storage, storing into an outer container, a
    // call whose summary escapes the parameter, an extern (FFI)
    // aggregate argument, and task/quantum/absorb thread escape
    // are all rejected with a teaching fix. Scalars and output
    // cross freely. Escape classification of every aggregate
    // binding also feeds the allocation report.
    int capsule_depth_ = 0;
    std::vector<std::string> capsule_names_;
    struct AllocEntry {
        std::string pulse, name, type, cls;
        std::string region; // capsule name@depth, or caller/global
        // Per-allocation-site region variable (a0, a1, …):
        // every site is quantified over its own variable in
        // the allocation report, Tofte–Talpin style.
        std::string site_var;
        uint32_t line = 0;
    };
    std::vector<AllocEntry> alloc_entries_;
    void note_alloc_binding(const Symbol& sym);
    void note_alloc_escape(const ASTNodePtr& expr, const std::string& cls);
    std::string build_allocation_report() const;
    void capsule_escape_error(const Span& span, const std::string& what);
    void check_capsule_call(const ASTNodePtr& call);
    // Inferred region summary of a lambda literal, in the
    // same vocabulary as a pulse summary: which parameters
    // the body stores beyond the call, and whether an
    // aggregate result is fresh (caller's region), a
    // forwarded parameter, or unprovable. Closures live in
    // regions like every other value (Tofte & Talpin, POPL
    // 1994); a let-bound literal whose body is visible gets
    // a summary, as does a closure-typed field initialised
    // from a literal in a spawn. A closure forwarded
    // through a parameter is conditional: a pulse passing
    // an aggregate parameter to its closure parameter
    // records stores_params_via_closure, and the call
    // site's supplied closure summary decides.
    struct LambdaRegion {
        std::set<int> stores_params;
        std::set<int> return_params;
        bool return_fresh = false;
        bool return_unknown = false;
    };
    LambdaRegion lambda_region_summary(const ASTNodePtr& lambda);
    // Record closure-field lambda literals from a binding
    // initializer (`spawn Forge { f: |..| .. }`, or a copy
    // of a binding that has them) into the symbol.
    // Visible lambda a call returns: the callee's closure
    // return summary, resolving a parameter-field summary
    // against the argument actually supplied.
    ASTNodePtr returned_lambda_of(const ASTNodePtr& call);
    // Returned-receiver summary: a call whose every return
    // path yields exactly the receiver (`return self`) or
    // exactly one parameter (`return h`), mutating neither
    // and calling nothing unknown, returns that supplied
    // value itself — so its closure fields keep their
    // summaries across the call (`h.me().score`,
    // `shadow a = pick(h)` then `a.score`). Mixed return
    // sources, a mutated receiver/parameter or an unknown
    // call stay conservative. Returns the supplied
    // receiver/argument expression, or nullptr.
    ASTNodePtr returned_receiver_of(const ASTNodePtr& call);
    // Visible lambda behind a closure-field read whose root
    // is a binding (`h.score`, `o.inner.score`) or a
    // returned-receiver call (`h.me().score`,
    // `pick(h).inner.score`).
    ASTNodePtr closure_field_lambda_of(const ASTNodePtr& expr);
    void note_field_lambda_literals(Symbol& sym,
                                    const ASTNodePtr& init);
    // Vec/Map element closure-field summaries (see
    // Symbol::elem_field_lambda_literals): seed from a
    // binding initializer, merge a pushed/stored element
    // by intersection, and read the visible field lambda
    // behind `hs.get(i).score` / `m.get(k).score` /
    // `m.values().get(i).score` / `shadow a = hs.get(i)`.
    // Nested containers carry the element-of-element
    // summary under a `*.` path prefix
    // (`outer.values().get(i).get(k).score`), merged by
    // the same intersection; value-copy store semantics
    // mean a later mutation of the stored inner
    // container cannot reach the stored snapshot.
    // `elem_container_symbol` resolves the tracked
    // container behind a binding or a Map `values()`
    // snapshot projection; `elem_summary_of` resolves
    // the element summary behind a binding, a `values()`
    // projection or a `get` extraction (stripping one
    // `*.` level), returning false when untracked.
    void note_elem_field_literals(Symbol& sym,
                                  const ASTNodePtr& init);
    void merge_elem_field_literals(Symbol& sym,
                                   const ASTNodePtr& elem);
    ASTNodePtr elem_field_lambda_of(
        const ASTNodePtr& get_call,
        const std::string& field_path);
    Symbol* elem_container_symbol(
        const ASTNodePtr& expr);
    bool elem_summary_of(
        const ASTNodePtr& expr,
        std::map<std::string, ASTNodePtr>& out);
    // ── Lysogen Phase 6: Echo + FFI safety ───────────────────
    // Syntactic proof pass (runs before body checking, identical
    // for every backend, no runtime cost): a two-bit structural
    // Send/Sync summary per type (fields, elements, generic
    // arguments and closure captures recurse; no annotation).
    // A task/Echo child may not touch a mutable global/flux
    // (XP3015, also via methods), capture a non-Send value or a
    // ref/mut_ref alias (XP3016), or share a non-Sync value —
    // a mutated closure environment, a concurrently invoked
    // work closure, a closure-typed field (XP3019). Snapshot
    // copies, immutable globals, channels, atomics, mutexes
    // and generational handles are the shareable paths. Extern
    // FFI contracts are validated (XP3017 malformed, provably
    // violated, or thread(main|unsafe) called from a child;
    // XP3018 warning when a pointer/callback extern declares
    // no contract). Trusted boundaries, stated honestly in the
    // docs: a closure forwarded through a parameter, foreign
    // code behind a contract, stdlib internals.
    void check_echo_ffi_safety(const Program& prog);
    // Polonius-style loan liveness (XP3020): each local
    // ref/mut_ref binding is a loan over an origin place set;
    // backward liveness over the statement tree (branches join,
    // loops fixpoint) decides where the loan is live, and a
    // mutation of the origin at a point where the loan is live
    // afterwards invalidates it. Mutation through a local
    // mut_ref loan is a lost write (the binding is a snapshot,
    // not an alias) and is named as such.
    void check_loan_liveness(const Program& prog);
    int root_capsule_depth(const ASTNodePtr& expr);
    // Capsule depth of a value expression: a binding's
    // declared depth, or the current depth for a fresh
    // aggregate built here. Only a value at depth >= the
    // innermost capsule can dangle when stored outward.
    int value_capsule_depth(const ASTNodePtr& expr);
    // Visible lambda behind a closure-valued expression
    // (literal, let-bound binding, closure field, maker
    // call), or nullptr when unresolvable.
    ASTNodePtr visible_lambda_of(const ASTNodePtr& expr);
    int current_boundary() const { return boundary_stack_.empty() ? 0 : boundary_stack_.back(); }

    // Forge field types ("Type" -> field -> type) and impl method
    // signatures, so a member access / method call has a type —
    // needed to call a closure stored in a forge field and to type
    // `atom f = obj.handler`.
    std::unordered_map<std::string, std::unordered_map<std::string, std::string>> forge_fields_;
    std::unordered_map<std::string, std::vector<std::string>> forge_tparams_;
    struct MethodInfo {
        FunctionSig sig;
        std::vector<std::string> type_params; // impl<T> receiver parameters
        bool is_assoc = false;
        PulseSummary summary;
    };
    std::unordered_map<std::string, PulseSummary> pulse_summaries_;
    // Enclosing `for` iterations whose container root must not be
    // mutated/moved in the body (XP3008), innermost last.
    struct IterFrame { std::string root; std::string place; };
    std::vector<IterFrame> iter_stack_;
    // >0 while checking the base chain of a member/index access or
    // a plain assignment target: the root identifier there is a
    // place root, not a whole-value use (partial-move rules).
    int place_root_depth_ = 0;
    std::unordered_map<std::string, MethodInfo> method_sigs_; // "Type::method"
    bool has_explicit_main_ = false;
    int realm_depth_ = 0;
    int loop_depth_ = 0;
    // >0 while checking a branch arm, probe arm, loop
    // body, lambda body or short-circuit right operand:
    // a closure-field reassignment there may not run, or
    // may run after the join, so it installs no region
    // summary (the erase still applies).
    int cond_depth_ = 0;
    std::vector<int> boundary_stack_;
    int next_boundary_ = 1;
    bool in_field_default_ = false;
    std::string current_decl_name_;          // binding being initialised (self-capture check)
    std::vector<std::vector<std::string>> return_types_stack_;
    int inferring_lambda_ret_ = 0;
    int lambda_depth_ = 0;                  // nested lambda depth (self-capture check)           // >0 while a lambda return type is being inferred
    std::vector<ASTNodePtr> deferred_propagate_;

    // ── Generics: basic bound validation ────────────────────────
    // type_name implements bound_nexus if an `impl bound_nexus for
    // type_name { ... }` was seen anywhere in the program (recorded
    // in impl_registry_ by a pre-pass — see collect_impls). Returns
    // true (permissively) when bound_nexus is empty (no bound to
    // check) or when type_name itself couldn't be determined (e.g.
    // an argument expression check_expr can't infer a type for) —
    // in both cases there's nothing concrete to validate against, and
    // silently accepting is preferable to a false-positive error on
    // code this pass simply doesn't have enough information about.
    bool satisfies_bound(const std::string& type_name, const std::string& bound_nexus) const;
    // A bound may be several nexus joined by '+' ("Ord+Clone"). Returns
    // the first one `type_name` does not satisfy, or "" when it
    // satisfies all of them.
    std::string first_unsatisfied_bound(const std::string& type_name, const std::string& bound) const;
    bool satisfies_one_bound(const std::string& type_name, const std::string& bound_nexus) const;

    // ── nexus conformance ───────────────────────────────────────
    // `impl N for T` must provide every method of N that has no default
    // body, with the same arity and (with `Self` = T) the same
    // parameter/return types, and may not add methods N does not
    // declare (those belong in an inherent `impl T { }`).
    void check_impl_conformance(const ASTNodePtr& impl);
    // A nexus is a compile-time contract, not a type: it can be a
    // generic bound (`<T: Animal>`) but not a parameter/field/variable
    // type (that would need dynamic dispatch, which is not supported).
    void check_not_nexus_type(const std::string& type_str, const Span& span, const char* what);
    // Every name in a type parameter's bound must be a declared nexus
    // (or the built-in `Numeric`).
    void check_bound_names(const ASTNodePtr& type_param);
    std::unordered_map<std::string, const ASTNode*> nexus_nodes_; // nexus name -> its NexusDecl
    // Coherence (XP2022): impls already seen, so a second
    // `impl N for T` — duplicate, alpha-renamed generic, or a
    // generic impl overlapping a concrete one (`Box<T>` beside
    // `Box<int>`) — is rejected by the analyzer instead of
    // leaking a backend redefinition error. The receiver is
    // realm-qualified; `params` are the impl's type parameters,
    // which unify with any type in the overlap check.
    struct SeenNexusImpl {
        std::string nexus;
        std::string qrecv;
        std::vector<std::string> params;
    };
    std::vector<SeenNexusImpl> seen_nexus_impls_;
    // Orphan rule (XP2023): where each nexus and each forge/enum
    // type was declared — in the program's own files (local) or
    // in a stdlib module (`library/<mod>/<mod>.xh`, foreign).
    // Bare and realm-qualified names both register. An impl in
    // user code of a foreign nexus for a foreign receiver
    // (primitive, builtin, or stdlib type) is an orphan: only
    // the package that owns the nexus or the type may define
    // it, so coherence survives across the stdlib boundary.
    // Dependency packages are told apart by package origin
    // (nearest `xpm.toml` ancestor): an impl in one package
    // of another package's nexus for a third package's (or a
    // primitive/builtin) type is an orphan too.
    std::unordered_set<std::string> local_nexus_names_;
    std::unordered_set<std::string> stdlib_nexus_names_;
    std::unordered_set<std::string> local_type_names_;
    std::unordered_set<std::string> stdlib_type_names_;
    // Package origin of each nexus/type declaration: the
    // nearest ancestor directory holding an `xpm.toml`
    // (the XPM package root), "stdlib" for stdlib modules,
    // or "" when no manifest is found (origin unknown —
    // the dependency boundary is then not enforced, so
    // manifest-less programs keep the old behaviour).
    std::unordered_map<std::string, std::string> nexus_origins_;
    std::unordered_map<std::string, std::string> type_origins_;
    std::vector<std::string> realm_stack_;                        // collect_impls: enclosing realms
    // ── associated (receiver-less) functions: `Type::f()`, `T::f()` ──
    std::unordered_map<std::string, std::unordered_set<std::string>> assoc_fns_; // bare receiver type -> fn names
    std::unordered_set<std::string> forge_names_;                                 // bare forge names
    std::unordered_set<std::string> realm_names_;
    std::unordered_map<std::string, std::string> fn_type_params_;                 // type param in scope -> bound ("A+B")
    void check_assoc_path_call(const ASTNodePtr& call);
    // Walks the whole program once, before any call-site checking,
    // recording every `impl Nexus for Type { ... }` into
    // impl_registry_.
    void collect_impls(const ASTNodePtr& n);
    std::unordered_map<std::string, std::unordered_set<std::string>> impl_registry_; // nexus -> {types implementing it}

    // ── `?` (error propagation) validation ───────────────────────
    // `expr?` returns early from the ENCLOSING pulse, so it is only
    // meaningful when that pulse itself returns a Result-like or
    // Option-like enum, and only applies to a value of such a type. An
    // enum is "Result-like" when it has `Ok(T)` and `Err(E)` variants and
    // "Option-like" when it has `Some(T)` and a fieldless `None` —
    // decided by shape, not by the enum's name, so a user-declared
    // Result/Option (the language defines them as ordinary generic
    // enums) and any enum with the same shape all qualify.
    struct TryShape {
        enum Kind { NotTry, ResultLike, OptionLike } kind = NotTry;
        std::string enum_name;
        std::string ok_type;    // payload of Ok / Some, type args substituted
        std::string fail_type;  // payload of Err (empty for Option-like)
    };
    TryShape try_shape_of(const std::string& type_str) const;
    void check_propagate(const ASTNodePtr& expr);
    void check_fstring_propagate(const ASTNodePtr& expr);
    std::unordered_map<std::string, const ASTNode*> enum_decl_nodes_; // enum name -> its EnumDecl
    std::string                     current_fn_name_;      // empty outside any pulse
    std::string                     current_fn_ret_;       // declared return type; empty = returns nothing
    std::vector<std::string>        current_fn_tparams_;   // enclosing pulse's own type parameters
    // Type parameters of a generic call still unbound while its
    // arguments are checked: a closure argument's annotated
    // parameter/return types (and its body's return type) are
    // evidence that binds them at the call site, so checks against
    // a type mentioning one are shape checks, not mismatches.
    std::vector<std::string>        inference_tparams_;

    // ── Diagnostic helpers ──────────────────────────────────────
    void error(const std::string& code, const Span& span, const std::string& msg,
               uint32_t underline_len = 1,
               std::optional<std::string> help = std::nullopt,
               std::optional<Span> secondary = std::nullopt,
               const std::string& secondary_label = "",
               std::optional<std::string> suggested_replacement =
                   std::nullopt);
    void warning(const std::string& code, const Span& span, const std::string& msg,
                 uint32_t underline_len = 1,
                 std::optional<std::string> help = std::nullopt);

    // Builtin/runtime function table: names the analyzer should
    // treat as always-resolved, since their real definitions are
    // injected by the transpiler/runtime rather than declared in
    // user XPhage source. Populated from the same name lists the
    // transpiler itself uses (math/string/io/collections runtime,
    // core_ops.cpp), so the two stay in sync by construction rather
    // than by two people remembering to update both places.
    void seed_builtins();
};

} // namespace xphage::sema
