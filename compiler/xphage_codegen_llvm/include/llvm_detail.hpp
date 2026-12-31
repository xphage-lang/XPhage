#pragma once
// xphage_codegen_llvm internal: LLVM includes + ASTCodegen declaration.
// ============================================================
// xphage_codegen_llvm — LLVM AST Visitor Backend
// Phase 1-3: complete codegen. No C++ intermediate.
// LLVM 16-21 compatible via version-gated macros.
// AeonCoreX Lab
// ============================================================
#include "codegen_llvm.hpp"
#include "xphage/ast.hpp"
#include "xphage/fn_type.hpp"
#include "lexer.hpp"
#include "parser.hpp"

#ifdef ENABLE_LLVM
#include <llvm/Config/llvm-config.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/Verifier.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/Type.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/BasicBlock.h>
#include <llvm/IR/GlobalVariable.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/Target/TargetOptions.h>

// Host triple / target detection (moved in LLVM 17)
#if LLVM_VERSION_MAJOR >= 17
  #include <llvm/TargetParser/Host.h>
  #include <llvm/TargetParser/Triple.h>
#else
  #include <llvm/Support/Host.h>
  #include <llvm/ADT/Triple.h>
#endif

// CodeGenFileType moved in LLVM 18
#if LLVM_VERSION_MAJOR >= 18
  #include <llvm/Support/CodeGen.h>
  #define XP_OBJ_FILETYPE llvm::CodeGenFileType::ObjectFile
  #define XP_ASM_FILETYPE llvm::CodeGenFileType::AssemblyFile
#else
  #define XP_OBJ_FILETYPE llvm::CGFT_ObjectFile
  #define XP_ASM_FILETYPE llvm::CGFT_AssemblyFile
#endif

// Pass manager
#if LLVM_VERSION_MAJOR >= 16
  #include <llvm/Passes/PassBuilder.h>
  #include <llvm/Analysis/CGSCCPassManager.h>
  #include <llvm/Analysis/LoopAnalysisManager.h>
  #define XP_USE_NEW_PM 1
#endif
#include <llvm/IR/LegacyPassManager.h>

// Reloc model
#if LLVM_VERSION_MAJOR >= 16
  #include <optional>
  #define XP_RM std::optional<llvm::Reloc::Model>
#else
  #define XP_RM llvm::Optional<llvm::Reloc::Model>
#endif

#include <unordered_map>
#include <vector>
#include <string>
#include <memory>
#include <iostream>
#include <fstream>
#include <chrono>
#include <stdexcept>
#include <unordered_set>
#include <cctype>
#include <algorithm>
#include <functional>
#include <cstdlib>

using namespace llvm;

// LLVM 23: BasicBlock::getTerminator() asserts on a block with
// no terminator (it used to return nullptr); the nullable query
// is hasTerminator()/getTerminatorOrNull(). All our call sites
// ask "is this block already terminated?" while building IR, so
// route them through this helper. Behaviour on LLVM <= 22 is
// exactly the old getTerminator() != nullptr check.
static bool xp_has_terminator(BasicBlock* bb) {
    if (!bb) return false;
#if LLVM_VERSION_MAJOR >= 23
    return bb->hasTerminator();
#else
    return bb->getTerminator() != nullptr;
#endif
}

// ─────────────────────────────────────────────────────────────
// ASTCodegen — the visitor that turns AST → LLVM IR
// ─────────────────────────────────────────────────────────────
class ASTCodegen {
public:
    LLVMContext&      ctx;
    IRBuilder<>       B;
    Module&           M;
    // ── Symbol table: name → alloca ptr ───────────────────────
    struct Scope {
        std::unordered_map<std::string, Value*>    vars;      // name → alloca
        std::unordered_map<std::string, Type*>     var_types; // name → LLVM type
        std::unordered_map<std::string, Function*> fns;       // name → Function
        // name → SOURCE type string ("Vec<int>", "Vec<str>", ...). LLVM's
        // opaque pointers erase what a `ptr` points to, so a Vec<int> and
        // a Vec<str> are indistinguishable by LLVM type alone; the
        // element type is needed to read an element back correctly.
        // Lives in Scope so it shadows/pops exactly like vars/var_types.
        std::unordered_map<std::string, std::string> var_src;
    };
    std::vector<Scope>  scopes;
    // LLVM function name -> its declared SOURCE return type string ("Vec<str>").
    // LLVM's opaque pointers erase what a returned `ptr` points to, so a
    // variable initialised from a call needs this to learn it holds a
    // Vec<str> (its element type decides how `.get(i)` is read back).
    std::unordered_map<std::string, std::string> fn_ret_src_;
    // Function name -> declared parameter SOURCE types, aligned with the
    // LLVM parameter list (a method's self is an empty first entry).
    std::unordered_map<std::string, std::vector<std::string>> fn_param_src_;
    // Closures (Stage 4): a closure value is the fat pointer {fn, env};
    // lifted lambda bodies are __xp_closure_N(env, params...), and a named
    // pulse used as a value gets a cached env-ignoring wrapper.
    unsigned closure_counter_ = 0;
    std::unordered_map<std::string, Function*> pulse_value_wrappers_;
    // Per-type deep-clone functions emitted on demand by clone_fn_for
    // (see the composite element storage section): source type string
    // -> the __xpclone_* Function that produces an independent copy.
    std::unordered_map<std::string, Function*> clone_fns_;
    std::unordered_map<std::string, Function*> destroy_fns_;
    std::unordered_map<std::string, Function*> eq_fns_;
    // Deterministic ownership (Stage 5): slots in the function being
    // generated whose value this frame owns and must destroy before
    // returning (and before overwriting). Registration is by slot
    // pointer, so a declaration re-executed in a loop reuses its one
    // entry and releases the previous iteration's value on store.
    // ref/mut_ref parameters, by-ref forge copy-ins, `self`, globals
    // and flux are never registered: they alias someone else's value.
    struct OwnedSlot { Value* slot; Type* ty; std::string src; };
    std::vector<OwnedSlot> cur_owned_;
    bool owned_active_ = false;
    // Statement temporaries: fresh owned values an expression
    // creates that no owned slot/container/return takes over
    // (a discarded `v.set(0, a)` result clone, `m.get(k).len()`
    // receiver clone, a literal argument, `make().field`).
    // gen_expr records them in the innermost temp scope;
    // gen_stmt destroys what remains at statement end. Consumers
    // that take ownership without cloning (binding/field/
    // container store of a fresh value, return, own argument)
    // mark the temp transferred. This is the deterministic-free
    // parity the native backend gets from slot classification:
    // aggregate temporaries no longer live to process exit.
    struct TempValue { Value* v; std::string src; bool transferred = false;
                       const ASTNode* node = nullptr; };
    std::vector<std::vector<TempValue>> temp_scopes_;
    void mark_temp_transferred(Value* v);
    void mark_temp_transferred_node(const ASTNode* node);
    void push_temp_scope();
    void pop_temp_scope();
    // (global, initialiser expression) for each top-level `flux` when the program has
    // an explicit main; stored at the top of main's body.
    std::vector<std::pair<GlobalVariable*, const ASTNode*>> pending_flux_inits_;
    // Names of top-level const/atom globals the gen_module pre-pass already
    // created (explicit-main programs), so their per-declaration cases do
    // not create a second, never-initialised global under the same name.
    std::unordered_set<std::string> precreated_globals_;
    // `use Realm::member` import aliasing — bare name -> fully
    // qualified name (e.g. "circle_area" -> "Geometry::circle_area").
    // Mirrors ir_lower.cpp's identical IRBuilder::use_aliases; see its
    // own comment for the full rationale. Populated by a pre-pass in
    // gen_module, before any real codegen, so a `use` appearing
    // anywhere resolves regardless of declaration order relative to
    // its call sites — consulted wherever an unqualified name is
    // resolved to a real Function (currently just CallExpr's callee
    // resolution; a bare-identifier VALUE reference to a qualified
    // const/atom/flux via `use` is a separate, not-yet-implemented
    // gap — see gen_module's UseDecl case).
    std::unordered_map<std::string, std::string> use_aliases;
    // Loop stack for break/continue
    struct LoopInfo { BasicBlock* cond; BasicBlock* end; int capsule_depth = 0; };
    std::vector<LoopInfo> loop_stack;
    // Capsule arena nesting (Lysogen Phase 2); exits are emitted
    // on every path crossing a capsule boundary.
    int capsule_depth_ = 0;
    // Owned slots that existed at each capsule entry. Slots
    // created inside a capsule hold arena values: at exit they
    // are nulled (bulk release owns them) and dropped from
    // cur_owned_, except closure slots, released first so the
    // env destructor runs while the arena is live.
    std::vector<std::unordered_set<Value*>> capsule_owned_;
    void emit_capsule_exit_one(bool pop_state = true, int level = -1);
    // Crossing exits (break/continue/return/`?`) are alternative
    // paths to the block-end exit still to be generated: emit
    // the nulling + exit call without mutating compile-time
    // owned state.
    void emit_capsule_exits(int to_depth);
    // `vortex ... finally { ... }` cleanup blocks currently being
    // generated, innermost last — the LLVM analogue of the IR
    // builder's finally stack. The block is inlined on every
    // exit path that crosses it (fallthrough in the VortexStmt
    // case; return/break/continue/`?` through emit_finally_exits),
    // with the scope snapshot taken at vortex entry so it sees
    // the enclosing scope, never try-local shadows.
    struct FinallyCtx {
        const ASTNode* block; // the finally Block
        size_t loop_depth = 0;
        int capsule_depth = 0;
        std::vector<Scope> scopes;
    };
    std::vector<FinallyCtx> finally_stack_;
    void emit_finally_exits(Function* fn, size_t min_loop_depth,
                            int capsule_target);
    // xprt external function cache
    std::unordered_map<std::string, FunctionCallee> xprt_cache;
    // Forge struct types
    std::unordered_map<std::string, StructType*>        forge_types;
    // Enum (sum type) registry. An enum value is the LLVM struct
    //   %enum.<Name> = type { i32 tag, [W x i64] payload }
    // where W is the payload width, in 8-byte words, of the WIDEST variant.
    // Each variant lays its fields out at running word offsets. A scalar
    // (int, bool, double, or a str/Vec pointer) takes one word; a nested
    // enum is stored INLINE and takes its full struct width, and a forge
    // payload is stored INLINE too, flattened field by field, so both
    // Result<Option<int>, str> and Result<str, IoError> are plain values
    // with no hidden allocation.
    // Generic enums need nothing special: monomorphization has already
    // turned Option<int> into the concrete enum `Option__int` before this
    // backend runs, so it is registered and sized exactly like a
    // hand-written one. A directly recursive enum cannot be inline and is
    // rejected with a clear error (it needs an indirect payload; future work).
    struct EnumVariantInfo {
        std::string              name;
        unsigned                 tag;
        std::vector<std::string> field_types;  // source type strings, in order
        // Word (8-byte) offset and width of each field inside the payload
        // area. Scalars are 1 word; a nested enum is INLINE, so it takes
        // its whole struct width (1 tag word + its own payload words) —
        // no heap allocation, value semantics preserved.
        std::vector<unsigned>    field_off;
        std::vector<unsigned>    field_words;
    };
    struct EnumInfo {
        StructType*                  type = nullptr;
        unsigned                     slots = 0;   // payload width in words = widest variant
        std::vector<EnumVariantInfo> variants;
    };
    // Enum declarations by name, kept so an enum can be sized on demand
    // when another enum's layout depends on it (inner before outer).
    std::unordered_map<std::string, const ASTNode*> enum_decls;
    std::unordered_set<std::string>                 enum_sizing;  // cycle detection
    std::unordered_map<std::string, EnumInfo> enum_types;
    std::unordered_map<std::string, std::vector<std::string>> forge_fields;
    // Forge declarations by name and each forge's field SOURCE type
    // strings (declaration order, parallel to forge_fields' names). An
    // enum payload can carry a forge by value — stored INLINE in the
    // payload words, flattened field by field exactly the way a nested
    // enum is stored inline — so sizing an enum (Pass 1a, before any
    // forge StructType exists) needs the forge's field types from its
    // declaration, not from its LLVM type.
    std::unordered_map<std::string, const ASTNode*> forge_decls;
    std::unordered_map<std::string, std::vector<std::string>> forge_field_types;
    std::unordered_set<std::string>                 forge_sizing;  // cycle detection
    // forge -> field -> the AST of its `= default` expression, for fields a
    // `spawn` omits.
    std::unordered_map<std::string, std::unordered_map<std::string, const ASTNode*>> forge_defaults;
    // Method receivers: variable name ("self") -> the forge it points to.
    // `self` is a pointer parameter; every other forge variable is an
    // alloca holding the struct itself. Scoped to the function being
    // generated (see the guard in gen_pulse).
    std::unordered_map<std::string, std::string> self_forge_;
    // Pulse currently being generated (qualified name), so a bare
    // realm-member type or pulse name used inside its realm
    // resolves to that realm's member.
    std::string cur_fn_name_;
    // ── By-reference forge parameters (`ref Rng` / `mut_ref Rng`) ──
    // A forge passed by value is a struct value; a forge passed via
    // `ref`/`mut_ref` must alias the CALLER's storage, or a mutating
    // callee silently writes into its own copy and the caller never
    // sees the change (the splitmix64 repro: LLVM printed the first
    // value three times and the seed unchanged). LLVM has no reference
    // parameters, so the ABI is: the parameter is a `ptr` to the
    // caller's struct, the callee copy-ins into a local alloca on
    // entry, and a `mut_ref` parameter is copied back out before every
    // return. Function name -> per-parameter struct type for the
    // by-reference parameters (nullptr for ordinary parameters,
    // including a method's `self` at index 0, which is already a ptr).
    std::unordered_map<std::string, std::vector<Type*>> fn_byref_params_;
    // Copy-out state for the function currently being generated:
    // (incoming ptr, local alloca, struct type) for each `mut_ref`
    // forge parameter. Saved/restored by gen_pulse like self_forge_.
    struct CopyOut { Value* incoming; Value* local; Type* ty; };
    std::vector<CopyOut> cur_copyouts_;
    // The value type a `ref T` / `mut_ref T` parameter aliases, or
    // nullptr when the type string is not a by-reference parameter.
    // Every T qualifies -- forge, enum, tuple, closure, Vec/Map/Set
    // and str handles, and scalars. (This used to cover forges
    // only, on the theory that handles "already share through
    // their pointer" and scalars were by value; both were silent
    // wrong answers: `mut_ref int`/`mut_ref str` mutations never
    // reached the caller, and reassigning a `mut_ref Vec` binding
    // was lost the same way.)
    Type* byref_forge_struct(const std::string& t, bool* is_mut = nullptr);
    // The LLVM parameter type for a declared parameter type string:
    // `ptr` for a by-reference forge parameter, the value type otherwise.
    Type* param_llvm_type(const std::string& t);
    // Record a function's by-reference parameter layout (aligned with
    // its LLVM parameter list) for call sites to consult.
    void record_byref(const std::string& fname,
                      const std::vector<std::string>& ptypes,
                      bool self_first = false);
    Type* byref_struct_at(Function* fn, size_t idx);
    // Copy every live `mut_ref` forge parameter back to its caller
    // before a return. Must be emitted at the builder's current
    // insertion point, in the current function.
    void emit_copy_outs();
    // The address to pass for a by-reference forge argument: the
    // argument place's own storage when it is addressable, a fresh
    // temporary holding the value otherwise (spawn already yields the
    // address of its fresh alloca, which is used directly).
    Value* gen_byref_arg(const ASTNode& e, Type* sty);
    // An addressable place: where a value lives, its LLVM type, and — when
    // that value is itself a forge — the forge's name.
    struct Place { Value* addr = nullptr; Type* ty = nullptr; std::string forge; };
    static std::string forge_name_of(Type* t);
    // Resolves an lvalue expression — `x`, `self`, `a.b`, `self.items.c` —
    // to the address of the storage it names. This one routine is what
    // field reads, field assignment and method-call receivers all share,
    // so a receiver such as `b.items` or `self.inner` addresses the REAL
    // object (never a copy). Returns an empty Place when the expression is
    // not an addressable forge place.
    Place gen_place(const ASTNode& n);
    // Name of the forge an expression evaluates to, resolved WITHOUT emitting
    // any IR — for type inference at a declaration (`atom c = b.rebox(9)`),
    // where the result's type must be known before the initializer is
    // generated. Handles variables, `self`, and field chains.
    // ── Closure / tuple type-string helpers ───────────────────
    static bool is_fn_src(const std::string& t);
    static bool is_tuple_src(const std::string& t);
    static std::vector<std::string> tuple_elem_types(const std::string& t);
    // Source types worth remembering in var_src: anything whose LLVM
    // type erases information a later use needs.
    bool needs_src(const std::string& t);
    Type* closure_ty();
    bool is_closure_ty(Type* t);
    std::string static_forge_of(const ASTNode& e);
    // The SOURCE type string an expression evaluates to, derived WITHOUT
    // emitting IR ("" when unknown). Handles variables and forge-field
    // chains (`bag.items`, `w.item.parts`): the field's declared source
    // type comes from forge_field_types. Used to resolve collection
    // method calls whose receiver is a field place rather than a plain
    // variable, and to type their results.
    std::string static_src_of(const ASTNode& e);
    // The LLVM type an expression evaluates to, derived WITHOUT emitting IR
    // (nullptr when it cannot be determined). Used to size the slot of an
    // un-annotated `atom x = <expr>` before the initializer is generated:
    // the old rule was a growing list of recognised initializer shapes with
    // an `i64` fallback, so any other shape — `"pe" + "ar"`, `a * 1.5`,
    // `p.name`, `obj.len()` — silently got an integer slot and the first
    // use of it was ill-typed IR (or, worse, a wrong value).
    Type* static_type_of(const ASTNode& e);
    // The Function an `obj.method(...)` call resolves to, or null.
    Function* method_callee_of(const ASTNode& call);
    // Value coercions shared by call arguments, field stores and defaults:
    // spawn/enum construction return a POINTER to a fresh alloca holding
    // the struct; a struct slot wants the struct VALUE, so load through
    // it. Numeric values convert to the expected width. Else unchanged.
    Value* coerce_value(Value* v, Type* want);
    explicit ASTCodegen(LLVMContext& c, Module& m);
    // ── Type helpers ──────────────────────────────────────────
    // Resolve a bare type name written inside a realm to the
    // realm-qualified declaration (`Shape` inside
    // `Geometry::area` -> `Geometry::Shape`); two realms may
    // declare same-named types, so the enclosing pulse's realm
    // wins, then a unique suffix match.
    std::string resolve_type_name(const std::string& t);
    // Qualify bare realm-sibling type names inside a type string
    // against an explicit realm prefix: Vec<Bag> in Geo becomes
    // Vec<Geo::Bag>. Source-type strings (var_src, field types,
    // return types) must carry the qualified name, or member /
    // method resolution looks up a top-level Bag that does not
    // exist. Already-qualified and non-sibling names pass through.
    std::string qualify_src(const std::string& t,
                            const std::string& prefix);
    // Qualify against the enclosing function's realm, innermost
    // outward (a method Geo::Bag::sum resolves Geo siblings).
    std::string qualify_src_here(const std::string& t);
    static std::string realm_prefix_of(const std::string& qualified);
    Type* xp_type(const std::string& t_in);
    // XpStr* is an opaque ptr in LLVM 17+, i8* before
    Type* xpstr_ptr_ty();
    Type* opaque_ptr();
    // ── Scope helpers ─────────────────────────────────────────
    void push_scope();
    void pop_scope();
    // Bare global reference inside a realm pulse/method resolves
    // to that realm's own const/flux/atom (Geo::LIMIT), not the
    // first same-named global in another realm. An inner-scope
    // local/parameter of the same name shadows it.
    std::string resolve_var_name(const std::string& name);
    Value* lookup(const std::string& name_in);
    Type* lookup_type(const std::string& name_in);
    Function* lookup_fn(const std::string& name);
    void def_var(const std::string& n, Value* v, Type* t);
    // Allocas belong in the function's entry block. An alloca emitted at
    // the point of declaration executes every time control reaches it, so
    // a declaration inside a loop body reserved NEW stack on every
    // iteration and a long loop overflowed the stack (segfault after
    // ~200k iterations of a loop declaring one variable; found via
    // core's checked_pow_int(1, 1000000)). Hoisting the alloca reuses one
    // slot per declaration -- the same frame layout the C++ backends get
    // from block scope -- while stores/loads stay at the use sites.
    Value* entry_alloca(Type* ty, const std::string& name);
    void def_var_src(const std::string& n, const std::string& src);
    std::string lookup_src(const std::string& n_in);
    // "Vec<int>" -> "int"; empty when `t` is not a Vec<...> type string.
    static std::string vec_elem_type(std::string t);
    static std::string strip_qualifiers(std::string t);
    static std::string trim_ws(const std::string& s);
    // Top-level comma split of a container type string's angle-bracket
    // arguments: "Map<str, Vec<int>>" with kw "Map" -> {"str", "Vec<int>"}.
    // Empty when `t` is not a `kw<...>` type string.
    static std::vector<std::string> container_args(std::string t, const char* kw);
    // "Map<str, int>" -> {"str", "int"}; {"", ""} when not a Map type.
    static std::pair<std::string, std::string> map_kv_type(const std::string& t);
    // "Set<int>" -> "int"; empty when not a Set type.
    static std::string set_elem_type(const std::string& t);
    // True for Vec<...>/Map<...>/Set<...> source type strings — the
    // container kinds whose element/key/value types the LLVM type
    // erases, so a variable's source type must be remembered.
    static bool is_container_src(const std::string& t);
    static bool is_float_key(const std::string& t);
    // The source type a collection method call evaluates to, when it is
    // itself a container (the only case a binding needs to remember):
    // Map.keys/values and Set.to_vec produce Vec<...> snapshots.
    static std::string coll_method_result_src(const std::string& recv_src,
                                              const std::string& method);
    void def_fn(const std::string& n, Function* f);
    // The LLVM symbol name for an XPhage pulse. Only `abs` differs:
    // the stdlib math pulse `abs(x: float) -> float` emitted as
    // `@abs(double)` shadows libc's `abs(int)` at link time (any
    // runtime/object code calling the C function would bind to the
    // double version), the same collision the C++ backends rename
    // away for macOS libc++. The def_fn registry key stays the
    // XPhage name, so call sites resolve unchanged; an
    // `extern "C"` pulse named abs keeps the real symbol
    // (gen_extern does not come through here).
    std::string pulse_symbol_name(const std::string& name);
    // ── xprt function declarations (lazy) ─────────────────────
    FunctionCallee xprt(const std::string& name,
                        Type* ret,
                        std::vector<Type*> params,
                        bool variadic = false);
    // Common xprt shorthands
    FunctionCallee xprt_str_new();
    FunctionCallee xprt_beam_str();
    FunctionCallee xprt_beam_int();
    FunctionCallee xprt_beam_float();
    FunctionCallee xprt_beam_bool();
    FunctionCallee xprt_str_concat();
    // ── XpVec inline fast paths ─────────────────────────────
    // XpVec layout (xprt.h): { void** data; int64 len; int64 cap }.
    // push/get/len are the hot Vec operations; inlining the
    // bounds/capacity check and the slot access avoids a runtime
    // call per element. The slow paths (growth, out-of-range
    // panic with the exact contract message, null Vec) keep the
    // runtime call, so semantics are unchanged.
    Value* vec_field(Value* vptr, int64_t off);
    void vec_push_inline(Value* vptr, Value* slot_word);
    // Raw element word (matching xprt_vec_get_word's return).
    Value* vec_get_inline(Value* vptr, Value* idx,
                          const char* oob_msg = "Vec.get: index out of range");
    Value* vec_len_inline(Value* vptr);
    FunctionCallee xprt_str_from_int();
    FunctionCallee xprt_str_from_float();
    FunctionCallee xprt_str_from_bool();
    FunctionCallee xprt_str_eq_cstr();
    // Global constant char* for a literal (no XpStr allocation):
    // the append fast path appends straight from rodata.
    Value* make_cstr_literal(const std::string& s);
    // Append rhs (an AST node) onto cur in place; a string
    // literal rhs appends from rodata with no temporary XpStr.
    Value* append_value(Value* cur, const ASTNode& rhs_node);
    // ── String literal → global constant + xprt_str_new ──────
    Value* make_str_literal(const std::string& s);
    // ── f-string builder ─────────────────────────────────────
    // Parses raw f-string content, builds XpStr by concatenation
    Value* build_fstring(const std::string& raw, Function* fn,
                         const std::vector<ASTNodePtr>* parts = nullptr);
    // ── Load a value (auto-deref alloca) ──────────────────────
    Value* load_var(const std::string& name);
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
    Value* make_closure_value(Function* fn, Value* env);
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
    Value* live_global_slot(const std::string& name,
                            std::string* qualified);
    // Load a captured variable's snapshot value in the OUTER context.
    Value* gen_capture_value(const std::string& name, const std::string& ty);
    // Define one parameter of a lifted closure body: by-ref forge
    // copy-in/out, plain container/composite deep clone, source type.
    void define_param(const std::string& name, const std::string& ty, Value* arg);
    Value* gen_lambda(const ASTNode& n);
    // A named pulse used as a value: cached env-ignoring wrapper.
    Value* gen_pulse_value(const ASTNode& n);
    // Call through a closure value. arg_nodes are the argument ASTs;
    // first_arg, when set, is a precomputed first argument (pipeline).
    Value* gen_closure_call(const ASTNode& callee_node,
                            const std::vector<const ASTNode*>& arg_nodes,
                            const std::string& fn_type,
                            Value* first_arg = nullptr,
                            const ASTNode* first_arg_node = nullptr);
    // ── Expression codegen ────────────────────────────────────
    Value* gen_expr(const ASTNode& n);
    Value* gen_expr_inner(const ASTNode& n);
    // ── Enum helpers ──────────────────────────────────────────
    // Widen/narrow a value to the uniform 8-byte payload slot type (i64).
    // Every payload field is stored as one i64 so reading variant field j
    // is always "load slot j", independent of the field's own type.
    // ── sized numeric operations ────────────────────────────────────────────
    static bool xs_uint(const std::string& t);
    static std::string attr_ty(const ASTNode& n);
    static std::string name_of_llvm(Type* t);
    // Resize/convert `v` to `want`, taking integer signedness from `sgn`.
    Value* fit_numeric(Value* v, Type* want, bool sgn);
    // Integer division/remainder with the language's panic semantics:
    // by zero -> panic "division by zero"; INT_MIN / -1 -> panic
    // "division overflow" (never SIGFPE, never poison/0). Matches the
    // transpiler/XIL helpers and the native backend.
    Value* checked_idiv(Value* L, Value* R, bool uns, bool rem);
    // One binary operator in sized type `ty`: integer arithmetic wraps, shifts
    // mask their count to the width, division/remainder/compare/shift-right
    // choose signed or unsigned by `ty`. nullptr when `op` is not one of them.
    Value* typed_binop(const std::string& op, const std::string& ty, Value* L, Value* R);
    // cast(x, to): int -> int wraps/extends by the SOURCE signedness; int -> float
    // rounds; float -> int truncates toward zero and saturates (NaN -> 0), via
    // LLVM's saturating conversion intrinsics; float -> float rounds.
    Value* convert_numeric(Value* v, const std::string& from_name, const std::string& to_name);
    // A value about to be shown: widened to the 64-bit forms the runtime prints.
    Value* widen_for_show(Value* v, const std::string& ty, bool& is_unsigned);
    Value* to_slot(Value* v);
    // Inverse of to_slot: reinterpret a loaded i64 slot as the field's
    // declared source type.
    Value* from_slot(Value* slot, const std::string& src_type);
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
    bool is_composite_src(const std::string& t);
    FunctionCallee fn_malloc();
    // True when a value of source type `t` contains a container handle
    // anywhere inside it (itself, a forge field, or an enum payload
    // field) — the cases where a shallow word copy would alias mutable
    // state the C++ backends copy. By-value type cycles cannot occur
    // (field_words_of rejects them), and the visiting set keeps this
    // predicate total even on a program that is rejected elsewhere.
    bool type_needs_deep_clone(const std::string& t);
    bool type_needs_deep_clone_rec(const std::string& bt,
                                   std::unordered_set<std::string>& visiting);
    // Emit `for (i64 i = 0; i < len; i++) body(i)` at the current
    // insert point, leaving the insert point in the loop-exit block.
    // The body may itself emit blocks (nested loops/switches from a
    // recursive deep clone); the increment is emitted wherever the
    // body left the insert point, which is the correct continuation.
    void emit_index_loop(Value* len, const std::function<void(Value*)>& body);
    // Key-layout descriptor for a composite value's flattened box
    // (xprt grammar: F<..> inline fields, E<..> tag+inline payload,
    // s str by content, B<inner> boxed nested composite word).
    // Nested forges/enums/tuples are flattened inline in this
    // backend, so their descriptors inline too. Recursive types
    // cannot be keys (sema XP2074 rejects containers/closures/
    // floats inside keys; a by-value cycle has no finite layout),
    // the visiting set only keeps this total.
    std::string key_descriptor(const std::string& src);
    std::string key_descriptor_rec(const std::string& src,
                                   std::unordered_set<std::string>& visiting);
    // Descriptor for one container SLOT word of type src: composites
    // sit in slots as box pointers, everything else as itself.
    std::string word_descriptor_rec(const std::string& src,
                                    std::unordered_set<std::string>& visiting);
    // Ordering comparison (< <= > >=) on composite/container
    // values, matching the C++ backends' lexicographic operators.
    Value* cmp_value(Value* a, Value* b, const std::string& src);
    // A fresh Set handle with the storage mode Set<elem_src> requires
    // (blob mode for composite elements, content mode for str, plain
    // slot mode otherwise) — shared by SpawnExpr and deep_clone_value.
    Value* spawn_map_handle(const std::pair<std::string, std::string>& kv);
    // A default (null) container handle — a forge field the spawn
    // omitted — materialises on first mutating use and is stored
    // back into its place, matching the C++ backends where the
    // field is a real empty container. (Before this, Vec.push on
    // a default field segfaulted and Map.set silently dropped
    // the entry.) Read-only uses keep the null-as-empty runtime
    // behaviour.
    Value* materialize_container(const ASTNode& recv,
                                 const std::string& rsrc, Value* handle);
    Value* spawn_set_handle(const std::string& elem_src);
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
    Value* store_element_raw(Value* v, const std::string& src);
    Value* load_element_raw(Value* slot, const std::string& src);
    // Value -> the slot a container stores for it: an independent
    // copy (deep_clone_value) in stored form, so the container never
    // aliases the caller's value. See the section comment above.
    // `v` is the value as gen_expr produced it; composite values are
    // NORMALISED through coerce_value before boxing, so a
    // construction expression (which gen_expr yields as a pointer to
    // a fresh alloca) and a bound variable take the identical path
    // and the pointer itself is never stored — the pointer-identity
    // hole this closes by construction.
    Value* store_element(Value* v, const std::string& src, bool fresh = false);
    // Inverse of store_element: the slot a container holds -> the
    // element value, as an independent copy (deep_clone_value), so
    // mutating the result cannot reach the stored element — the C++
    // backends' by-value get.
    Value* load_element(Value* slot, const std::string& src);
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
    Value* deep_clone_value(Value* v, const std::string& src);
    Value* deep_clone_value_inner(Value* v, const std::string& src);
    // The clone function for a container/composite source type,
    // emitted on first use. The declaration is registered BEFORE the
    // body is generated, so a recursive type's body can call the
    // function it is part of. Builder position is saved/restored:
    // this runs in the middle of generating some other function.
    Function* clone_fn_for(const std::string& src);
    // The body of a clone function: produce the independent copy of
    // the argument value. Recursive clones go through
    // deep_clone_value (a call), so this expansion is always finite.
    Value* emit_clone_body(Value* v, const std::string& src);
    // ── Deterministic destruction (Stage 5) ───────────────────
    // Mirror of deep_clone_value: destroy_value releases exactly
    // what a deep clone retained/allocated. Per-type functions for
    // the same recursion reason as clone functions (Json).
    bool type_needs_destroy(const std::string& t);
    void destroy_value(Value* v, const std::string& src);
    // Destroy a container element in stored-slot form, freeing its
    // heap box when composite. Only for slots the container being
    // mutated/destroyed uniquely owns (never clone-body shallow
    // slots, which still alias the source container's boxes).
    void destroy_element_slot(Value* slot, const std::string& src);
    // Find the stored slot in a keys/elements snapshot equal to a
    // lookup slot. Map/Set remove must destroy the STORED key/
    // element (uniquely owned by the container), which the
    // runtime remove API does not hand back; the snapshot borrows
    // the slots, so recording the matching slot word and
    // destroying it after the remove is the ownership transfer.
    // Returns {found, slot}.
    std::pair<Value*, Value*> find_stored_slot(Value* snap, Value* lookup_slot,
                                               const std::string& src);
    // Destroy a recorded stored slot if it was found.
    void destroy_found_slot(std::pair<Value*, Value*> found,
                            const std::string& src);
    Function* destroy_fn_for(const std::string& src);
    void emit_destroy_body(Value* v, const std::string& src);
    // ── Structural equality (== / !=) ─────────────────────────
    // The C++ backends compare forge/enum/Vec/Map/Set values by
    // content; this backend used to throw on any struct operand
    // (enum/forge == crashed or errored) and silently compared
    // container HANDLES by address. Per-type eq functions, like
    // clone/destroy, so recursive types (Json) terminate codegen.
    // Borrowed element loads only: eq never clones or destroys.
    Value* eq_value(Value* a, Value* b, const std::string& src);
    Function* eq_fn_for(const std::string& src);
    Value* emit_eq_body(Value* a, Value* b, const std::string& src);
    // Register a slot as owned by the current frame (idempotent by
    // slot pointer). A newly registered slot is null-initialised so
    // release-old / function-exit destroy is safe on paths where
    // the declaration never executed.
    bool ensure_owned(Value* slot, Type* ty, const std::string& src);
    bool is_owned_slot(Value* slot);
    // Destroy the value currently in an owned slot and null it.
    void release_owned_slot(Value* slot);
    // Destroy every owned slot (reverse declaration order), before
    // a return. Slots stay registered; a later path in the same
    // frame would see nulls, which destroy safely.
    void emit_owned_releases();
    // Declared source type of fn's parameter `idx` ("" if unknown).
    std::string param_src_of(Function* fn, size_t idx);
    // True when an `own` argument is a place rooted at a slot this
    // frame owns (a local/parameter binding, or a field chain rooted
    // at one): sema's move tracking guarantees the place is not read
    // again before reinitialisation, so the value can truly move —
    // the callee destroys it and transfer_own_arg nulls the place.
    bool own_arg_is_frame_move(const ASTNode* arg_node);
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
    Value* maybe_clone_own_arg(const ASTNode* arg_node,
                               const std::string& param_src, Value* v);
    // An `own` argument transfers ownership to the callee: null the
    // caller's slot after the call so this frame does not also
    // destroy the value the callee now owns.
    void transfer_own_arg(const ASTNode* arg_node, const std::string& param_src);
    void transfer_own_args(Function* fn,
                           const std::vector<const ASTNode*>& arg_nodes,
                           size_t param_offset = 0);
    // True when an initializer expression already yields a fresh /
    // uniquely-owned value (call result clone, spawn, lambda,
    // literal), so binding it needs no extra deep clone retain.
    bool is_fresh_value_expr(const ASTNode& e);
    // A runtime snapshot Vec (Map.keys/values, Set.to_vec) holds
    // BORROWED element slots owned by the source container. Clone
    // it so the result is a uniquely-owned Vec whose elements are
    // retained/boxed copies, then free the snapshot handle.
    Value* owned_snapshot(Value* snap, const std::string& elem_src);
    // Type name with ownership qualifiers removed ("mut_ref IoError" ->
    // "IoError"): qualifiers change passing, not layout.
    static std::string base_type_name(const std::string& t);
    // Width, in 8-byte words, that a value of source type `t` occupies when
    // stored INLINE in an enum payload. Scalars, pointers (str, Vec) and
    // widened bool/double are one word. A nested enum takes its full struct
    // (tag word + payload words). A forge takes the sum of its fields'
    // widths — it is flattened into the payload the same way, so a
    // Result<str, IoError> is a plain value with no hidden allocation,
    // exactly like the C++ backends' by-value variant payload. A forge
    // that contains itself by value has no finite width and is rejected
    // loudly (forge_sizing is the cycle guard), never mis-sized.
    unsigned field_words_of(const std::string& t);
    // Store `val` (as produced by gen_expr) into payload word offset `off`
    // of the payload array `payload`, of source type `src`.
    void store_field(Value* payload, Type* arr_ty, unsigned off,
                     const std::string& src, Value* val);
    // Inverse: read the field of source type `src` at payload word `off`.
    // A nested enum is rebuilt into a fresh alloca and returned as the
    // struct VALUE (so callers can store it like any other struct).
    Value* load_field(Value* payload, Type* arr_ty, unsigned off, const std::string& src);
    const EnumVariantInfo* find_variant(const EnumInfo& e, const std::string& vname);
    // Build `Enum.Variant(args...)` (or the bare `Enum.Variant`) in a fresh
    // alloca and return a POINTER to it — the same convention SpawnExpr
    // uses, so ReturnStmt / AtomDecl / call-argument paths that already
    // "load through a pointer when a struct is expected" work unchanged.
    // Returns nullptr when `enum_name` is not a registered enum, so the
    // caller can fall through to ordinary call/member handling.
    Value* gen_enum_construct(const std::string& enum_name_in, const std::string& vname,
                              const std::vector<ASTNodePtr>& args);
    // `a && b` / `a || b` with real short-circuit evaluation: the right
    // operand is lowered into its OWN block that only runs when the left one
    // does not already decide the result. Previously both operands were
    // evaluated up front and then and/or-ed, so `flag && risky()` ran
    // risky() (and its side effects, or a `?` early return) even when flag
    // was false.
    Value* gen_short_circuit(const ASTNode& n, bool is_and);
    // ── `?` (error propagation) ───────────────────────────────
    // Shape of an enum for `?`: 1 = Result-like (Ok(T) + Err(E)),
    // 2 = Option-like (Some(T) + fieldless None), 0 = neither. Decided by
    // variant shape, not the enum's name — the same rule the analyzer and
    // the C++ backend use, so all three agree on what `?` accepts.
    int try_kind(const EnumInfo& e);
    // "enum.Result__int__str" (an LLVM struct type) -> "Result__int__str"; "" if not an enum.
    std::string enum_name_of_type(Type* t);
    // Source type string of what `expr?` evaluates to (the Ok/Some payload
    // type), or "" when it cannot be determined statically. Needed so
    // `atom x = f()?` gets a slot of the right type BEFORE the initializer
    // is lowered: an unannotated atom otherwise defaults to i64, which
    // would silently reinterpret a str pointer or an enum as an integer.
    std::string propagate_ok_type(const ASTNode& prop);
    // `expr?`: evaluate expr (a Result-like or Option-like enum); if it is
    // the failure variant, RETURN the failure from the enclosing pulse right
    // away (rebuilt in that pulse's own return type, error payload carried
    // through unchanged); otherwise the value is the success payload.
    // Previously this fell through to gen_expr's default and yielded a
    // constant 0: `?` compiled, linked, ran, never propagated anything, and
    // handed back garbage for every success too.
    Value* gen_propagate(const ASTNode& n);
    // Make a C-string pointer for a literal
    Value* make_cstr(const std::string& s);
    // ── Statement codegen ─────────────────────────────────────
    void gen_stmt(const ASTNode& n, Function* fn);
    void gen_stmt_inner(const ASTNode& n, Function* fn);
    // ── Block codegen ─────────────────────────────────────────
    void gen_block(const ASTNode& blk, Function* fn);
    // ── if / elif / else ─────────────────────────────────────
    void gen_if(const ASTNode& n, Function* fn);
    // ── while ────────────────────────────────────────────────
    void gen_while(const ASTNode& n, Function* fn);
    // ── for i in start..end ──────────────────────────────────
    void gen_for(const ASTNode& n, Function* fn);
    // ── probe / diverge ──────────────────────────────────────
    void gen_probe(const ASTNode& n, Function* fn);
    // ── Enum type declaration ─────────────────────────────────
    void gen_enum(const ASTNode& n);
    // ── Forge type declaration ────────────────────────────────
    void gen_forge(const ASTNode& n);
    // ── extern "ABI" pulse name(params) -> ret  → FFI declaration ──
    // Declares an external symbol for the linker to resolve — no
    // body is emitted. This is how XPhage calls into a C library,
    // a Rust `cdylib`/`staticlib` (functions exported as
    // `#[no_mangle] extern "C" fn ...`), or any other ABI-compatible
    // object. The actual `.a`/`.so`/`.lib` must be supplied to the
    // linker separately (via xphage.pkg native-deps or a manual
    // -l flag) — this only creates the LLVM-side declaration.
    // ── Struct-by-value FFI classification ─────────────────────
    // Sema (XP2077) guarantees a forge crossing an extern boundary
    // has only C-representable fields. Passing the LLVM struct
    // type directly does NOT implement the C ABI (LLVM leaves
    // aggregate argument/return lowering to the frontend), so
    // extern declarations use coerced types per target:
    //   x86_64 SysV: eightbytes in INTEGER (i64) / SSE (double)
    //     registers; >16 bytes MEMORY (byval param, sret return).
    //   AArch64 AAPCS64: HFA in SIMD registers ([N x float] /
    //     [N x double]); <=16 bytes in x registers (i64 /
    //     [2 x i64]); >16 bytes by pointer (byval / sret).
    //   Windows x64: 1/2/4/8-byte structs in an integer register;
    //     any other size by pointer (byval / sret).
    // Other targets hard-error by name for struct FFI.
    struct FfiFieldInfo { int off; int size; bool is_float; bool f32; };
    struct FfiInfo {
        bool ok = false;
        int size = 0;
        std::vector<FfiFieldInfo> fields;
    };
    bool ffi_layout_rec(const std::string& t_in, int base, FfiInfo& out,
                        int depth);
    FfiInfo ffi_layout_of(const std::string& t);
    bool is_forge_src(const std::string& t);
    std::string target_triple_str();
    // Coerced LLVM types for one struct param/return. Sets
    // by_pointer when the ABI passes a pointer to a copy
    // (byval param / sret return).
    std::vector<Type*> ffi_coerced(const FfiInfo& L, bool& by_pointer,
                                   const std::string& fname);
    // extern function -> (which parameters are `str`, is the return `str`)
    struct ExternShape {
        std::vector<bool> str_param;
        std::vector<bool> closure_param;
        bool str_ret = false;
        // Struct-by-value FFI (see ffi_coerced): source types and
        // the coerced LLVM types each forge param/return expands to.
        bool struct_ffi = false;
        std::vector<std::string> param_src;
        std::string ret_src;
        std::vector<std::vector<Type*>> param_coerced;
        std::vector<bool> param_by_pointer;
        std::vector<Type*> ret_coerced;
        bool ret_by_pointer = false;
    };
    std::unordered_map<std::string, ExternShape> extern_shapes;
    Function* gen_extern(const ASTNode& n);
    // Call an extern pulse with forge param/return through the
    // coerced ABI types recorded in its ExternShape.
    Value* gen_extern_struct_call(Function* fn, const ExternShape& sh,
                                  const ASTNode& n);
    // ── Pulse (function) codegen ──────────────────────────────
    Function* gen_pulse(const ASTNode& n, const std::string& receiver = "");
    static std::string sanitize_id(const std::string& s);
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
    static void flatten_realms(const Program& in, Program& out,
                                const std::string& prefix = "");
    // ── Top-level module codegen ──────────────────────────────
    void gen_module(const Program& prog_in);
};
#endif // ENABLE_LLVM
