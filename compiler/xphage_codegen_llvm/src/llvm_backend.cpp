// ============================================================
// xphage_codegen_llvm — LLVM AST Visitor Backend
// Phase 1-3: complete codegen. No C++ intermediate.
// LLVM 16-21 compatible via version-gated macros.
// AeonCoreX Lab
// ============================================================
#include "../include/codegen_llvm.hpp"
#include "xphage/ast.hpp"
#include "xphage/fn_type.hpp"
#include "../../xphage_lexer/include/lexer.hpp"
#include "../../xphage_parse/include/parser.hpp"

// ── non-LLVM stub (always compiled, safe fallback) ───────────
#ifndef ENABLE_LLVM

namespace xphage::codegen_llvm {
bool        is_available()     { return false; }
std::string llvm_version_str() { return "disabled"; }

LLVMResult compile_ast(const Program&, const std::string& o, const LLVMConfig&) {
    LLVMResult r; r.error = "LLVM backend not compiled in (rebuild with -DENABLE_LLVM=ON)"; return r;
}
LLVMResult compile_ir(const xphage::ir::IRModule&, const std::string& o, const LLVMConfig&) {
    LLVMResult r; r.error = "LLVM backend not compiled in"; return r;
}
bool link_binary(const std::vector<std::string>&, const std::string&,
                 const std::string&, bool,
                 const std::vector<std::string>&,
                 const std::string&) { return false; }
} // namespace

void XPhageLLVMCompiler::compile_tokens(const std::vector<Token>&, std::string) {
    fprintf(stderr, "[LLVM] disabled — rebuild with -DENABLE_LLVM=ON\n");
}

#else  // ENABLE_LLVM ─────────────────────────────────────────

// ── Version-gated LLVM includes ──────────────────────────────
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
    void mark_temp_transferred(Value* v) {
        if (!v) return;
        for (auto& scope : temp_scopes_)
            for (auto& t : scope)
                if (t.v == v) t.transferred = true;
    }
    void mark_temp_transferred_node(const ASTNode* node) {
        if (!node) return;
        for (auto& scope : temp_scopes_)
            for (auto& t : scope)
                if (t.node == node) t.transferred = true;
    }
    void push_temp_scope() { temp_scopes_.emplace_back(); }
    void pop_temp_scope() {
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
    void emit_capsule_exit_one(bool pop_state = true, int level = -1) {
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
    void emit_capsule_exits(int to_depth) {
        for (int d = capsule_depth_; d > to_depth; d--)
            emit_capsule_exit_one(false, d - 1);
    }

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
    Type* byref_forge_struct(const std::string& t, bool* is_mut = nullptr) {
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
    Type* param_llvm_type(const std::string& t) {
        if (byref_forge_struct(t)) return opaque_ptr();
        return xp_type(t);
    }
    // Record a function's by-reference parameter layout (aligned with
    // its LLVM parameter list) for call sites to consult.
    void record_byref(const std::string& fname,
                      const std::vector<std::string>& ptypes,
                      bool self_first = false) {
        std::vector<Type*> v;
        std::vector<std::string> srcs;
        if (self_first) { v.push_back(nullptr); srcs.push_back(""); }
        for (auto& t : ptypes) { v.push_back(byref_forge_struct(t)); srcs.push_back(t); }
        fn_byref_params_[fname] = std::move(v);
        fn_param_src_[fname] = std::move(srcs);
    }
    Type* byref_struct_at(Function* fn, size_t idx) {
        if (!fn) return nullptr;
        auto it = fn_byref_params_.find(fn->getName().str());
        if (it == fn_byref_params_.end() || idx >= it->second.size()) return nullptr;
        return it->second[idx];
    }
    // Copy every live `mut_ref` forge parameter back to its caller
    // before a return. Must be emitted at the builder's current
    // insertion point, in the current function.
    void emit_copy_outs() {
        for (auto& co : cur_copyouts_)
            B.CreateStore(B.CreateLoad(co.ty, co.local, "byref.out"), co.incoming);
    }
    // The address to pass for a by-reference forge argument: the
    // argument place's own storage when it is addressable, a fresh
    // temporary holding the value otherwise (spawn already yields the
    // address of its fresh alloca, which is used directly).
    Value* gen_byref_arg(const ASTNode& e, Type* sty) {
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

    // An addressable place: where a value lives, its LLVM type, and — when
    // that value is itself a forge — the forge's name.
    struct Place { Value* addr = nullptr; Type* ty = nullptr; std::string forge; };

    static std::string forge_name_of(Type* t) {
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
    Place gen_place(const ASTNode& n) {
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
    static bool is_fn_src(const std::string& t) {
        return xphage::fntype::is_fn_type(t);
    }
    static bool is_tuple_src(const std::string& t) {
        std::string b = xphage::fntype::strip_qualifiers(t);
        return b.size() >= 2 && b.front() == '(' && b.back() == ')' &&
               !xphage::fntype::split_top_level(b.substr(1, b.size() - 2)).empty();
    }
    static std::vector<std::string> tuple_elem_types(const std::string& t) {
        std::string b = xphage::fntype::strip_qualifiers(t);
        if (b.size() < 2 || b.front() != '(' || b.back() != ')') return {};
        return xphage::fntype::split_top_level(b.substr(1, b.size() - 2));
    }
    // Source types worth remembering in var_src: anything whose LLVM
    // type erases information a later use needs.
    bool needs_src(const std::string& t) {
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
    Type* closure_ty() {
        return StructType::get(ctx, {opaque_ptr(), opaque_ptr()});
    }
    bool is_closure_ty(Type* t) { return t == closure_ty(); }

    std::string static_forge_of(const ASTNode& e) {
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
    std::string static_src_of(const ASTNode& e) {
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
    Type* static_type_of(const ASTNode& e) {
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
    Function* method_callee_of(const ASTNode& call) {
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
    Value* coerce_value(Value* v, Type* want) {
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

    explicit ASTCodegen(LLVMContext& c, Module& m)
        : ctx(c), B(c), M(m) {
        scopes.push_back({});
    }

    // ── Type helpers ──────────────────────────────────────────
    // Resolve a bare type name written inside a realm to the
    // realm-qualified declaration (`Shape` inside
    // `Geometry::area` -> `Geometry::Shape`); two realms may
    // declare same-named types, so the enclosing pulse's realm
    // wins, then a unique suffix match.
    std::string resolve_type_name(const std::string& t) {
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
    std::string qualify_src(const std::string& t,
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
    std::string qualify_src_here(const std::string& t) {
        std::string cur = cur_fn_name_;
        for (size_t cc = cur.rfind("::"); cc != std::string::npos;
             cc = cur.rfind("::", cc - 1)) {
            std::string q = qualify_src(t, cur.substr(0, cc));
            if (q != t) return q;
            if (cc == 0) break;
        }
        return t;
    }
    static std::string realm_prefix_of(const std::string& qualified) {
        size_t cc = qualified.rfind("::");
        return cc == std::string::npos ? std::string()
                                       : qualified.substr(0, cc);
    }

    Type* xp_type(const std::string& t_in) {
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
    Type* xpstr_ptr_ty() {
#if LLVM_VERSION_MAJOR >= 17
        return PointerType::getUnqual(ctx);
#else
        return PointerType::getUnqual(Type::getInt8Ty(ctx));
#endif
    }

    Type* opaque_ptr() {
#if LLVM_VERSION_MAJOR >= 17
        return PointerType::getUnqual(ctx);
#else
        return PointerType::getUnqual(Type::getInt8Ty(ctx));
#endif
    }

    // ── Scope helpers ─────────────────────────────────────────
    void push_scope() { scopes.push_back({}); }
    void pop_scope()  { scopes.pop_back(); }

    // Bare global reference inside a realm pulse/method resolves
    // to that realm's own const/flux/atom (Geo::LIMIT), not the
    // first same-named global in another realm. An inner-scope
    // local/parameter of the same name shadows it.
    std::string resolve_var_name(const std::string& name) {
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
    Value* lookup(const std::string& name_in) {
        std::string name = resolve_var_name(name_in);
        for (int i = (int)scopes.size()-1; i >= 0; i--) {
            auto it = scopes[i].vars.find(name);
            if (it != scopes[i].vars.end()) return it->second;
        }
        return nullptr;
    }

    Type* lookup_type(const std::string& name_in) {
        std::string name = resolve_var_name(name_in);
        for (int i = (int)scopes.size()-1; i >= 0; i--) {
            auto it = scopes[i].var_types.find(name);
            if (it != scopes[i].var_types.end()) return it->second;
        }
        return B.getInt64Ty();
    }

    Function* lookup_fn(const std::string& name) {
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

    void def_var(const std::string& n, Value* v, Type* t) {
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
    Value* entry_alloca(Type* ty, const std::string& name) {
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
    void def_var_src(const std::string& n, const std::string& src) {
        scopes.back().var_src[n] = qualify_src_here(src);
    }
    std::string lookup_src(const std::string& n_in) {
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
    static std::string vec_elem_type(std::string t) {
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

    static std::string strip_qualifiers(std::string t) {
        for (;;) {
            if (t.compare(0, 4, "own ") == 0)          t = t.substr(4);
            else if (t.compare(0, 4, "ref ") == 0)     t = t.substr(4);
            else if (t.compare(0, 8, "mut_ref ") == 0) t = t.substr(8);
            else break;
        }
        return t;
    }
    static std::string trim_ws(const std::string& s) {
        size_t a = s.find_first_not_of(" \t");
        if (a == std::string::npos) return std::string();
        size_t b = s.find_last_not_of(" \t");
        return s.substr(a, b - a + 1);
    }
    // Top-level comma split of a container type string's angle-bracket
    // arguments: "Map<str, Vec<int>>" with kw "Map" -> {"str", "Vec<int>"}.
    // Empty when `t` is not a `kw<...>` type string.
    static std::vector<std::string> container_args(std::string t, const char* kw) {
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
    static std::pair<std::string, std::string> map_kv_type(const std::string& t) {
        auto a = container_args(t, "Map");
        if (a.size() == 2) return {a[0], a[1]};
        return {"", ""};
    }
    // "Set<int>" -> "int"; empty when not a Set type.
    static std::string set_elem_type(const std::string& t) {
        auto a = container_args(t, "Set");
        if (a.size() == 1) return a[0];
        return std::string();
    }
    // True for Vec<...>/Map<...>/Set<...> source type strings — the
    // container kinds whose element/key/value types the LLVM type
    // erases, so a variable's source type must be remembered.
    static bool is_container_src(const std::string& t) {
        return !vec_elem_type(t).empty() || !map_kv_type(t).first.empty() ||
               !set_elem_type(t).empty();
    }
    static bool is_float_key(const std::string& t) {
        return t == "float" || t == "double" || t == "f32" || t == "f64";
    }
    // The source type a collection method call evaluates to, when it is
    // itself a container (the only case a binding needs to remember):
    // Map.keys/values and Set.to_vec produce Vec<...> snapshots.
    static std::string coll_method_result_src(const std::string& recv_src,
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

    void def_fn(const std::string& n, Function* f) {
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
    std::string pulse_symbol_name(const std::string& name) {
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
    FunctionCallee xprt(const std::string& name,
                        Type* ret,
                        std::vector<Type*> params,
                        bool variadic = false) {
        auto it = xprt_cache.find(name);
        if (it != xprt_cache.end()) return it->second;
        auto ft = FunctionType::get(ret, params, variadic);
        auto fc = M.getOrInsertFunction(name, ft);
        xprt_cache[name] = fc;
        return fc;
    }

    // Common xprt shorthands
    FunctionCallee xprt_str_new() {
        return xprt("xprt_str_new", xpstr_ptr_ty(), {opaque_ptr()});
    }
    FunctionCallee xprt_beam_str() {
        return xprt("xprt_beam_str", B.getVoidTy(), {xpstr_ptr_ty()});
    }
    FunctionCallee xprt_beam_int() {
        return xprt("xprt_beam_int", B.getVoidTy(), {B.getInt64Ty()});
    }
    FunctionCallee xprt_beam_float() {
        return xprt("xprt_beam_float", B.getVoidTy(), {B.getDoubleTy()});
    }
    FunctionCallee xprt_beam_bool() {
        // Runtime ABI is `void xprt_beam_bool(int v)`: a 32-bit int (declared
        // as i1 and called with an i64 — the verifier rejected every
        // `beam <bool expression>`; same fix as xprt_str_from_bool).
        return xprt("xprt_beam_bool", B.getVoidTy(), {B.getInt32Ty()});
    }
    FunctionCallee xprt_str_concat() {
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
    Value* vec_field(Value* vptr, int64_t off) {
        return B.CreateInBoundsGEP(B.getInt8Ty(), vptr, B.getInt64(off));
    }
    void vec_push_inline(Value* vptr, Value* slot_word) {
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
    Value* vec_get_inline(Value* vptr, Value* idx,
                          const char* oob_msg = "Vec.get: index out of range") {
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
    Value* vec_len_inline(Value* vptr) {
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
    FunctionCallee xprt_str_from_int() {
        return xprt("xprt_str_from_int", xpstr_ptr_ty(), {B.getInt64Ty()});
    }
    FunctionCallee xprt_str_from_float() {
        return xprt("xprt_str_from_float", xpstr_ptr_ty(), {B.getDoubleTy()});
    }
    FunctionCallee xprt_str_from_bool() {
        // The C runtime signature is `XpStr* xprt_str_from_bool(int v)`, a
        // 32-bit int. This was declared as i1 and then called with an i64
        // (three different widths for one argument), which the LLVM
        // verifier rejects on every bool interpolation. It only produced
        // correct output by accident of x86-64 register passing. Declare
        // and call it with the runtime's actual ABI: i32.
        return xprt("xprt_str_from_bool", xpstr_ptr_ty(), {B.getInt32Ty()});
    }
    FunctionCallee xprt_str_eq_cstr() {
        return xprt("xprt_str_eq_cstr", B.getInt1Ty(),
                    {xpstr_ptr_ty(), opaque_ptr()});
    }

    // Global constant char* for a literal (no XpStr allocation):
    // the append fast path appends straight from rodata.
    Value* make_cstr_literal(const std::string& s) {
        Constant* cstr = ConstantDataArray::getString(ctx, s, true);
        auto* gv = new GlobalVariable(M, cstr->getType(), true,
                    GlobalValue::PrivateLinkage, cstr, ".xpcstr");
        gv->setUnnamedAddr(GlobalValue::UnnamedAddr::Global);
        return B.CreateConstGEP2_32(cstr->getType(), gv, 0, 0);
    }
    // Append rhs (an AST node) onto cur in place; a string
    // literal rhs appends from rodata with no temporary XpStr.
    Value* append_value(Value* cur, const ASTNode& rhs_node) {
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
    Value* make_str_literal(const std::string& s) {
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
    Value* build_fstring(const std::string& raw, Function* fn,
                         const std::vector<ASTNodePtr>* parts = nullptr) {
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
    Value* load_var(const std::string& name) {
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
    Value* make_closure_value(Function* fn, Value* env) {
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
    Value* live_global_slot(const std::string& name,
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
    Value* gen_capture_value(const std::string& name, const std::string& ty) {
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
    void define_param(const std::string& name, const std::string& ty, Value* arg) {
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
    Value* gen_lambda(const ASTNode& n) {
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
        capsule_depth_ = 0;
        capsule_owned_.clear();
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
        cur_owned_ = saved_owned;
        owned_active_ = saved_owned_active;
        temp_scopes_ = saved_temps;
        B.restoreIP(saved_ip);
        return make_closure_value(fn, env);
    }
    // A named pulse used as a value: cached env-ignoring wrapper.
    Value* gen_pulse_value(const ASTNode& n) {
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
    Value* gen_closure_call(const ASTNode& callee_node,
                            const std::vector<const ASTNode*>& arg_nodes,
                            const std::string& fn_type,
                            Value* first_arg = nullptr,
                            const ASTNode* first_arg_node = nullptr) {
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
    Value* gen_expr(const ASTNode& n) {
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
    Value* gen_expr_inner(const ASTNode& n) {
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
    static bool xs_uint(const std::string& t) {
        return t == "u8" || t == "u16" || t == "u32" || t == "u64" || t == "usize" || t == "char";
    }
    static std::string attr_ty(const ASTNode& n) {
        auto it = n.attrs.find("ty");
        return it == n.attrs.end() ? std::string() : it->second;
    }
    static std::string name_of_llvm(Type* t) {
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
    Value* fit_numeric(Value* v, Type* want, bool sgn) {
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
    Value* checked_idiv(Value* L, Value* R, bool uns, bool rem) {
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
    Value* typed_binop(const std::string& op, const std::string& ty, Value* L, Value* R) {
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
    Value* convert_numeric(Value* v, const std::string& from_name, const std::string& to_name) {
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
    Value* widen_for_show(Value* v, const std::string& ty, bool& is_unsigned) {
        is_unsigned = xs_uint(ty);
        Type* t = v->getType();
        if (t->isFloatTy()) return B.CreateFPExt(v, B.getDoubleTy());
        if (t->isIntegerTy() && !t->isIntegerTy(1) && !t->isIntegerTy(64))
            return is_unsigned ? B.CreateZExt(v, B.getInt64Ty()) : B.CreateSExt(v, B.getInt64Ty());
        return v;
    }

    Value* to_slot(Value* v) {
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
    Value* from_slot(Value* slot, const std::string& src_type) {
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
    bool is_composite_src(const std::string& t) {
        std::string bt = base_type_name(t);
        // A closure is two words {fn, env}; a tuple is its elements
        // flattened. Both box/flatten exactly like a forge/enum.
        if (is_fn_src(bt) || is_tuple_src(bt)) return true;
        return enum_types.count(bt) || enum_decls.count(bt) ||
               forge_types.count(bt) || forge_field_types.count(bt);
    }
    FunctionCallee fn_malloc() {
        return xprt("malloc", opaque_ptr(), {B.getInt64Ty()});
    }
    // True when a value of source type `t` contains a container handle
    // anywhere inside it (itself, a forge field, or an enum payload
    // field) — the cases where a shallow word copy would alias mutable
    // state the C++ backends copy. By-value type cycles cannot occur
    // (field_words_of rejects them), and the visiting set keeps this
    // predicate total even on a program that is rejected elsewhere.
    bool type_needs_deep_clone(const std::string& t) {
        std::unordered_set<std::string> visiting;
        return type_needs_deep_clone_rec(base_type_name(t), visiting);
    }
    bool type_needs_deep_clone_rec(const std::string& bt,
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
    void emit_index_loop(Value* len, const std::function<void(Value*)>& body) {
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
    std::string key_descriptor(const std::string& src) {
        std::unordered_set<std::string> visiting;
        return key_descriptor_rec(src, visiting);
    }
    std::string key_descriptor_rec(const std::string& src,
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
    std::string word_descriptor_rec(const std::string& src,
                                    std::unordered_set<std::string>& visiting) {
        std::string bt = base_type_name(trim_ws(src));
        if (is_composite_src(bt))
            return "B<" + key_descriptor_rec(bt, visiting) + ">";
        return key_descriptor_rec(bt, visiting);
    }
    // Ordering comparison (< <= > >=) on composite/container
    // values, matching the C++ backends' lexicographic operators.
    Value* cmp_value(Value* a, Value* b, const std::string& src) {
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
    Value* spawn_map_handle(const std::pair<std::string, std::string>& kv) {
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
    Value* materialize_container(const ASTNode& recv,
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
    Value* spawn_set_handle(const std::string& elem_src) {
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
    Value* store_element_raw(Value* v, const std::string& src) {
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
    Value* load_element_raw(Value* slot, const std::string& src) {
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
    Value* store_element(Value* v, const std::string& src, bool fresh = false) {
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
    Value* load_element(Value* slot, const std::string& src) {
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
    Value* deep_clone_value(Value* v, const std::string& src) {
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
    Value* deep_clone_value_inner(Value* v, const std::string& src) {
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
    Function* clone_fn_for(const std::string& src) {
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
    // The body of a clone function: produce the independent copy of
    // the argument value. Recursive clones go through
    // deep_clone_value (a call), so this expansion is always finite.
    Value* emit_clone_body(Value* v, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt) || bt == "str" || bt == "string")
            return deep_clone_value(v, bt);
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            bool any = false;
            for (auto& et : elems) if (type_needs_deep_clone(et)) { any = true; break; }
            if (!any) return v;
            Type* sty = xp_type(bt);
            Value* tmp = entry_alloca(sty, "tuple_dclone");
            B.CreateStore(coerce_value(v, sty), tmp);
            for (size_t i = 0; i < elems.size(); i++) {
                if (!type_needs_deep_clone(elems[i])) continue;
                Value* gep = B.CreateStructGEP(sty, tmp, (unsigned)i);
                Value* fv = B.CreateLoad(sty->getStructElementType((unsigned)i), gep);
                B.CreateStore(coerce_value(deep_clone_value(fv, elems[i]),
                                           sty->getStructElementType((unsigned)i)), gep);
            }
            return B.CreateLoad(sty, tmp);
        }
        if (std::string e = vec_elem_type(bt); !e.empty()) {
            Value* c = B.CreateCall(xprt("xprt_vec_clone", opaque_ptr(), {opaque_ptr()}),
                                    {v}, "vec_dclone");
            if (type_needs_deep_clone(e)) {
                Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {c});
                emit_index_loop(len, [&](Value* i) {
                    Value* raw = B.CreateCall(
                        xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {c, i});
                    Value* ev = deep_clone_value(load_element_raw(raw, e), e);
                    B.CreateCall(xprt("xprt_vec_set_word", B.getVoidTy(), {opaque_ptr(), B.getInt64Ty(), B.getInt64Ty()}),
                                 {c, i, store_element_raw(ev, e)});
                });
            }
            return c;
        }
        if (auto kv = map_kv_type(bt); !kv.first.empty()) {
            if (!type_needs_deep_clone(kv.first) &&
                !type_needs_deep_clone(kv.second))
                return B.CreateCall(xprt("xprt_hmap_clone", opaque_ptr(), {opaque_ptr()}),
                                    {v}, "map_dclone");
            // Rebuild into a fresh map with deep-cloned keys AND
            // values. xprt_hmap_clone shallow-copies key slots, so
            // a cloned map shared its keys with the source: neither
            // could destroy them (the Map key leak), and destroying
            // both would double-free. A rebuilt map uniquely owns
            // every key and value, exactly like the Set rebuild.
            Value* nm = spawn_map_handle(kv);
            Value* keys = B.CreateCall(xprt("xprt_hmap_keys", opaque_ptr(), {opaque_ptr()}), {v});
            Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {keys});
            const std::string kt = kv.first;
            const std::string vt = kv.second;
            emit_index_loop(len, [&](Value* i) {
                Value* kraw = B.CreateCall(
                    xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {keys, i});
                Value* ks = kraw;
                Value* vs = B.CreateCall(
                    xprt("xprt_hmap_get", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {v, ks});
                Value* dk = deep_clone_value(load_element_raw(ks, kt), kt);
                Value* dv = deep_clone_value(load_element_raw(vs, vt), vt);
                B.CreateCall(xprt("xprt_hmap_set", B.getVoidTy(),
                                  {opaque_ptr(), B.getInt64Ty(), B.getInt64Ty()}),
                             {nm, store_element_raw(dk, kt),
                              store_element_raw(dv, vt)});
            });
            B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {keys});
            return nm;
        }
        if (std::string se = set_elem_type(bt); !se.empty()) {
            if (!type_needs_deep_clone(se))
                return B.CreateCall(xprt("xprt_hset_clone", opaque_ptr(), {opaque_ptr()}),
                                    {v}, "set_dclone");
            // Elements that themselves contain handles cannot be
            // replaced in place inside a hash set; rebuild into a
            // fresh set whose elements are deep clones.
            Value* elems = B.CreateCall(xprt("xprt_hset_to_vec", opaque_ptr(), {opaque_ptr()}), {v});
            Value* ns = spawn_set_handle(se);
            Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {elems});
            emit_index_loop(len, [&](Value* i) {
                Value* raw = B.CreateCall(
                    xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {elems, i});
                Value* ev = deep_clone_value(load_element_raw(raw, se), se);
                B.CreateCall(xprt("xprt_hset_add", B.getInt32Ty(), {opaque_ptr(), B.getInt64Ty()}),
                             {ns, store_element_raw(ev, se)});
            });
            B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {elems});
            return ns;
        }
        if (auto fit = forge_field_types.find(bt);
            fit != forge_field_types.end() && forge_types.count(bt)) {
            bool any = false;
            for (auto& ft : fit->second) if (type_needs_deep_clone(ft)) { any = true; break; }
            if (!any) return v;
            StructType* sty = forge_types.at(bt);
            Value* tmp = entry_alloca(sty, "forge_dclone");
            B.CreateStore(coerce_value(v, sty), tmp);
            for (size_t i = 0; i < fit->second.size(); i++) {
                if (!type_needs_deep_clone(fit->second[i])) continue;
                Value* gep = B.CreateStructGEP(sty, tmp, (unsigned)i);
                Value* fv = B.CreateLoad(sty->getElementType(i), gep);
                B.CreateStore(coerce_value(deep_clone_value(fv, fit->second[i]),
                                           sty->getElementType(i)), gep);
            }
            return B.CreateLoad(sty, tmp);
        }
        {
            auto dit = enum_decls.find(bt);
            if (dit != enum_decls.end() && !enum_types.count(bt)) gen_enum(*dit->second);
            auto eit = enum_types.find(bt);
            if (eit != enum_types.end()) {
                const EnumInfo& ei = eit->second;
                bool any = false;
                for (auto& var : ei.variants) {
                    for (auto& ft : var.field_types)
                        if (type_needs_deep_clone(ft)) { any = true; break; }
                    if (any) break;
                }
                if (!any) return v;
                Value* tmp = entry_alloca(ei.type, "enum_dclone");
                B.CreateStore(coerce_value(v, ei.type), tmp);
                Value* payload = B.CreateStructGEP(ei.type, tmp, 1);
                Type* arr_ty = ei.type->getElementType(1);
                Value* tag = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ei.type, tmp, 0));
                Function* fn = B.GetInsertBlock()->getParent();
                BasicBlock* merge = BasicBlock::Create(ctx, "dclone_merge", fn);
                SwitchInst* sw = B.CreateSwitch(tag, merge, (unsigned)ei.variants.size());
                for (auto& var : ei.variants) {
                    bool var_any = false;
                    for (auto& ft : var.field_types)
                        if (type_needs_deep_clone(ft)) { var_any = true; break; }
                    if (!var_any) continue;
                    BasicBlock* bb = BasicBlock::Create(ctx, "dclone_var", fn);
                    sw->addCase(B.getInt32(var.tag), bb);
                    B.SetInsertPoint(bb);
                    for (size_t j = 0; j < var.field_types.size(); j++) {
                        if (!type_needs_deep_clone(var.field_types[j])) continue;
                        Value* fv = load_field(payload, arr_ty, var.field_off[j], var.field_types[j]);
                        Value* cv = deep_clone_value(fv, var.field_types[j]);
                        store_field(payload, arr_ty, var.field_off[j], var.field_types[j], cv);
                    }
                    B.CreateBr(merge);
                }
                B.SetInsertPoint(merge);
                return B.CreateLoad(ei.type, tmp);
            }
        }
        return v;
    }

    // ── Deterministic destruction (Stage 5) ───────────────────
    // Mirror of deep_clone_value: destroy_value releases exactly
    // what a deep clone retained/allocated. Per-type functions for
    // the same recursion reason as clone functions (Json).
    bool type_needs_destroy(const std::string& t) {
        return type_needs_deep_clone(t);
    }
    void destroy_value(Value* v, const std::string& src) {
        std::string bt = base_type_name(src);
        if (!type_needs_destroy(bt)) return;
        if (v->getType()->isPointerTy() && !is_container_src(bt) &&
            bt != "str" && bt != "string")
            v = coerce_value(v, xp_type(bt));
        B.CreateCall(destroy_fn_for(bt), {v});
    }
    // Destroy a container element in stored-slot form, freeing its
    // heap box when composite. Only for slots the container being
    // mutated/destroyed uniquely owns (never clone-body shallow
    // slots, which still alias the source container's boxes).
    void destroy_element_slot(Value* slot, const std::string& src) {
        std::string bt = base_type_name(src);
        if (!type_needs_destroy(bt)) return;
        destroy_value(load_element_raw(slot, bt), bt);
        if (is_composite_src(bt))
            B.CreateCall(xprt("free", B.getVoidTy(), {opaque_ptr()}),
                         {slot});
    }
    // Find the stored slot in a keys/elements snapshot equal to a
    // lookup slot. Map/Set remove must destroy the STORED key/
    // element (uniquely owned by the container), which the
    // runtime remove API does not hand back; the snapshot borrows
    // the slots, so recording the matching slot word and
    // destroying it after the remove is the ownership transfer.
    // Returns {found, slot}.
    std::pair<Value*, Value*> find_stored_slot(Value* snap, Value* lookup_slot,
                                               const std::string& src) {
        std::string bt = base_type_name(src);
        Value* found_slot = entry_alloca(B.getInt64Ty(), "stored_slot");
        Value* found_flag = entry_alloca(B.getInt1Ty(), "stored_found");
        B.CreateStore(B.getInt64(0), found_slot);
        B.CreateStore(B.getInt1(false), found_flag);
        Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {snap});
        emit_index_loop(len, [&](Value* i) {
            Value* raw = B.CreateCall(
                xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {snap, i});
            Value* slot = raw;
            Value* eq;
            if (bt == "str" || bt == "string") {
                Value* rc = B.CreateCall(
                    xprt("xprt_str_cmp", B.getInt32Ty(), {xpstr_ptr_ty(), xpstr_ptr_ty()}),
                    {B.CreateIntToPtr(slot, xpstr_ptr_ty()),
                     B.CreateIntToPtr(lookup_slot, xpstr_ptr_ty())});
                eq = B.CreateICmpEQ(rc, B.getInt32(0));
            } else if (is_composite_src(bt)) {
                Value* rc = B.CreateCall(
                    xprt("xprt_key_cmp", B.getInt32Ty(),
                         {opaque_ptr(), opaque_ptr(), opaque_ptr()}),
                    {slot,
                     B.CreateIntToPtr(lookup_slot, opaque_ptr()),
                     make_cstr(key_descriptor(bt))});
                eq = B.CreateICmpEQ(rc, B.getInt32(0));
            } else {
                eq = B.CreateICmpEQ(slot, lookup_slot);
            }
            Function* curf = B.GetInsertBlock()->getParent();
            BasicBlock* hit_bb = BasicBlock::Create(ctx, "stored_hit", curf);
            BasicBlock* next_bb = BasicBlock::Create(ctx, "stored_next", curf);
            B.CreateCondBr(eq, hit_bb, next_bb);
            B.SetInsertPoint(hit_bb);
            B.CreateStore(slot, found_slot);
            B.CreateStore(B.getInt1(true), found_flag);
            B.CreateBr(next_bb);
            B.SetInsertPoint(next_bb);
        });
        return {B.CreateLoad(B.getInt1Ty(), found_flag),
                B.CreateLoad(B.getInt64Ty(), found_slot)};
    }
    // Destroy a recorded stored slot if it was found.
    void destroy_found_slot(std::pair<Value*, Value*> found,
                            const std::string& src) {
        if (!type_needs_destroy(src)) return;
        Function* curf = B.GetInsertBlock()->getParent();
        BasicBlock* del_bb = BasicBlock::Create(ctx, "stored_destroy", curf);
        BasicBlock* done_bb = BasicBlock::Create(ctx, "stored_done", curf);
        B.CreateCondBr(found.first, del_bb, done_bb);
        B.SetInsertPoint(del_bb);
        destroy_element_slot(found.second, src);
        B.CreateBr(done_bb);
        B.SetInsertPoint(done_bb);
    }
    Function* destroy_fn_for(const std::string& src) {
        std::string bt = base_type_name(src);
        auto it = destroy_fns_.find(bt);
        if (it != destroy_fns_.end()) return it->second;
        Type* ty = xp_type(bt);
        auto* ft = FunctionType::get(B.getVoidTy(), {ty}, false);
        Function* fn = Function::Create(ft, Function::InternalLinkage,
                                        "__xpdestroy_" + sanitize_id(bt), &M);
        destroy_fns_[bt] = fn;
        auto saved_ip = B.saveIP();
        BasicBlock* entry = BasicBlock::Create(ctx, "entry", fn);
        B.SetInsertPoint(entry);
        emit_destroy_body(fn->getArg(0), bt);
        if (!xp_has_terminator(B.GetInsertBlock())) B.CreateRetVoid();
        // No verifyFunction here (see gen_pulse).
        B.restoreIP(saved_ip);
        return fn;
    }
    void emit_destroy_body(Value* v, const std::string& src) {
        std::string bt = base_type_name(src);
        if (bt == "str" || bt == "string") {
            B.CreateCall(xprt("xprt_str_release", B.getVoidTy(), {xpstr_ptr_ty()}), {v});
            return;
        }
        if (is_fn_src(bt)) {
            Value* cv = coerce_value(v, closure_ty());
            B.CreateCall(xprt("xprt_env_release", B.getVoidTy(), {opaque_ptr()}),
                         {B.CreateExtractValue(cv, {1})});
            return;
        }
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            Type* sty = xp_type(bt);
            Value* tmp = entry_alloca(sty, "tuple_destroy");
            B.CreateStore(coerce_value(v, sty), tmp);
            for (size_t i = 0; i < elems.size(); i++) {
                if (!type_needs_destroy(elems[i])) continue;
                Value* gep = B.CreateStructGEP(sty, tmp, (unsigned)i);
                destroy_value(B.CreateLoad(sty->getStructElementType((unsigned)i), gep), elems[i]);
            }
            return;
        }
        // Container handles may be null (declared, never assigned).
        auto guard_null = [&](const std::function<void()>& body) {
            Function* fn = B.GetInsertBlock()->getParent();
            BasicBlock* live = BasicBlock::Create(ctx, "destroy_live", fn);
            BasicBlock* done = BasicBlock::Create(ctx, "destroy_done", fn);
            Value* is_null = B.CreateICmpEQ(v, Constant::getNullValue(opaque_ptr()));
            B.CreateCondBr(is_null, done, live);
            B.SetInsertPoint(live);
            body();
            if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(done);
            B.SetInsertPoint(done);
        };
        if (std::string e = vec_elem_type(bt); !e.empty()) {
            guard_null([&] {
                if (type_needs_destroy(e)) {
                    Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {v});
                    emit_index_loop(len, [&](Value* i) {
                        Value* raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {v, i});
                        destroy_element_slot(raw, e);
                    });
                }
                B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {v});
            });
            return;
        }
        if (auto kv = map_kv_type(bt); !kv.first.empty()) {
            guard_null([&] {
                // Keys and values are uniquely owned (clone
                // rebuilds deep-cloning both), so destroy both.
                // Snapshots borrow the slots; the map is dying, so
                // destroying through them is the ownership transfer.
                if (type_needs_destroy(kv.first)) {
                    Value* keys = B.CreateCall(xprt("xprt_hmap_keys", opaque_ptr(), {opaque_ptr()}), {v});
                    Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {keys});
                    const std::string kt = kv.first;
                    emit_index_loop(len, [&](Value* i) {
                        Value* raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {keys, i});
                        destroy_element_slot(raw, kt);
                    });
                    B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {keys});
                }
                if (type_needs_destroy(kv.second)) {
                    Value* vals = B.CreateCall(xprt("xprt_hmap_values", opaque_ptr(), {opaque_ptr()}), {v});
                    Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {vals});
                    const std::string vt = kv.second;
                    emit_index_loop(len, [&](Value* i) {
                        Value* raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {vals, i});
                        destroy_element_slot(raw, vt);
                    });
                    B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {vals});
                }
                B.CreateCall(xprt("xprt_hmap_free", B.getVoidTy(), {opaque_ptr()}), {v});
            });
            return;
        }
        if (std::string se = set_elem_type(bt); !se.empty()) {
            guard_null([&] {
                if (type_needs_destroy(se)) {
                    Value* elems = B.CreateCall(xprt("xprt_hset_to_vec", opaque_ptr(), {opaque_ptr()}), {v});
                    Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {elems});
                    emit_index_loop(len, [&](Value* i) {
                        Value* raw = B.CreateCall(
                            xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {elems, i});
                        destroy_element_slot(raw, se);
                    });
                    B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {elems});
                }
                B.CreateCall(xprt("xprt_hset_free", B.getVoidTy(), {opaque_ptr()}), {v});
            });
            return;
        }
        if (auto fit = forge_field_types.find(bt);
            fit != forge_field_types.end() && forge_types.count(bt)) {
            StructType* sty = forge_types.at(bt);
            Value* tmp = entry_alloca(sty, "forge_destroy");
            B.CreateStore(coerce_value(v, sty), tmp);
            for (size_t i = 0; i < fit->second.size(); i++) {
                if (!type_needs_destroy(fit->second[i])) continue;
                Value* gep = B.CreateStructGEP(sty, tmp, (unsigned)i);
                destroy_value(B.CreateLoad(sty->getElementType(i), gep), fit->second[i]);
            }
            return;
        }
        {
            auto dit = enum_decls.find(bt);
            if (dit != enum_decls.end() && !enum_types.count(bt)) gen_enum(*dit->second);
            auto eit = enum_types.find(bt);
            if (eit != enum_types.end()) {
                const EnumInfo& ei = eit->second;
                Value* tmp = entry_alloca(ei.type, "enum_destroy");
                B.CreateStore(coerce_value(v, ei.type), tmp);
                Value* payload = B.CreateStructGEP(ei.type, tmp, 1);
                Type* arr_ty = ei.type->getElementType(1);
                Value* tag = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ei.type, tmp, 0));
                Function* fn = B.GetInsertBlock()->getParent();
                BasicBlock* merge = BasicBlock::Create(ctx, "destroy_merge", fn);
                SwitchInst* sw = B.CreateSwitch(tag, merge, (unsigned)ei.variants.size());
                for (auto& var : ei.variants) {
                    bool var_any = false;
                    for (auto& ft : var.field_types)
                        if (type_needs_destroy(ft)) { var_any = true; break; }
                    if (!var_any) continue;
                    BasicBlock* bb = BasicBlock::Create(ctx, "destroy_var", fn);
                    sw->addCase(B.getInt32(var.tag), bb);
                    B.SetInsertPoint(bb);
                    for (size_t j = 0; j < var.field_types.size(); j++) {
                        if (!type_needs_destroy(var.field_types[j])) continue;
                        destroy_value(load_field(payload, arr_ty, var.field_off[j],
                                                 var.field_types[j]),
                                      var.field_types[j]);
                    }
                    B.CreateBr(merge);
                }
                B.SetInsertPoint(merge);
                return;
            }
        }
    }

    // ── Structural equality (== / !=) ─────────────────────────
    // The C++ backends compare forge/enum/Vec/Map/Set values by
    // content; this backend used to throw on any struct operand
    // (enum/forge == crashed or errored) and silently compared
    // container HANDLES by address. Per-type eq functions, like
    // clone/destroy, so recursive types (Json) terminate codegen.
    // Borrowed element loads only: eq never clones or destroys.
    Value* eq_value(Value* a, Value* b, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt))
            throw std::runtime_error("operator `==` on a closure value is not "
                                     "supported (sema XP2064) in the LLVM backend");
        Type* ty = xp_type(bt);
        return B.CreateCall(eq_fn_for(bt),
                            {coerce_value(a, ty), coerce_value(b, ty)}, "veq");
    }
    Function* eq_fn_for(const std::string& src) {
        std::string bt = base_type_name(src);
        auto it = eq_fns_.find(bt);
        if (it != eq_fns_.end()) return it->second;
        Type* ty = xp_type(bt);
        auto* ft = FunctionType::get(B.getInt1Ty(), {ty, ty}, false);
        Function* fn = Function::Create(ft, Function::InternalLinkage,
                                        "__xpeq_" + sanitize_id(bt), &M);
        eq_fns_[bt] = fn;
        auto saved_ip = B.saveIP();
        BasicBlock* entry = BasicBlock::Create(ctx, "entry", fn);
        B.SetInsertPoint(entry);
        Value* res = emit_eq_body(fn->getArg(0), fn->getArg(1), bt);
        B.CreateRet(res);
        // No verifyFunction here (see gen_pulse).
        B.restoreIP(saved_ip);
        return fn;
    }
    Value* emit_eq_body(Value* a, Value* b, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt))
            throw std::runtime_error("operator `==` on a closure value is not "
                                     "supported (sema XP2064) in the LLVM backend");
        if (bt == "str" || bt == "string") {
            Value* rc = B.CreateCall(xprt("xprt_str_eq", B.getInt32Ty(),
                                          {xpstr_ptr_ty(), xpstr_ptr_ty()}), {a, b});
            return B.CreateICmpNE(rc, B.getInt32(0));
        }
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            Value* r = B.getInt1(true);
            for (size_t i = 0; i < elems.size(); i++)
                r = B.CreateAnd(r, eq_value(B.CreateExtractValue(a, {(unsigned)i}),
                                            B.CreateExtractValue(b, {(unsigned)i}),
                                            elems[i]));
            return r;
        }
        if (std::string e = vec_elem_type(bt); !e.empty()) {
            Value* la = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {a});
            Value* lb = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {b});
            Value* res = entry_alloca(B.getInt1Ty(), "eq_res");
            B.CreateStore(B.CreateICmpEQ(la, lb), res);
            // Only walk elements when lengths match (else b.get panics).
            Value* n = B.CreateSelect(B.CreateICmpEQ(la, lb), la, B.getInt64(0));
            emit_index_loop(n, [&](Value* i) {
                Value* ra = B.CreateCall(xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {a, i});
                Value* rb = B.CreateCall(xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {b, i});
                Value* ev = eq_value(load_element_raw(ra, e),
                                     load_element_raw(rb, e), e);
                B.CreateStore(B.CreateAnd(B.CreateLoad(B.getInt1Ty(), res), ev), res);
            });
            return B.CreateLoad(B.getInt1Ty(), res);
        }
        if (auto kv = map_kv_type(bt); !kv.first.empty()) {
            Value* la = B.CreateCall(xprt("xprt_hmap_len", B.getInt64Ty(), {opaque_ptr()}), {a});
            Value* lb = B.CreateCall(xprt("xprt_hmap_len", B.getInt64Ty(), {opaque_ptr()}), {b});
            Value* res = entry_alloca(B.getInt1Ty(), "eq_res");
            B.CreateStore(B.CreateICmpEQ(la, lb), res);
            Value* keys = B.CreateCall(xprt("xprt_hmap_keys", opaque_ptr(), {opaque_ptr()}), {a});
            Value* n = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {keys});
            const std::string vt = kv.second;
            emit_index_loop(n, [&](Value* i) {
                Value* kraw = B.CreateCall(xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {keys, i});
                Value* ks = kraw;
                Value* has = B.CreateCall(xprt("xprt_hmap_has", B.getInt32Ty(),
                                               {opaque_ptr(), B.getInt64Ty()}), {b, ks});
                Function* fn = B.GetInsertBlock()->getParent();
                BasicBlock* cmp_bb = BasicBlock::Create(ctx, "eq_map_cmp", fn);
                BasicBlock* merge = BasicBlock::Create(ctx, "eq_map_merge", fn);
                B.CreateCondBr(B.CreateICmpNE(has, B.getInt32(0)), cmp_bb, merge);
                // Missing key: result false (stored on the merge path
                // only when has==0; use a select on the loaded value).
                B.SetInsertPoint(cmp_bb);
                Value* va = B.CreateCall(xprt("xprt_hmap_get", B.getInt64Ty(),
                                              {opaque_ptr(), B.getInt64Ty()}), {a, ks});
                Value* vb = B.CreateCall(xprt("xprt_hmap_get", B.getInt64Ty(),
                                              {opaque_ptr(), B.getInt64Ty()}), {b, ks});
                Value* ev = eq_value(load_element_raw(va, vt), load_element_raw(vb, vt), vt);
                B.CreateStore(B.CreateAnd(B.CreateLoad(B.getInt1Ty(), res), ev), res);
                B.CreateBr(merge);
                B.SetInsertPoint(merge);
                B.CreateStore(B.CreateAnd(B.CreateLoad(B.getInt1Ty(), res),
                                          B.CreateICmpNE(has, B.getInt32(0))), res);
            });
            B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {keys});
            return B.CreateLoad(B.getInt1Ty(), res);
        }
        if (std::string se = set_elem_type(bt); !se.empty()) {
            Value* la = B.CreateCall(xprt("xprt_hset_len", B.getInt64Ty(), {opaque_ptr()}), {a});
            Value* lb = B.CreateCall(xprt("xprt_hset_len", B.getInt64Ty(), {opaque_ptr()}), {b});
            Value* res = entry_alloca(B.getInt1Ty(), "eq_res");
            B.CreateStore(B.CreateICmpEQ(la, lb), res);
            Value* elems = B.CreateCall(xprt("xprt_hset_to_vec", opaque_ptr(), {opaque_ptr()}), {a});
            Value* n = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}), {elems});
            emit_index_loop(n, [&](Value* i) {
                Value* raw = B.CreateCall(xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}), {elems, i});
                Value* has = B.CreateCall(xprt("xprt_hset_has", B.getInt32Ty(),
                                               {opaque_ptr(), B.getInt64Ty()}),
                                          {b, raw});
                B.CreateStore(B.CreateAnd(B.CreateLoad(B.getInt1Ty(), res),
                                          B.CreateICmpNE(has, B.getInt32(0))), res);
            });
            B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {elems});
            return B.CreateLoad(B.getInt1Ty(), res);
        }
        if (auto fit = forge_field_types.find(bt);
            fit != forge_field_types.end() && forge_types.count(bt)) {
            Value* r = B.getInt1(true);
            for (size_t i = 0; i < fit->second.size(); i++)
                r = B.CreateAnd(r, eq_value(B.CreateExtractValue(a, {(unsigned)i}),
                                            B.CreateExtractValue(b, {(unsigned)i}),
                                            fit->second[i]));
            return r;
        }
        {
            auto dit = enum_decls.find(bt);
            if (dit != enum_decls.end() && !enum_types.count(bt)) gen_enum(*dit->second);
            auto eit = enum_types.find(bt);
            if (eit != enum_types.end()) {
                const EnumInfo& ei = eit->second;
                Value* ta = entry_alloca(ei.type, "eq_a");
                Value* tb = entry_alloca(ei.type, "eq_b");
                B.CreateStore(coerce_value(a, ei.type), ta);
                B.CreateStore(coerce_value(b, ei.type), tb);
                Value* tag_a = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ei.type, ta, 0));
                Value* tag_b = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ei.type, tb, 0));
                Value* res = entry_alloca(B.getInt1Ty(), "eq_res");
                B.CreateStore(B.CreateICmpEQ(tag_a, tag_b), res);
                Function* fn = B.GetInsertBlock()->getParent();
                BasicBlock* merge = BasicBlock::Create(ctx, "eq_merge", fn);
                // Only the ACTIVE variant's payload may be read: the
                // other variants' words are uninitialised/zero and a
                // str field there is not a valid XpStr*.
                SwitchInst* sw = B.CreateSwitch(tag_a, merge, (unsigned)ei.variants.size());
                Type* arr_ty = ei.type->getElementType(1);
                for (auto& var : ei.variants) {
                    if (var.field_types.empty()) continue;
                    BasicBlock* bb = BasicBlock::Create(ctx, "eq_var", fn);
                    sw->addCase(B.getInt32(var.tag), bb);
                    B.SetInsertPoint(bb);
                    Value* pa = B.CreateStructGEP(ei.type, ta, 1);
                    Value* pb = B.CreateStructGEP(ei.type, tb, 1);
                    Value* r = B.CreateLoad(B.getInt1Ty(), res);
                    for (size_t j = 0; j < var.field_types.size(); j++)
                        r = B.CreateAnd(r, eq_value(
                            load_field(pa, arr_ty, var.field_off[j], var.field_types[j]),
                            load_field(pb, arr_ty, var.field_off[j], var.field_types[j]),
                            var.field_types[j]));
                    B.CreateStore(r, res);
                    B.CreateBr(merge);
                }
                B.SetInsertPoint(merge);
                return B.CreateLoad(B.getInt1Ty(), res);
            }
        }
        // Scalars: float (NaN != NaN, as on the C++ backends), int,
        // bool, char, sized numerics.
        if (a->getType()->isFloatingPointTy()) return B.CreateFCmpOEQ(a, b);
        if (a->getType()->isIntegerTy()) return B.CreateICmpEQ(a, b);
        throw std::runtime_error("operator `==` on a value of type '" + bt +
                                 "' is not supported by the LLVM backend");
    }
    // Register a slot as owned by the current frame (idempotent by
    // slot pointer). A newly registered slot is null-initialised so
    // release-old / function-exit destroy is safe on paths where
    // the declaration never executed.
    bool ensure_owned(Value* slot, Type* ty, const std::string& src) {
        if (!owned_active_ || !slot || !ty) return false;
        std::string bt = base_type_name(src);
        if (!type_needs_destroy(bt)) return false;
        for (auto& o : cur_owned_) if (o.slot == slot) return true;
        cur_owned_.push_back({slot, ty, bt});
        // Null-initialise in the ENTRY block, not at the declaration
        // site: a declaration inside a loop re-executes its store
        // every iteration, and nulling there would lose the
        // previous iteration's value before release-old destroys it.
        if (auto* ai = dyn_cast<AllocaInst>(slot)) {
            // Immediately after the alloca itself (owned slots are
            // entry-block allocas, so this runs once at frame entry
            // and dominates every use).
            auto saved = B.saveIP();
            B.SetInsertPoint(ai->getParent(), std::next(ai->getIterator()));
            B.CreateStore(Constant::getNullValue(ty), slot);
            B.restoreIP(saved);
        } else {
            B.CreateStore(Constant::getNullValue(ty), slot);
        }
        return true;
    }
    bool is_owned_slot(Value* slot) {
        for (auto& o : cur_owned_) if (o.slot == slot) return true;
        return false;
    }
    // Destroy the value currently in an owned slot and null it.
    void release_owned_slot(Value* slot) {
        for (auto& o : cur_owned_) {
            if (o.slot != slot) continue;
            destroy_value(B.CreateLoad(o.ty, o.slot), o.src);
            B.CreateStore(Constant::getNullValue(o.ty), o.slot);
            return;
        }
    }
    // Destroy every owned slot (reverse declaration order), before
    // a return. Slots stay registered; a later path in the same
    // frame would see nulls, which destroy safely.
    void emit_owned_releases() {
        for (int i = (int)cur_owned_.size() - 1; i >= 0; i--) {
            auto o = cur_owned_[i];
            destroy_value(B.CreateLoad(o.ty, o.slot), o.src);
            B.CreateStore(Constant::getNullValue(o.ty), o.slot);
        }
    }
    // Declared source type of fn's parameter `idx` ("" if unknown).
    std::string param_src_of(Function* fn, size_t idx) {
        if (!fn) return "";
        auto it = fn_param_src_.find(fn->getName().str());
        if (it == fn_param_src_.end() || idx >= it->second.size()) return "";
        return it->second[idx];
    }
    // True when an `own` argument is a place rooted at a slot this
    // frame owns (a local/parameter binding, or a field chain rooted
    // at one): sema's move tracking guarantees the place is not read
    // again before reinitialisation, so the value can truly move —
    // the callee destroys it and transfer_own_arg nulls the place.
    bool own_arg_is_frame_move(const ASTNode* arg_node) {
        const ASTNode* root = arg_node;
        while (root && root->kind == NodeKind::MemberExpr &&
               !root->children.empty() && root->children[0])
            root = root->children[0].get();
        if (!root || (root->kind != NodeKind::Identifier &&
                      root->kind != NodeKind::PathExpr))
            return false;
        Value* slot = lookup(root->value);
        return slot && is_owned_slot(slot);
    }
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
                               const std::string& param_src, Value* v) {
        if (!arg_node || !v) return v;
        if (param_src.compare(0, 4, "own ") != 0) return v;
        if (arg_node->kind != NodeKind::Identifier &&
            arg_node->kind != NodeKind::MemberExpr)
            return v;
        if (is_fresh_value_expr(*arg_node)) return v;
        if (own_arg_is_frame_move(arg_node)) return v;
        std::string bt = base_type_name(param_src);
        if (!type_needs_destroy(bt)) return v;
        return deep_clone_value(coerce_value(v, xp_type(bt)), bt);
    }
    // An `own` argument transfers ownership to the callee: null the
    // caller's slot after the call so this frame does not also
    // destroy the value the callee now owns.
    void transfer_own_arg(const ASTNode* arg_node, const std::string& param_src) {
        // A fresh temporary moved into `own` is owned by the
        // callee now; the caller's statement must not destroy it.
        if (param_src.compare(0, 4, "own ") == 0)
            mark_temp_transferred_node(arg_node);
        if (!arg_node) return;
        if (param_src.compare(0, 4, "own ") != 0) return;
        if (arg_node->kind == NodeKind::Identifier) {
            Value* slot = lookup(arg_node->value);
            if (!slot || !is_owned_slot(slot)) return;
            for (auto& o : cur_owned_)
                if (o.slot == slot) B.CreateStore(Constant::getNullValue(o.ty), o.slot);
            return;
        }
        // Partial move: `take(h.items)` hands the field's handle to
        // the callee, which destroys it, but the parent forge is
        // still owned here and its destroy walks every field — so
        // the moved-from field must be nulled in place (destroy is
        // null-guarded), exactly as a whole-variable move nulls its
        // slot above. Without this the field buffer is freed twice
        // (once by the callee's own parameter, once by the parent's
        // destroy). Only a frame-owned root truly moves: a capture /
        // global / temporary field was cloned by maybe_clone_own_arg
        // before the call, so its place must be left intact.
        // gen_place emits no re-evaluation of the argument, so
        // resolving the place again after the call is side-effect
        // free. A later `h.items = ...` reinitialises the place.
        if (arg_node->kind == NodeKind::MemberExpr &&
            own_arg_is_frame_move(arg_node)) {
            Place p = gen_place(*arg_node);
            if (p.addr && p.ty)
                B.CreateStore(Constant::getNullValue(p.ty), p.addr);
        }
    }
    void transfer_own_args(Function* fn,
                           const std::vector<const ASTNode*>& arg_nodes,
                           size_t param_offset = 0) {
        if (!fn) return;
        auto it = fn_param_src_.find(fn->getName().str());
        if (it == fn_param_src_.end()) return;
        for (size_t i = 0; i < arg_nodes.size(); i++) {
            size_t pi = i + param_offset;
            if (pi < it->second.size()) transfer_own_arg(arg_nodes[i], it->second[pi]);
        }
    }
    // True when an initializer expression already yields a fresh /
    // uniquely-owned value (call result clone, spawn, lambda,
    // literal), so binding it needs no extra deep clone retain.
    bool is_fresh_value_expr(const ASTNode& e) {
        // Call results already carry one owned reference (return
        // sites clone/retain), spawn/tuple fields are cloned at
        // construction. A string literal / f-string / concat is a
        // fresh XpStr allocation this expression uniquely owns:
        // str clone is a DEEP COPY (xprt_str_clone), so cloning a
        // literal into an owned slot leaked the original. A lambda
        // env starts at refcount 0 and is retained by clone, so it
        // is not fresh. Runtime intrinsics (xp_str_slice and
        // friends, extern "C" str returns) hand back a refcount-0
        // XpStr whose clone is likewise a copy — not fresh here
        // because their other callers expect the clone.
        if (e.kind == NodeKind::SpawnExpr || e.kind == NodeKind::TupleExpr ||
            e.kind == NodeKind::StringLit || e.kind == NodeKind::FStringLit)
            return true;
        if (e.kind == NodeKind::BinaryOp && e.value == "+" &&
            static_src_of(e) == "str")
            return true;
        // Enum construction (Enum.Variant / Realm::Enum::Variant):
        // payload fields were cloned at construction, the value
        // itself is fresh.
        if (e.kind == NodeKind::MemberExpr && !e.children.empty() &&
            e.children[0] &&
            (e.children[0]->kind == NodeKind::Identifier ||
             e.children[0]->kind == NodeKind::PathExpr) &&
            enum_types.count(resolve_type_name(e.children[0]->value)) &&
            !lookup(e.children[0]->value))
            return true;
        if (e.kind == NodeKind::PathExpr) {
            size_t cc = e.value.rfind("::");
            if (cc != std::string::npos &&
                enum_types.count(e.value.substr(0, cc)))
                return true;
            return false;
        }
        if (e.kind != NodeKind::CallExpr) return false;
        if (!e.children.empty() && e.children[0] &&
            e.children[0]->kind == NodeKind::Identifier) {
            const std::string& cn = e.children[0]->value;
            if (cn.compare(0, 7, "xp_str_") == 0 ||
                cn.compare(0, 5, "xprt_") == 0) return false;
            auto sh = extern_shapes.find(cn);
            if (sh != extern_shapes.end() && sh->second.str_ret) return false;
        }
        return true;
    }

    // A runtime snapshot Vec (Map.keys/values, Set.to_vec) holds
    // BORROWED element slots owned by the source container. Clone
    // it so the result is a uniquely-owned Vec whose elements are
    // retained/boxed copies, then free the snapshot handle.
    Value* owned_snapshot(Value* snap, const std::string& elem_src) {
        Value* out = deep_clone_value(snap, "Vec<" + elem_src + ">");
        B.CreateCall(xprt("xprt_vec_free", B.getVoidTy(), {opaque_ptr()}), {snap});
        return out;
    }

    // Type name with ownership qualifiers removed ("mut_ref IoError" ->
    // "IoError"): qualifiers change passing, not layout.
    static std::string base_type_name(const std::string& t) {
        std::string s = t;
        for (;;) {
            if (s.compare(0, 8, "mut_ref ") == 0)     s = s.substr(8);
            else if (s.compare(0, 4, "ref ") == 0)    s = s.substr(4);
            else if (s.compare(0, 4, "own ") == 0)    s = s.substr(4);
            else break;
        }
        return s;
    }
    // Width, in 8-byte words, that a value of source type `t` occupies when
    // stored INLINE in an enum payload. Scalars, pointers (str, Vec) and
    // widened bool/double are one word. A nested enum takes its full struct
    // (tag word + payload words). A forge takes the sum of its fields'
    // widths — it is flattened into the payload the same way, so a
    // Result<str, IoError> is a plain value with no hidden allocation,
    // exactly like the C++ backends' by-value variant payload. A forge
    // that contains itself by value has no finite width and is rejected
    // loudly (forge_sizing is the cycle guard), never mis-sized.
    unsigned field_words_of(const std::string& t) {
        std::string bt = base_type_name(t);
        if (is_fn_src(bt)) return 2;
        if (is_tuple_src(bt)) {
            unsigned w = 0;
            for (auto& et : tuple_elem_types(bt)) w += field_words_of(et);
            return std::max(1u, w);
        }
        auto eit = enum_types.find(bt);
        if (eit != enum_types.end()) return 1 + std::max(1u, eit->second.slots);
        // An enum reached only through a forge's field may not be sized
        // yet (gen_enum's own dependency step only covers direct enum
        // fields): size it on demand, as gen_enum does for its fields.
        auto dit = enum_decls.find(bt);
        if (dit != enum_decls.end()) {
            gen_enum(*dit->second);
            auto eit2 = enum_types.find(bt);
            if (eit2 != enum_types.end()) return 1 + std::max(1u, eit2->second.slots);
        }
        auto fit = forge_field_types.find(bt);
        if (fit != forge_field_types.end()) {
            if (!forge_sizing.insert(bt).second)
                throw std::runtime_error("forge '" + bt + "' contains itself by value "
                    "(directly or through another forge/enum); a recursive type needs an "
                    "indirect payload, which the LLVM backend does not support yet");
            unsigned w = 0;
            for (auto& ft : fit->second) w += field_words_of(ft);
            forge_sizing.erase(bt);
            return std::max(1u, w);
        }
        if (forge_types.count(bt))
            throw std::runtime_error("forge-typed enum payload '" + bt +
                                     "' has no recorded field layout (compiler bug)");
        return 1;
    }
    // Store `val` (as produced by gen_expr) into payload word offset `off`
    // of the payload array `payload`, of source type `src`.
    void store_field(Value* payload, Type* arr_ty, unsigned off,
                     const std::string& src, Value* val) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt)) {
            Value* cv = coerce_value(val, closure_ty());
            for (unsigned k = 0; k < 2; k++) {
                Value* word = B.CreatePtrToInt(B.CreateExtractValue(cv, {k}), B.getInt64Ty());
                Value* dst = B.CreateInBoundsGEP(arr_ty, payload,
                                                 {B.getInt32(0), B.getInt32(off + k)});
                B.CreateStore(word, dst);
            }
            return;
        }
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            Type* sty = xp_type(bt);
            Value* srcp = val;
            if (!val->getType()->isPointerTy()) {
                srcp = entry_alloca(sty, "tuple_tmp");
                B.CreateStore(coerce_value(val, sty), srcp);
            }
            unsigned foff = off;
            for (size_t i = 0; i < elems.size(); i++) {
                Value* fv = B.CreateLoad(sty->getStructElementType((unsigned)i),
                                         B.CreateStructGEP(sty, srcp, (unsigned)i));
                store_field(payload, arr_ty, foff, elems[i], fv);
                foff += field_words_of(elems[i]);
            }
            return;
        }
        auto fit = forge_field_types.find(bt);
        if (fit != forge_field_types.end() && forge_types.count(bt)) {
            // Forge payload: flatten the struct into consecutive payload
            // words, field by field (recursing for enum/forge fields).
            // gen_expr yields a pointer to the forge's alloca (spawn) or
            // the struct value (a variable load); normalise to a pointer.
            StructType* sty = forge_types.at(bt);
            Value* srcp = val;
            if (!val->getType()->isPointerTy()) {
                srcp = entry_alloca(sty, "forge_tmp");
                B.CreateStore(val, srcp);
            }
            unsigned foff = off;
            for (size_t i = 0; i < fit->second.size(); i++) {
                Value* fv = B.CreateLoad(sty->getElementType(i),
                                         B.CreateStructGEP(sty, srcp, (unsigned)i));
                store_field(payload, arr_ty, foff, fit->second[i], fv);
                foff += field_words_of(fit->second[i]);
            }
            return;
        }
        auto eit = enum_types.find(bt);
        if (eit != enum_types.end()) {
            // Nested enum: gen_expr yields a pointer to its alloca (or the
            // struct value). Copy its words into consecutive payload words.
            const EnumInfo& ie = eit->second;
            unsigned w = 1 + std::max(1u, ie.slots);
            Value* srcp = val;
            if (!val->getType()->isPointerTy()) {
                srcp = entry_alloca(ie.type, "nest_tmp");
                B.CreateStore(val, srcp);
            }
            for (unsigned k = 0; k < w; k++) {
                // word k of the inner struct: word 0 is the i32 tag (widened),
                // words 1.. are its payload array elements.
                Value* word;
                if (k == 0) {
                    Value* t = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(ie.type, srcp, 0));
                    word = B.CreateZExt(t, B.getInt64Ty());
                } else {
                    Value* ip = B.CreateStructGEP(ie.type, srcp, 1);
                    Value* eg = B.CreateInBoundsGEP(ie.type->getElementType(1), ip,
                                                    {B.getInt32(0), B.getInt32(k - 1)});
                    word = B.CreateLoad(B.getInt64Ty(), eg);
                }
                Value* dst = B.CreateInBoundsGEP(arr_ty, payload, {B.getInt32(0), B.getInt32(off + k)});
                B.CreateStore(word, dst);
            }
            return;
        }
        Value* dst = B.CreateInBoundsGEP(arr_ty, payload, {B.getInt32(0), B.getInt32(off)});
        B.CreateStore(to_slot(val), dst);
    }
    // Inverse: read the field of source type `src` at payload word `off`.
    // A nested enum is rebuilt into a fresh alloca and returned as the
    // struct VALUE (so callers can store it like any other struct).
    Value* load_field(Value* payload, Type* arr_ty, unsigned off, const std::string& src) {
        std::string bt = base_type_name(src);
        if (is_fn_src(bt)) {
            Value* out = Constant::getNullValue(closure_ty());
            for (unsigned k = 0; k < 2; k++) {
                Value* sp = B.CreateInBoundsGEP(arr_ty, payload,
                                                {B.getInt32(0), B.getInt32(off + k)});
                Value* word = B.CreateLoad(B.getInt64Ty(), sp);
                out = B.CreateInsertValue(out, B.CreateIntToPtr(word, opaque_ptr()), {k});
            }
            return out;
        }
        if (is_tuple_src(bt)) {
            auto elems = tuple_elem_types(bt);
            Type* sty = xp_type(bt);
            Value* tmp = entry_alloca(sty, "tuple_val");
            B.CreateStore(Constant::getNullValue(sty), tmp);
            unsigned foff = off;
            for (size_t i = 0; i < elems.size(); i++) {
                Value* fv = load_field(payload, arr_ty, foff, elems[i]);
                B.CreateStore(coerce_value(fv, sty->getStructElementType((unsigned)i)),
                              B.CreateStructGEP(sty, tmp, (unsigned)i));
                foff += field_words_of(elems[i]);
            }
            return B.CreateLoad(sty, tmp);
        }
        auto fit = forge_field_types.find(bt);
        if (fit != forge_field_types.end() && forge_types.count(bt)) {
            // Forge payload: rebuild the struct into a fresh alloca and
            // return it as the struct VALUE, like the nested-enum path
            // below — so probe bindings, `?` and ordinary stores can treat
            // it like any other struct value.
            StructType* sty = forge_types.at(bt);
            Value* tmp = entry_alloca(sty, "forge_val");
            unsigned foff = off;
            for (size_t i = 0; i < fit->second.size(); i++) {
                Value* fv = load_field(payload, arr_ty, foff, fit->second[i]);
                B.CreateStore(fv, B.CreateStructGEP(sty, tmp, (unsigned)i));
                foff += field_words_of(fit->second[i]);
            }
            return B.CreateLoad(sty, tmp);
        }
        auto eit = enum_types.find(bt);
        if (eit != enum_types.end()) {
            const EnumInfo& ie = eit->second;
            unsigned w = 1 + std::max(1u, ie.slots);
            Value* tmp = entry_alloca(ie.type, "nest_val");
            for (unsigned k = 0; k < w; k++) {
                Value* sp = B.CreateInBoundsGEP(arr_ty, payload, {B.getInt32(0), B.getInt32(off + k)});
                Value* word = B.CreateLoad(B.getInt64Ty(), sp);
                if (k == 0) {
                    B.CreateStore(B.CreateTrunc(word, B.getInt32Ty()), B.CreateStructGEP(ie.type, tmp, 0));
                } else {
                    Value* ip = B.CreateStructGEP(ie.type, tmp, 1);
                    Value* eg = B.CreateInBoundsGEP(ie.type->getElementType(1), ip,
                                                    {B.getInt32(0), B.getInt32(k - 1)});
                    B.CreateStore(word, eg);
                }
            }
            return B.CreateLoad(ie.type, tmp);
        }
        Value* sp = B.CreateInBoundsGEP(arr_ty, payload, {B.getInt32(0), B.getInt32(off)});
        return from_slot(B.CreateLoad(B.getInt64Ty(), sp), src);
    }
    const EnumVariantInfo* find_variant(const EnumInfo& e, const std::string& vname) {
        for (auto& v : e.variants) if (v.name == vname) return &v;
        return nullptr;
    }

    // Build `Enum.Variant(args...)` (or the bare `Enum.Variant`) in a fresh
    // alloca and return a POINTER to it — the same convention SpawnExpr
    // uses, so ReturnStmt / AtomDecl / call-argument paths that already
    // "load through a pointer when a struct is expected" work unchanged.
    // Returns nullptr when `enum_name` is not a registered enum, so the
    // caller can fall through to ordinary call/member handling.
    Value* gen_enum_construct(const std::string& enum_name_in, const std::string& vname,
                              const std::vector<ASTNodePtr>& args) {
        // Bare enum name inside its realm resolves qualified.
        std::string enum_name = resolve_type_name(enum_name_in);
        auto eit = enum_types.find(enum_name);
        if (eit == enum_types.end()) return nullptr;
        const EnumInfo& e = eit->second;
        const EnumVariantInfo* v = find_variant(e, vname);
        if (!v) throw std::runtime_error("enum '" + enum_name + "' has no variant '" + vname + "'");
        if (args.size() != v->field_types.size())
            throw std::runtime_error("variant '" + enum_name + "." + vname + "' takes " +
                std::to_string(v->field_types.size()) + " argument(s), got " +
                std::to_string(args.size()));

        // Evaluate arguments BEFORE creating the alloca's stores so a
        // nested construction (Result.Ok(Option.Some(3))) has finished
        // building its own alloca first.
        std::vector<Value*> vals;
        for (size_t i = 0; i < args.size(); i++) {
            Value* av = gen_expr(*args[i]);
            if (!is_fresh_value_expr(*args[i]))
                av = deep_clone_value(av, v->field_types[i]);
            else
                mark_temp_transferred_node(args[i].get());
            vals.push_back(av);
        }

        Value* slot_mem = entry_alloca(e.type, enum_name + "_" + vname);
        // Zero the whole value first so unused payload words are
        // deterministic (matters for any future by-value equality/hash).
        B.CreateStore(Constant::getNullValue(e.type), slot_mem);
        B.CreateStore(B.getInt32(v->tag), B.CreateStructGEP(e.type, slot_mem, 0));
        Value* payload = B.CreateStructGEP(e.type, slot_mem, 1);
        Type* arr_ty = e.type->getElementType(1);
        for (size_t i = 0; i < vals.size(); i++) {
            store_field(payload, arr_ty, v->field_off[i], v->field_types[i], vals[i]);
        }
        return slot_mem;
    }

    // `a && b` / `a || b` with real short-circuit evaluation: the right
    // operand is lowered into its OWN block that only runs when the left one
    // does not already decide the result. Previously both operands were
    // evaluated up front and then and/or-ed, so `flag && risky()` ran
    // risky() (and its side effects, or a `?` early return) even when flag
    // was false.
    Value* gen_short_circuit(const ASTNode& n, bool is_and) {
        auto to_i1 = [&](Value* v) -> Value* {
            if (v->getType()->isIntegerTy(1)) return v;
            if (v->getType()->isDoubleTy())   return B.CreateFCmpUNE(v, ConstantFP::get(v->getType(), 0.0));
            return B.CreateICmpNE(v, Constant::getNullValue(v->getType()));
        };
        Value* L = to_i1(gen_expr(*n.children[0]));
        Function* fn = B.GetInsertBlock()->getParent();
        BasicBlock* lhs_bb = B.GetInsertBlock();
        BasicBlock* rhs_bb = BasicBlock::Create(ctx, is_and ? "and_rhs" : "or_rhs", fn);
        BasicBlock* end_bb = BasicBlock::Create(ctx, is_and ? "and_end" : "or_end", fn);
        if (is_and) B.CreateCondBr(L, rhs_bb, end_bb);
        else        B.CreateCondBr(L, end_bb, rhs_bb);
        B.SetInsertPoint(rhs_bb);
        push_temp_scope();
        Value* R = to_i1(gen_expr(*n.children[1]));
        pop_temp_scope();
        // The right operand can itself create blocks (a nested `&&`, or a
        // `?`), so the phi's incoming edge is the block we END in.
        BasicBlock* rhs_end = B.GetInsertBlock();
        B.CreateBr(end_bb);
        B.SetInsertPoint(end_bb);
        PHINode* phi = B.CreatePHI(B.getInt1Ty(), 2, is_and ? "and_res" : "or_res");
        phi->addIncoming(B.getInt1(is_and ? 0 : 1), lhs_bb);
        phi->addIncoming(R, rhs_end);
        return phi;
    }

    // ── `?` (error propagation) ───────────────────────────────
    // Shape of an enum for `?`: 1 = Result-like (Ok(T) + Err(E)),
    // 2 = Option-like (Some(T) + fieldless None), 0 = neither. Decided by
    // variant shape, not the enum's name — the same rule the analyzer and
    // the C++ backend use, so all three agree on what `?` accepts.
    int try_kind(const EnumInfo& e) {
        const EnumVariantInfo *ok = nullptr, *err = nullptr, *some = nullptr, *none = nullptr;
        for (auto& v : e.variants) {
            if (v.name == "Ok")   ok   = &v;
            if (v.name == "Err")  err  = &v;
            if (v.name == "Some") some = &v;
            if (v.name == "None") none = &v;
        }
        if (ok && err && ok->field_types.size() == 1 && err->field_types.size() == 1) return 1;
        if (some && none && some->field_types.size() == 1 && none->field_types.empty()) return 2;
        return 0;
    }
    // "enum.Result__int__str" (an LLVM struct type) -> "Result__int__str"; "" if not an enum.
    std::string enum_name_of_type(Type* t) {
        if (auto* st = dyn_cast_or_null<StructType>(t)) {
            if (st->hasName()) {
                llvm::StringRef sn = st->getName();
                if (sn.starts_with("enum.")) return sn.substr(5).str();
            }
        }
        return std::string();
    }
    // Source type string of what `expr?` evaluates to (the Ok/Some payload
    // type), or "" when it cannot be determined statically. Needed so
    // `atom x = f()?` gets a slot of the right type BEFORE the initializer
    // is lowered: an unannotated atom otherwise defaults to i64, which
    // would silently reinterpret a str pointer or an enum as an integer.
    std::string propagate_ok_type(const ASTNode& prop) {
        if (prop.children.empty() || !prop.children[0]) return std::string();
        const ASTNode& op = *prop.children[0];
        std::string ename;
        if (op.kind == NodeKind::CallExpr && !op.children.empty() && op.children[0] &&
            op.children[0]->kind == NodeKind::Identifier) {
            if (Function* callee = lookup_fn(op.children[0]->value))
                ename = enum_name_of_type(callee->getReturnType());
        } else if (op.kind == NodeKind::Identifier) {
            ename = enum_name_of_type(lookup_type(op.value));
        } else if (op.kind == NodeKind::PropagateExpr) {
            std::string inner = propagate_ok_type(op);
            if (enum_types.count(inner)) ename = inner;
        }
        auto eit = enum_types.find(ename);
        if (eit == enum_types.end()) return std::string();
        for (auto& v : eit->second.variants)
            if ((v.name == "Ok" || v.name == "Some") && v.field_types.size() == 1)
                return v.field_types[0];
        return std::string();
    }

    // `expr?`: evaluate expr (a Result-like or Option-like enum); if it is
    // the failure variant, RETURN the failure from the enclosing pulse right
    // away (rebuilt in that pulse's own return type, error payload carried
    // through unchanged); otherwise the value is the success payload.
    // Previously this fell through to gen_expr's default and yielded a
    // constant 0: `?` compiled, linked, ran, never propagated anything, and
    // handed back garbage for every success too.
    Value* gen_propagate(const ASTNode& n) {
        if (n.children.empty() || !n.children[0])
            throw std::runtime_error("`?` has no operand");
        Value* opv = gen_expr(*n.children[0]);
        if (!opv->getType()->isStructTy())
            throw std::runtime_error("`?` operand must be a call or a variable holding a Result/Option "
                                     "(got a value that is not an enum)");
        std::string oname = enum_name_of_type(opv->getType());
        auto oit = enum_types.find(oname);
        if (oit == enum_types.end())
            throw std::runtime_error("`?` operand is not a Result or Option (an enum with Ok/Err or Some/None)");
        const EnumInfo& oe = oit->second;

        Function* fn = B.GetInsertBlock()->getParent();
        std::string rname = enum_name_of_type(fn->getReturnType());
        auto rit = enum_types.find(rname);
        if (rit == enum_types.end())
            throw std::runtime_error("`?` used in `" + fn->getName().str() +
                                     "`, which does not return a Result or Option");
        const EnumInfo& re = rit->second;

        int ok_kind = try_kind(oe), rk = try_kind(re);
        if (ok_kind == 0)
            throw std::runtime_error("`?` operand type '" + oname + "' is not a Result or Option");
        if (rk == 0)
            throw std::runtime_error("`?` used in `" + fn->getName().str() + "`, whose return type '" +
                                     rname + "' is not a Result or Option");
        if (ok_kind != rk)
            throw std::runtime_error("`?` cannot convert between Result and Option: operand is '" + oname +
                                     "' but `" + fn->getName().str() + "` returns '" + rname + "'");

        const char* fail_name    = rk == 1 ? "Err" : "None";
        const char* success_name = rk == 1 ? "Ok"  : "Some";
        const EnumVariantInfo* o_fail = find_variant(oe, fail_name);
        const EnumVariantInfo* r_fail = find_variant(re, fail_name);
        const EnumVariantInfo* o_succ = find_variant(oe, success_name);
        if (rk == 1 && o_fail->field_types[0] != r_fail->field_types[0])
            throw std::runtime_error("`?` cannot convert the error type: operand's error type is '" +
                                     o_fail->field_types[0] + "' but `" + fn->getName().str() +
                                     "` returns error type '" + r_fail->field_types[0] + "'");

        // The operand's value in memory, so its tag and payload can be read.
        Value* slot = entry_alloca(oe.type, "q_operand");
        B.CreateStore(opv, slot);
        Value* tag = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(oe.type, slot, 0), "q_tag");
        Value* is_fail = B.CreateICmpEQ(tag, B.getInt32(o_fail->tag), "q_is_fail");
        BasicBlock* fail_bb = BasicBlock::Create(ctx, "q_fail", fn);
        BasicBlock* ok_bb   = BasicBlock::Create(ctx, "q_ok",   fn);
        B.CreateCondBr(is_fail, fail_bb, ok_bb);

        // Failure: build the failure value in the FUNCTION's return type and return it.
        B.SetInsertPoint(fail_bb);
        Value* rslot = entry_alloca(re.type, "q_ret");
        B.CreateStore(Constant::getNullValue(re.type), rslot);
        B.CreateStore(B.getInt32(r_fail->tag), B.CreateStructGEP(re.type, rslot, 0));
        if (rk == 1) {
            Value* op_payload  = B.CreateStructGEP(oe.type, slot, 1);
            Value* ret_payload = B.CreateStructGEP(re.type, rslot, 1);
            Value* err_val = load_field(op_payload, oe.type->getElementType(1),
                                        o_fail->field_off[0], o_fail->field_types[0]);
            // Clone/retain the error payload: it may live inside an
            // owned local that the releases below destroy.
            if (type_needs_deep_clone(o_fail->field_types[0]))
                err_val = deep_clone_value(err_val, o_fail->field_types[0]);
            store_field(ret_payload, re.type->getElementType(1),
                        r_fail->field_off[0], r_fail->field_types[0], err_val);
        }
        emit_copy_outs();   // a `mut_ref` forge param mutated before `?` must reach the caller
        emit_owned_releases();
        emit_capsule_exits(0);
        B.CreateRet(B.CreateLoad(re.type, rslot, "q_ret_val"));

        // Success: the payload is the value of the whole `?` expression.
        B.SetInsertPoint(ok_bb);
        Value* payload = B.CreateStructGEP(oe.type, slot, 1);
        return load_field(payload, oe.type->getElementType(1), o_succ->field_off[0], o_succ->field_types[0]);
    }

    // Make a C-string pointer for a literal
    Value* make_cstr(const std::string& s) {
        Constant* c = ConstantDataArray::getString(ctx, s, true);
        auto* gv = new GlobalVariable(M, c->getType(), true,
                    GlobalValue::PrivateLinkage, c, ".cstr");
        gv->setUnnamedAddr(GlobalValue::UnnamedAddr::Global);
        return B.CreateConstGEP2_32(c->getType(), gv, 0, 0);
    }

    // ── Statement codegen ─────────────────────────────────────
    void gen_stmt(const ASTNode& n, Function* fn) {
        push_temp_scope();
        gen_stmt_inner(n, fn);
        pop_temp_scope();
    }
    void gen_stmt_inner(const ASTNode& n, Function* fn) {
        if (!B.GetInsertBlock()) return;
        if (xp_has_terminator(B.GetInsertBlock())) {
            // After a return, skip (dead code)
            if (n.kind == NodeKind::ReturnStmt) return;
        }

        switch (n.kind) {
            // ── Variable declarations ──────────────────────────
            case NodeKind::AtomDecl:
            case NodeKind::ShadowDecl:
            case NodeKind::ConstDecl: {
                // xp_type("") defaults to i64 (see its own comment —
                // empty-string is checked before the forge_types
                // fallback, so it can never resolve to a struct type
                // on its own). For `atom r = spawn Result {...}` with
                // no explicit annotation (n.extra empty — the common
                // case; only `atom r: Result = ...` populates it),
                // that meant `r` was always allocated as a plain i64
                // regardless of what it was actually initialized
                // with — a real bug caught by running the golden
                // suite against real generated output: `store ptr
                // %Result_spawn, ptr %r` into an i64-typed alloca,
                // then reading that raw pointer bit-pattern back as
                // if it were a field value, explained the
                // garbage-looking large integers `f"val={r.val}"`
                // printed. Mirrors the identical fallback the AST/XIL
                // transpiler backends already use for this same
                // no-annotation case: when there's no explicit type
                // string, fall back to a SpawnExpr initializer's own
                // type before defaulting.
                std::string type_str = n.extra;
                if (type_str.empty() && !n.children.empty() && n.children[0]) {
                    // Direct enum construction: `atom c = Color.Green` (bare
                    // MemberExpr) or `atom o = Option__int.Some(1)` (a call
                    // whose callee is that MemberExpr).
                    {
                        const ASTNode* me = nullptr;
                        if (n.children[0]->kind == NodeKind::MemberExpr) me = n.children[0].get();
                        else if (n.children[0]->kind == NodeKind::CallExpr && !n.children[0]->children.empty() &&
                                 n.children[0]->children[0] &&
                                 n.children[0]->children[0]->kind == NodeKind::MemberExpr)
                            me = n.children[0]->children[0].get();
                        if (me && !me->children.empty() && me->children[0] &&
                            me->children[0]->kind == NodeKind::Identifier &&
                            enum_types.count(me->children[0]->value) && !lookup(me->children[0]->value))
                            type_str = me->children[0]->value;
                    }
                    if (!type_str.empty()) {
                        // resolved above; skip the forge/call inference below
                    } else if (n.children[0]->kind == NodeKind::SpawnExpr) {
                        type_str = n.children[0]->value;
                    } else if (n.children[0]->kind == NodeKind::CallExpr &&
                               !n.children[0]->children.empty() &&
                               n.children[0]->children[0] &&
                               n.children[0]->children[0]->kind == NodeKind::Identifier) {
                        // `shadow t1 = make_todo(...)` — no explicit
                        // annotation, and the initializer isn't a
                        // direct SpawnExpr but a call to a function
                        // that itself returns a struct. Without this,
                        // `t1` still fell back to a plain i64 alloca
                        // even after the SpawnExpr case above was
                        // fixed — a real bug caught by running the
                        // golden suite: the return-type verifier error
                        // was gone (function correctly returns
                        // %forge.TodoItem by value now), but the
                        // caller still declared `t1` as i64 and
                        // `store %forge.TodoItem %1, ptr %t1` into
                        // that i64 slot corrupted the stack, causing a
                        // segfault a few instructions later rather
                        // than a clean verifier error. Resolve the
                        // callee's real LLVM return type directly from
                        // the Module (functions are pre-declared
                        // before any body is generated, so this lookup
                        // always finds a real function here), then
                        // recover its forge name the same way the
                        // MemberExpr fix above does (StructType::
                        // getName()'s "forge." prefix), since
                        // forge_types/xp_type key by that name string,
                        // not by an LLVM Type* directly.
                        if (auto* callee = M.getFunction(n.children[0]->children[0]->value)) {
                            if (auto* st = dyn_cast<StructType>(callee->getReturnType())) {
                                llvm::StringRef sn = st->getName();
                                if (sn.starts_with("forge.")) type_str = sn.substr(6).str();
                                else if (sn.starts_with("enum.")) type_str = sn.substr(5).str();
                            }
                        }
                    } else if (Function* mf = method_callee_of(*n.children[0])) {
                        // `atom c = obj.method(...)`: the variable has the forge/
                        // enum type that METHOD returns, exactly as for a plain
                        // function call above. Without this `c` fell back to a
                        // bare i64 slot and a later `c.get()` could not be
                        // resolved as a method at all.
                        if (auto* st = dyn_cast<StructType>(mf->getReturnType())) {
                            llvm::StringRef sn = st->getName();
                            if (sn.starts_with("forge.")) type_str = sn.substr(6).str();
                            else if (sn.starts_with("enum.")) type_str = sn.substr(5).str();
                        }
                    }
                }
                // `atom x = f()?` — the slot type is the Ok/Some payload type.
                if (type_str.empty() && !n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::PropagateExpr) {
                    type_str = propagate_ok_type(*n.children[0]);
                }
                if (type_str.empty() && !n.children.empty() && n.children[0]) {
                    std::string ss = static_src_of(*n.children[0]);
                    if (needs_src(ss)) type_str = ss;
                }
                Type* ty = xp_type(type_str);
                // No annotation and no struct/enum recovered above: if the
                // initializer is a call, the callee's ACTUAL LLVM return
                // type is the variable's type. Without this, an
                // unannotated `atom s = f(...)` where f returns str /
                // float / bool fell back to the default i64 slot, the
                // returned value was stored into it, and `beam` then
                // printed a string POINTER as an integer (e.g.
                // s=94012137702048 instead of s=hello). The bug is not
                // generics-specific: a plain non-generic
                // `pulse f(x: str) -> str` hit it too. Struct/enum
                // returns are already handled through type_str above, so
                // only override when that produced nothing.
                if (type_str.empty() && !n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::CallExpr &&
                    !n.children[0]->children.empty() && n.children[0]->children[0] &&
                    n.children[0]->children[0]->kind == NodeKind::Identifier) {
                    if (Function* callee = lookup_fn(n.children[0]->children[0]->value)) {
                        Type* rt = callee->getReturnType();
                        if (rt && !rt->isVoidTy()) ty = rt;
                    }
                }
                // Same for a scalar/str/float returned by a METHOD call:
                // `atom s = obj.name()` must be a str slot, not the i64 default.
                if (type_str.empty() && !n.children.empty() && n.children[0]) {
                    if (Function* mf = method_callee_of(*n.children[0])) {
                        Type* rt = mf->getReturnType();
                        if (rt && !rt->isVoidTy()) ty = rt;
                    }
                }
                // An unannotated atom initialised by an expression that is
                // boolean by construction (`true`, `a > b`, `x && y`, `!x`)
                // is a bool. It fell back to the i64 default, so `beam`
                // printed 1/0 where the other backends print true/false.
                if (type_str.empty() && !n.children.empty() && n.children[0]) {
                    const ASTNode& ini = *n.children[0];
                    bool boolean = ini.kind == NodeKind::BoolLit;
                    if (ini.kind == NodeKind::BinaryOp) {
                        const std::string& bo = ini.value;
                        boolean = bo=="&&"||bo=="||"||bo=="and"||bo=="or"||bo=="=="||bo=="!="||
                                  bo=="<"||bo=="<="||bo==">"||bo==">=";
                    }
                    if (ini.kind == NodeKind::UnaryOp && (ini.value == "!" || ini.value == "not")) boolean = true;
                    if (boolean) ty = B.getInt1Ty();
                    // Likewise a string or float literal: `atom needle = "a"` was
                    // given the i64 default, so passing it to a pulse taking a
                    // str failed IR verification ("Call parameter type does not
                    // match function signature"), and a float literal was
                    // truncated through an integer slot.
                    if (ini.kind == NodeKind::StringLit || ini.kind == NodeKind::FStringLit)
                        ty = xp_type("str");
                    else if (ini.kind == NodeKind::FloatLit)
                        ty = B.getDoubleTy();
                }
                // Last resort before the i64 default: the initializer's own type.
                if (n.extra.empty() && type_str.empty() && ty->isIntegerTy(64) &&
                    !n.children.empty() && n.children[0]) {
                    if (Type* st = static_type_of(*n.children[0])) {
                        if (st != ty && !st->isVoidTy()) ty = st;
                    }
                }
                Value* alloca = entry_alloca(ty, n.value);
                std::string src;
                {
                    // Remember the SOURCE type where it carries information
                    // the LLVM type erases (Vec<T>'s element type).
                    src = n.extra;
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::SpawnExpr)
                        src = n.children[0]->value;
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::PropagateExpr)
                        src = propagate_ok_type(*n.children[0]);
                    // `atom parts = split(s, ",")`: the source type is the callee's
                    // declared return type. Without it a later `parts.get(i)` /
                    // `parts.len()` could not be recognised as a Vec method and
                    // failed ("method call ... not supported"), so every library
                    // function returning a Vec forced callers to annotate.
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::CallExpr &&
                        !n.children[0]->children.empty() && n.children[0]->children[0] &&
                        n.children[0]->children[0]->kind == NodeKind::Identifier) {
                        if (Function* cf = lookup_fn(n.children[0]->children[0]->value)) {
                            auto it = fn_ret_src_.find(cf->getName().str());
                            if (it != fn_ret_src_.end()) src = it->second;
                        }
                    }
                    // `atom m2 = m`: a plain variable copy keeps the
                    // source variable's container type.
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::Identifier)
                        src = lookup_src(n.children[0]->value);
                    // `atom ks = m.keys()`: a collection method call whose
                    // result is itself a container (a Vec snapshot of a
                    // Map/Set). Without this the binding had no source
                    // type and a later `ks.get(i)` was not recognised as
                    // a Vec method — the same failure the fn_ret_src_
                    // case above fixed for plain calls.
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::CallExpr &&
                        !n.children[0]->children.empty() && n.children[0]->children[0] &&
                        n.children[0]->children[0]->kind == NodeKind::MemberExpr &&
                        !n.children[0]->children[0]->children.empty() &&
                        n.children[0]->children[0]->children[0]) {
                        const ASTNode& mc = *n.children[0]->children[0];
                        src = coll_method_result_src(
                            static_src_of(*mc.children[0]), mc.value);
                    }
                    // `atom ps = bag.items`: a forge-field read keeps
                    // the field's declared container type, like the
                    // plain-variable copy above.
                    if (src.empty() && !n.children.empty() && n.children[0] &&
                        n.children[0]->kind == NodeKind::MemberExpr)
                        src = static_src_of(*n.children[0]);
                    if (src.empty() && !n.children.empty() && n.children[0])
                        src = static_src_of(*n.children[0]);
                }
                // Initializer BEFORE defining the new binding, so a
                // lambda capturing an outer same-name variable (or
                // `shadow n = n + 1`) reads the outer binding.
                Value* init = nullptr;
                if (!n.children.empty() && n.children[0])
                    init = gen_expr(*n.children[0]);
                def_var(n.value, alloca, ty);
                if (needs_src(src)) def_var_src(n.value, src);
                {
                    std::string bt = xphage::fntype::strip_qualifiers(
                        src.empty() ? type_str : src);
                    if (bt.empty() && ty == xpstr_ptr_ty()) bt = "str";
                    bool aliasing = n.extra.compare(0,4,"ref ")==0 ||
                                    n.extra.compare(0,8,"mut_ref ")==0;
                    if (!aliasing) ensure_owned(alloca, ty, bt);
                    if (init) {
                        init = coerce_value(init, ty);
                        bool fresh = !n.children.empty() && n.children[0] &&
                                     is_fresh_value_expr(*n.children[0]);
                        if (!aliasing && fresh)
                            mark_temp_transferred_node(n.children[0].get());
                        if (!aliasing && !fresh) init = deep_clone_value(init, bt);
                        if (!aliasing) release_owned_slot(alloca);
                        B.CreateStore(coerce_value(init, ty), alloca);
                    } else {
                        release_owned_slot(alloca);
                        B.CreateStore(Constant::getNullValue(ty), alloca);
                    }
                }
                break;
            }

            case NodeKind::TupleDestructure: {
                if (n.children.size() < 2) break;
                const ASTNode& ini = *n.children.back();
                std::string tsrc = static_src_of(ini);
                auto elems = tuple_elem_types(tsrc);
                Value* v = gen_expr(ini);
                Type* tty = static_type_of(ini);
                if (!tty) tty = v->getType();
                v = coerce_value(v, tty);
                for (size_t i = 0; i + 1 < n.children.size(); i++) {
                    std::string bname = n.children[i]->value;
                    std::string et = i < elems.size() ? elems[i] : "";
                    Type* ety = et.empty() ? B.getInt64Ty() : xp_type(et);
                    Value* ev = (tty->isStructTy() && i < tty->getStructNumElements())
                        ? B.CreateExtractValue(v, {(unsigned)i})
                        : (Value*)B.getInt64(0);
                    ev = deep_clone_value(coerce_value(ev, ety), et);
                    Value* slot = entry_alloca(ety, bname);
                    ensure_owned(slot, ety, et);
                    release_owned_slot(slot);
                    B.CreateStore(coerce_value(ev, ety), slot);
                    def_var(bname, slot, ety);
                    if (needs_src(et)) def_var_src(bname, et);
                }
                break;
            }

            case NodeKind::FluxDecl: {
                Type* ty = xp_type(n.extra);
                Value* alloca = entry_alloca(ty, n.value + "_flux");
                Value* init = nullptr;
                if (!n.children.empty() && n.children[0])
                    init = gen_expr(*n.children[0]);
                def_var(n.value, alloca, ty);
                if (needs_src(n.extra)) def_var_src(n.value, n.extra);
                if (init) B.CreateStore(coerce_value(
                    deep_clone_value(coerce_value(init, ty), n.extra), ty), alloca);
                else B.CreateStore(Constant::getNullValue(ty), alloca);
                break;
            }

            // ── beam ──────────────────────────────────────────
            case NodeKind::BeamStmt: {
                if (n.children.empty()) {
                    B.CreateCall(xprt("xprt_beam_newline",B.getVoidTy(),{}));
                    break;
                }
                if (is_fn_src(static_src_of(*n.children[0])))
                    throw std::runtime_error("beam of a closure is not supported "
                                             "(sema XP2067) in the LLVM backend");
                Value* v = gen_expr(*n.children[0]);
                if (v->getType()->isStructTy())
                    throw std::runtime_error("beam of a closure/composite value is not supported "
                                             "(sema XP2067) in the LLVM backend");
                if (attr_ty(*n.children[0]) == "char" && v->getType()->isIntegerTy(32)) {
                    B.CreateCall(xprt("xprt_beam_char", B.getVoidTy(), {B.getInt32Ty()}), {v});
                    break;
                }
                bool is_uns = false;
                v = widen_for_show(v, attr_ty(*n.children[0]), is_uns);
                Type*  t = v->getType();
                if (t == B.getInt64Ty() && is_uns)
                    B.CreateCall(xprt("xprt_beam_uint", B.getVoidTy(), {B.getInt64Ty()}), {v});
                else if (t == B.getInt64Ty())    B.CreateCall(xprt_beam_int(),   {v});
                else if (t == B.getDoubleTy()) B.CreateCall(xprt_beam_float(),{v});
                else if (t == B.getInt1Ty())   B.CreateCall(xprt_beam_bool(), {B.CreateZExt(v,B.getInt32Ty())});
                else B.CreateCall(xprt_beam_str(), {v}); // XpStr*
                break;
            }

            // ── bypass ────────────────────────────────────────
            case NodeKind::BypassStmt: {
                if (n.children.empty()) break;
                Value* v = gen_expr(*n.children[0]);
                FunctionCallee bp = xprt("xprt_bypass", B.getVoidTy(), {opaque_ptr()});
                // If v is XpStr*, get cstr first
                if (v->getType() == xpstr_ptr_ty()) {
                    FunctionCallee cstr_fn = xprt("xprt_str_cstr", opaque_ptr(),{xpstr_ptr_ty()});
                    v = B.CreateCall(cstr_fn, {v});
                }
                B.CreateCall(bp, {v});
                break;
            }

            // ── chronos ───────────────────────────────────────
            case NodeKind::ChronosStmt: {
                FunctionCallee cf = xprt("xprt_chronos", B.getVoidTy(), {B.getInt64Ty()});
                Value* ms = n.children.empty() ? B.getInt64(0) : gen_expr(*n.children[0]);
                if (!ms->getType()->isIntegerTy(64))
                    ms = B.CreateFPToSI(ms, B.getInt64Ty());
                B.CreateCall(cf, {ms});
                break;
            }

            // ── scan ─────────────────────────────────────────
            case NodeKind::ScanStmt: {
                Value* ptr = lookup(n.value);
                if (!ptr) break;
                Type*  ty  = lookup_type(n.value);
                Value* v;
                if (ty == B.getInt64Ty())
                    v = B.CreateCall(xprt("xprt_scan_int",B.getInt64Ty(),{}));
                else if (ty == B.getDoubleTy())
                    v = B.CreateCall(xprt("xprt_scan_float",B.getDoubleTy(),{}));
                else {
                    v = B.CreateCall(xprt("xprt_scan_str",xpstr_ptr_ty(),{}));
                    v = deep_clone_value(v, "str");  // fresh refcount-0 str
                }
                release_owned_slot(ptr);
                B.CreateStore(v, ptr);
                break;
            }

            // ── return ────────────────────────────────────────
            case NodeKind::ReturnStmt: {
                if (n.children.empty()) {
                    // Bare `return`: allowed everywhere, one meaning
                    // on every backend — main exits 0, a void pulse
                    // just returns, a value pulse returns the type's
                    // default. CreateRetVoid() unconditionally was
                    // wrong here: main returns i32 and a pulse with
                    // no declared return type returns i64 in this
                    // backend (xp_type("")), so `ret void` in either
                    // was a verifier error and the exit status was
                    // whatever garbage the caller read.
                    emit_copy_outs();
                    emit_owned_releases();
                    emit_capsule_exits(0);
                    Type* rt = fn->getReturnType();
                    if (rt->isVoidTy()) B.CreateRetVoid();
                    else B.CreateRet(Constant::getNullValue(rt));
                } else {
                    Value* v = gen_expr(*n.children[0]);
                    Type*  rt = fn->getReturnType();
                    // Same ptr-vs-struct-value mismatch as AtomDecl's
                    // own fix above, for the identical reason: a
                    // SpawnExpr's gen_expr returns a ptr (the address
                    // of a freshly-populated struct alloca), so
                    // `return spawn TodoItem {...}` from a function
                    // declared `-> TodoItem` produced a genuine LLVM
                    // verifier error ("Function return type does not
                    // match operand type of return inst! ret ptr
                    // %TodoItem_spawn") on every real struct-returning
                    // function — caught by running the golden suite
                    // against real generated output.
                    if (rt->isStructTy() && v->getType()->isPointerTy()) {
                        v = B.CreateLoad(rt, v);
                    } else if (v->getType() != rt) {
                        // Width conversions between numeric types.
                        // The case that matters most: `pulse main()
                        // -> int { return 7 }` — main's LLVM type is
                        // i32 (the C entry point) while an XPhage
                        // int expression is i64, so this emitted
                        // `ret i64 7` in an i32 function: a verifier
                        // error printed on every run, with the exit
                        // code correct only by ABI accident. The
                        // same applies to `-> i32`/`-> char` pulses
                        // returning an int expression, `-> float`
                        // returning an f32, and so on.
                        Type* vt = v->getType();
                        if (rt->isFloatingPointTy() && vt->isIntegerTy())
                            v = B.CreateSIToFP(v, rt);
                        else if (rt->isIntegerTy() && vt->isFloatingPointTy())
                            v = B.CreateFPToSI(v, rt);
                        else if (rt->isIntegerTy(1) && vt->isIntegerTy())
                            v = B.CreateICmpNE(v, ConstantInt::get(vt, 0));
                        else if (rt->isIntegerTy() && vt->isIntegerTy(1))
                            v = B.CreateZExt(v, rt);
                        else if (rt->isIntegerTy() && vt->isIntegerTy()) {
                            unsigned rw = rt->getIntegerBitWidth();
                            unsigned vw = vt->getIntegerBitWidth();
                            v = (vw > rw) ? B.CreateTrunc(v, rt)
                                          : B.CreateSExt(v, rt);
                        } else if (rt->isFloatingPointTy() &&
                                   vt->isFloatingPointTy()) {
                            v = (vt->getPrimitiveSizeInBits() >
                                 rt->getPrimitiveSizeInBits())
                                    ? B.CreateFPTrunc(v, rt)
                                    : B.CreateFPExt(v, rt);
                        }
                    }
                    {
                        auto rit = fn_ret_src_.find(fn->getName().str());
                        bool fresh = is_fresh_value_expr(*n.children[0]);
                        if (fresh)
                            mark_temp_transferred_node(n.children[0].get());
                        // Returning an owned local directly transfers
                        // it: null the slot so frame-exit releases
                        // destroy everything except the result.
                        bool transferred = false;
                        if (n.children[0]->kind == NodeKind::Identifier) {
                            Value* slot = lookup(n.children[0]->value);
                            if (slot && is_owned_slot(slot) &&
                                !self_forge_.count(n.children[0]->value)) {
                                for (auto& o : cur_owned_)
                                    if (o.slot == slot)
                                        B.CreateStore(Constant::getNullValue(o.ty), o.slot);
                                transferred = true;
                            }
                        }
                        if (!fresh && !transferred &&
                            rit != fn_ret_src_.end() && !rit->second.empty())
                            v = deep_clone_value(coerce_value(v, rt), rit->second);
                        v = coerce_value(v, rt);
                    }
                    emit_copy_outs();
                    emit_owned_releases();
                    emit_capsule_exits(0);
                    B.CreateRet(v);
                }
                break;
            }

            case NodeKind::BreakStmt:
                if (!loop_stack.empty()) {
                    emit_capsule_exits(loop_stack.back().capsule_depth);
                    B.CreateBr(loop_stack.back().end);
                }
                break;

            case NodeKind::ContinueStmt:
                if (!loop_stack.empty()) {
                    emit_capsule_exits(loop_stack.back().capsule_depth);
                    B.CreateBr(loop_stack.back().cond);
                }
                break;

            // ── if / elif / else ──────────────────────────────
            case NodeKind::IfStmt: {
                if (n.children.size() < 2) break;
                gen_if(n, fn);
                break;
            }

            // ── while ─────────────────────────────────────────
            case NodeKind::WhileStmt: {
                if (n.children.size() < 2) break;
                gen_while(n, fn);
                break;
            }

            // ── for i in start..end ───────────────────────────
            case NodeKind::ForStmt: {
                if (n.children.size() < 2) break;
                gen_for(n, fn);
                break;
            }

            // ── probe / diverge ───────────────────────────────
            case NodeKind::ProbeStmt: {
                if (n.children.empty()) break;
                gen_probe(n, fn);
                break;
            }

            // ── emit ──────────────────────────────────────────
            case NodeKind::EmitStmt: {
                FunctionCallee emit_fn = xprt("xprt_emit", B.getVoidTy(),
                    {opaque_ptr(), opaque_ptr()});
                Value* ev  = make_cstr(n.value);
                Value* dat = make_cstr("");
                B.CreateCall(emit_fn, {ev, dat});
                break;
            }

            // ── absorb ────────────────────────────────────────
            case NodeKind::AbsorbStmt: {
                // Create a handler function for this absorb block
                std::string hname = "xp_absorb_" + sanitize_id(n.value) + "_" +
                                    std::to_string(reinterpret_cast<uintptr_t>(&n));
                FunctionType* hft = FunctionType::get(
                    B.getVoidTy(), {opaque_ptr(), opaque_ptr()}, false);
                Function* hfn = Function::Create(hft,
                    Function::InternalLinkage, hname, M);
                BasicBlock* hentry = BasicBlock::Create(ctx, "entry", hfn);
                // IRBuilder<> is non-copyable in real LLVM (its copy
                // constructor is explicitly deleted — caught the
                // moment this file was first compiled against real
                // LLVM headers, since the stub build this codebase
                // has always used until now never exercised this
                // path at all). saveIP()/restoreIP() are exactly what
                // this pattern is for: capture the outer builder's
                // insertion point, switch into the new handler
                // function, then restore it — no need to (and no way
                // to) copy the builder itself.
                IRBuilderBase::InsertPoint saved = B.saveIP();
                B.SetInsertPoint(hentry);
                auto saved_scopes = scopes;
                auto saved_self = self_forge_;
                auto saved_loops = loop_stack;
                int saved_capsule_depth = capsule_depth_;
                auto saved_capsule_owned = capsule_owned_;
                capsule_depth_ = 0;
                capsule_owned_.clear();
                scopes = {saved_scopes.empty() ? Scope() : saved_scopes[0]};
                self_forge_.clear();
                loop_stack.clear();
                push_scope();
                // The handler is a separate function: the enclosing
                // pulse's by-reference copy-outs must not be emitted
                // for a `return` inside the handler body.
                std::vector<CopyOut> outer_copyouts = std::move(cur_copyouts_);
                cur_copyouts_.clear();
                auto outer_owned = cur_owned_;
                bool outer_owned_active = owned_active_;
                auto outer_temps = temp_scopes_;
                temp_scopes_.clear();
                cur_owned_.clear(); owned_active_ = true;
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], hfn);
                if (!xp_has_terminator(B.GetInsertBlock())) {
                    emit_owned_releases();
                    B.CreateRetVoid();
                }
                cur_owned_ = outer_owned;
                owned_active_ = outer_owned_active;
                temp_scopes_ = outer_temps;
                cur_copyouts_ = std::move(outer_copyouts);
                pop_scope();
                scopes = saved_scopes;
                self_forge_ = saved_self;
                loop_stack = saved_loops;
                capsule_depth_ = saved_capsule_depth;
                capsule_owned_ = saved_capsule_owned;
                B.restoreIP(saved); // restore builder

                // Register handler at startup
                FunctionCallee absorb_fn = xprt("xprt_absorb", B.getVoidTy(),
                    {opaque_ptr(), opaque_ptr()});
                Value* ev = make_cstr(n.value);
                B.CreateCall(absorb_fn, {ev, hfn});
                break;
            }

            // ── vortex (try/catch) ────────────────────────────
            case NodeKind::VortexStmt: {
                if (n.children.size() > 1 && n.children[1])
                    throw std::runtime_error("vortex with a catch block is not supported "
                        "by the LLVM backend yet; use --backend=transpiler or --backend=xil");
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], fn);
                break;
            }

            // ── quantum (thread) ─────────────────────────────
            case NodeKind::QuantumStmt: {
                // Simplified: emit block inline (thread spawn needs xprt_thread_spawn)
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], fn);
                break;
            }

            // ── Expression statement ──────────────────────────
            case NodeKind::ExprStmt: {
                if (!n.children.empty() && n.children[0])
                    gen_expr(*n.children[0]);
                break;
            }

            case NodeKind::Block:
                gen_block(n, fn);
                break;

            case NodeKind::UnsafeBlock:
                // Transparent trust-boundary marker (Lysogen
                // Phase 4 zone analysis judges where it may
                // appear); codegen is the inner block, matching
                // transpiler/XIL/Lysogen.
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], fn);
                break;

            case NodeKind::CapsuleBlock: {
                B.CreateCall(xprt("xprt_capsule_enter", B.getVoidTy(), {}));
                capsule_depth_++;
                std::unordered_set<Value*> pre;
                for (auto& o : cur_owned_) pre.insert(o.slot);
                capsule_owned_.push_back(std::move(pre));
                if (!n.children.empty() && n.children[0])
                    gen_block(*n.children[0], fn);
                capsule_depth_--;
                if (!xp_has_terminator(B.GetInsertBlock()))
                    emit_capsule_exit_one();
                else if (!capsule_owned_.empty())
                    capsule_owned_.pop_back();
                break;
            }

            default:
                throw std::runtime_error("statement kind " +
                    std::to_string((int)n.kind) +
                    " is not supported by the LLVM backend yet; use --backend=transpiler or --backend=xil");
        }
    }

    // ── Block codegen ─────────────────────────────────────────
    void gen_block(const ASTNode& blk, Function* fn) {
        push_scope();
        for (auto& child : blk.children) {
            if (!child) continue;
            if (xp_has_terminator(B.GetInsertBlock())) break;
            gen_stmt(*child, fn);
        }
        pop_scope();
    }

    // ── if / elif / else ─────────────────────────────────────
    void gen_if(const ASTNode& n, Function* fn) {
        BasicBlock* merge = BasicBlock::Create(ctx, "if_end", fn);

        // Pre-create "next" blocks for elif/else chains
        std::vector<BasicBlock*> elif_blocks;
        BasicBlock*              else_block = nullptr;
        for (size_t i = 2; i < n.children.size(); i++) {
            if (!n.children[i]) continue;
            if (n.children[i]->kind == NodeKind::ElifStmt) {
                elif_blocks.push_back(BasicBlock::Create(ctx,"elif",fn));
            } else if (n.children[i]->kind == NodeKind::ElseStmt) {
                else_block = BasicBlock::Create(ctx,"else",fn);
            }
        }

        // Determine final "else" landing
        // When the `if` condition is false control goes to the FIRST elif, if
        // there is one, and only otherwise to the else. This was the other way
        // round: an `if / elif / else` jumped straight to the else and never
        // evaluated any elif, so every chain that had both returned the else
        // branch's value for any input matching an elif (e.g. n == 1 gave 12 in
        // `if n == 0 {10} elif n == 1 {11} else {12}`). A chain with only elifs,
        // or only an else, was unaffected, which is how it went unnoticed.
        BasicBlock* first_next = merge;
        if (!elif_blocks.empty())    first_next = elif_blocks[0];
        else if (else_block)         first_next = else_block;

        // Emit if (condition temporaries die with the condition:
        // they do not dominate the merge block)
        push_temp_scope();
        Value* cond = gen_expr(*n.children[0]);
        if (!cond->getType()->isIntegerTy(1))
            cond = B.CreateICmpNE(cond, B.getInt64(0));
        pop_temp_scope();
        BasicBlock* then = BasicBlock::Create(ctx,"then",fn);
        B.CreateCondBr(cond, then, first_next);
        B.SetInsertPoint(then);
        gen_block(*n.children[1], fn);
        if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(merge);

        // Emit elif chains
        size_t ei = 0;
        BasicBlock* else_or_merge = else_block ? else_block : merge;
        for (size_t i = 2; i < n.children.size(); i++) {
            if (!n.children[i]) continue;
            if (n.children[i]->kind == NodeKind::ElifStmt) {
                BasicBlock* cur_elif = elif_blocks[ei];
                BasicBlock* nxt = (ei+1 < elif_blocks.size())
                                   ? elif_blocks[ei+1] : else_or_merge;
                B.SetInsertPoint(cur_elif);
                push_temp_scope();
                Value* ec = gen_expr(*n.children[i]->children[0]);
                if (!ec->getType()->isIntegerTy(1))
                    ec = B.CreateICmpNE(ec, B.getInt64(0));
                pop_temp_scope();
                BasicBlock* ethen = BasicBlock::Create(ctx,"elif_then",fn);
                B.CreateCondBr(ec, ethen, nxt);
                B.SetInsertPoint(ethen);
                gen_block(*n.children[i]->children[1], fn);
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(merge);
                ei++;
            } else if (n.children[i]->kind == NodeKind::ElseStmt && else_block) {
                B.SetInsertPoint(else_block);
                gen_block(*n.children[i]->children[0], fn);
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(merge);
            }
        }
        B.SetInsertPoint(merge);
    }

    // ── while ────────────────────────────────────────────────
    void gen_while(const ASTNode& n, Function* fn) {
        BasicBlock* cond_bb = BasicBlock::Create(ctx,"while_cond",fn);
        BasicBlock* body_bb = BasicBlock::Create(ctx,"while_body",fn);
        BasicBlock* end_bb  = BasicBlock::Create(ctx,"while_end",fn);

        loop_stack.push_back({cond_bb, end_bb, capsule_depth_});
        B.CreateBr(cond_bb);
        B.SetInsertPoint(cond_bb);
        push_temp_scope();
        Value* c = gen_expr(*n.children[0]);
        if (!c->getType()->isIntegerTy(1))
            c = B.CreateICmpNE(c, B.getInt64(0));
        pop_temp_scope();
        B.CreateCondBr(c, body_bb, end_bb);
        B.SetInsertPoint(body_bb);
        gen_block(*n.children[1], fn);
        if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(cond_bb);
        loop_stack.pop_back();
        B.SetInsertPoint(end_bb);
    }

    // ── for i in start..end ──────────────────────────────────
    void gen_for(const ASTNode& n, Function* fn) {
        if (n.children.size() < 2 || !n.children[0] || !n.children[1])
            throw std::runtime_error("malformed for statement in the LLVM backend");
        auto& iter_node = n.children[0];
        bool is_range = iter_node->kind == NodeKind::RangeExpr;
        BasicBlock* cond_bb = BasicBlock::Create(ctx,"for_cond",fn);
        BasicBlock* body_bb = BasicBlock::Create(ctx,"for_body",fn);
        BasicBlock* step_bb = BasicBlock::Create(ctx,"for_step",fn);
        BasicBlock* end_bb  = BasicBlock::Create(ctx,"for_end",fn);
        if (is_range) {
            auto vt = n.attrs.find("var_ty");
            const std::string vty = vt != n.attrs.end() ? vt->second : std::string();
            Type* LT = vty.empty() ? B.getInt64Ty() : xp_type(vty);
            const bool uns = xs_uint(vty);
            // Bounds evaluated before the loop variable is defined.
            Value* start = gen_expr(*iter_node->children[0]);
            Value* limit = gen_expr(*iter_node->children[1]);
            Value* loop_var = entry_alloca(LT, n.value);
            Value* lim_var = entry_alloca(LT, "for_lim");
            if (start->getType()->isFloatingPointTy()) start = B.CreateFPToSI(start, LT);
            if (limit->getType()->isFloatingPointTy()) limit = B.CreateFPToSI(limit, LT);
            start = fit_numeric(start, LT, !uns);
            limit = fit_numeric(limit, LT, !uns);
            B.CreateStore(start, loop_var);
            B.CreateStore(limit, lim_var);
            push_scope();
            def_var(n.value, loop_var, LT);
            loop_stack.push_back({step_bb, end_bb, capsule_depth_});
            B.CreateBr(cond_bb);
            B.SetInsertPoint(cond_bb);
            Value* cur = B.CreateLoad(LT, loop_var, "cur");
            Value* lim = B.CreateLoad(LT, lim_var, "lim");
            Value* c = uns ? B.CreateICmpULT(cur, lim) : B.CreateICmpSLT(cur, lim);
            B.CreateCondBr(c, body_bb, end_bb);
            B.SetInsertPoint(body_bb);
            gen_block(*n.children[1], fn);
            if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(step_bb);
            B.SetInsertPoint(step_bb);
            Value* next = B.CreateAdd(B.CreateLoad(LT, loop_var), ConstantInt::get(LT, 1));
            B.CreateStore(next, loop_var);
            B.CreateBr(cond_bb);
            loop_stack.pop_back();
            pop_scope();
        } else {
            // for x in Vec<T>: snapshot the Vec once, iterate by index.
            std::string isrc = static_src_of(*iter_node);
            std::string elem = vec_elem_type(isrc);
            if (elem.empty())
                throw std::runtime_error("`for " + n.value + " in <collection>` is only supported "
                    "over a Vec or a range `a..b` in the LLVM backend (iterable type '" +
                    isrc + "')");
            Value* handle = gen_expr(*iter_node);
            handle = deep_clone_value(handle, isrc);
            Value* snap = entry_alloca(opaque_ptr(), "for_snap");
            ensure_owned(snap, opaque_ptr(), isrc);
            release_owned_slot(snap);
            B.CreateStore(handle, snap);
            Value* idx_var = entry_alloca(B.getInt64Ty(), "for_idx");
            B.CreateStore(B.getInt64(0), idx_var);
            Type* ET = xp_type(elem);
            Value* loop_var = entry_alloca(ET, n.value);
            push_scope();
            def_var(n.value, loop_var, ET);
            if (needs_src(elem)) def_var_src(n.value, elem);
            loop_stack.push_back({step_bb, end_bb, capsule_depth_});
            B.CreateBr(cond_bb);
            B.SetInsertPoint(cond_bb);
            Value* idx = B.CreateLoad(B.getInt64Ty(), idx_var, "for_i");
            Value* len = B.CreateCall(xprt("xprt_vec_len", B.getInt64Ty(), {opaque_ptr()}),
                                      {B.CreateLoad(opaque_ptr(), snap)});
            B.CreateCondBr(B.CreateICmpSLT(idx, len), body_bb, end_bb);
            B.SetInsertPoint(body_bb);
            {
                Value* i2 = B.CreateLoad(B.getInt64Ty(), idx_var);
                Value* raw = B.CreateCall(
                    xprt("xprt_vec_get_word", B.getInt64Ty(), {opaque_ptr(), B.getInt64Ty()}),
                    {B.CreateLoad(opaque_ptr(), snap), i2});
                Value* ev = load_element(raw, elem);
                ensure_owned(loop_var, ET, elem);
                release_owned_slot(loop_var);
                B.CreateStore(coerce_value(ev, ET), loop_var);
            }
            gen_block(*n.children[1], fn);
            if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(step_bb);
            B.SetInsertPoint(step_bb);
            Value* next = B.CreateAdd(B.CreateLoad(B.getInt64Ty(), idx_var), B.getInt64(1));
            B.CreateStore(next, idx_var);
            B.CreateBr(cond_bb);
            loop_stack.pop_back();
            pop_scope();
        }
        B.SetInsertPoint(end_bb);
    }

    // ── probe / diverge ──────────────────────────────────────
    void gen_probe(const ASTNode& n, Function* fn) {
        Value* subj = gen_expr(*n.children[0]);
        BasicBlock* end_bb = BasicBlock::Create(ctx,"probe_end",fn);

        // Enum subject: dispatch on the tag and destructure payload slots.
        // Detected by the subject's LLVM type being a registered
        // `enum.<Name>` struct (a plain identifier loads as the struct
        // value; a direct construction/call yields a pointer to it, which
        // is normalised to a stack slot below so slots can be GEP'd).
        {
            Type* st_ty = nullptr;
            Value* slot_ptr = nullptr;
            if (n.children[0]->kind == NodeKind::Identifier) {
                if (Value* vp = lookup(n.children[0]->value)) {
                    Type* vt = lookup_type(n.children[0]->value);
                    if (vt && vt->isStructTy()) { st_ty = vt; slot_ptr = vp; }
                }
            } else if (subj->getType()->isStructTy()) {
                st_ty = subj->getType();
                slot_ptr = entry_alloca(st_ty, "probe_subj");
                B.CreateStore(subj, slot_ptr);
            } else if (subj->getType()->isPointerTy()) {
                // Direct construction (`probe Shape.Circle(2)`)
                // yields a pointer to the fresh enum alloca; the
                // subject's static source type names the enum.
                std::string ssrc = base_type_name(static_src_of(*n.children[0]));
                auto eit = enum_types.find(ssrc);
                if (eit != enum_types.end()) {
                    st_ty = eit->second.type;
                    slot_ptr = subj;
                }
            }
            std::string ename;
            if (auto* sty = st_ty ? dyn_cast<StructType>(st_ty) : nullptr) {
                llvm::StringRef sn = sty->getName();
                if (sn.starts_with("enum.")) ename = sn.substr(5).str();
            }
            if (!ename.empty() && enum_types.count(ename)) {
                const EnumInfo& e = enum_types.at(ename);
                Value* tag = B.CreateLoad(B.getInt32Ty(), B.CreateStructGEP(e.type, slot_ptr, 0), "tag");
                Type* arr_ty = e.type->getElementType(1);
                bool closed = false;

                for (size_t i = 1; i < n.children.size() && !closed; i++) {
                    auto& arm = n.children[i];
                    if (!arm || arm->kind != NodeKind::ProbeArm) continue;
                    BasicBlock* arm_bb  = BasicBlock::Create(ctx, "earm", fn);
                    BasicBlock* next_bb = BasicBlock::Create(ctx, "enext", fn);

                    const EnumVariantInfo* var = nullptr;
                    if (arm->value == "_") {
                        B.CreateBr(arm_bb);
                        closed = true;
                    } else {
                        // pattern is "<Enum>.<Variant>"; take the part after the dot
                        size_t dot = arm->value.find('.');
                        std::string vname = dot == std::string::npos ? arm->value : arm->value.substr(dot + 1);
                        var = find_variant(e, vname);
                        if (!var) throw std::runtime_error("pattern '" + arm->value +
                                        "' names no variant of enum '" + ename + "'");
                        Value* cond = B.CreateICmpEQ(tag, B.getInt32(var->tag));
                        B.CreateCondBr(cond, arm_bb, next_bb);
                    }
                    B.SetInsertPoint(arm_bb);
                    push_scope();
                    // Bind payload slots to the arm's named bindings.
                    auto bit = arm->attrs.find("bindings");
                    if (var && bit != arm->attrs.end() && !bit->second.empty()) {
                        size_t start = 0, idx = 0;
                        const std::string& joined = bit->second;
                        while (start <= joined.size()) {
                            size_t comma = joined.find(',', start);
                            std::string bname = joined.substr(
                                start, comma == std::string::npos ? std::string::npos : comma - start);
                            if (!bname.empty() && idx < var->field_types.size()) {
                                Value* payload = B.CreateStructGEP(e.type, slot_ptr, 1);
                                Value* val = load_field(payload, arr_ty, var->field_off[idx],
                                                        var->field_types[idx]);
                                Type*  vty = xp_type(var->field_types[idx]);
                                val = deep_clone_value(coerce_value(val, vty),
                                                       var->field_types[idx]);
                                Value* home = entry_alloca(vty, bname);
                                ensure_owned(home, vty, var->field_types[idx]);
                                release_owned_slot(home);
                                B.CreateStore(coerce_value(val, vty), home);
                                def_var(bname, home, vty);
                                if (needs_src(var->field_types[idx]))
                                    def_var_src(bname, var->field_types[idx]);
                            }
                            idx++;
                            if (comma == std::string::npos) break;
                            start = comma + 1;
                        }
                    }
                    if (!arm->children.empty() && arm->children[0]) {
                        // Single-expression arm (`diverge Some(v) -> show(v)`):
                        // the body is an expression node, not a statement;
                        // gen_stmt on it threw "statement kind 60".
                        if (arm->children[0]->kind == NodeKind::Block) gen_block(*arm->children[0], fn);
                        else gen_expr(*arm->children[0]);
                    }
                    pop_scope();
                    if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
                    B.SetInsertPoint(next_bb);
                }
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
                B.SetInsertPoint(end_bb);
                return;
            }
        }

        for (size_t i = 1; i < n.children.size(); i++) {
            auto& arm = n.children[i];
            if (!arm || arm->kind != NodeKind::ProbeArm) continue;

            BasicBlock* arm_bb  = BasicBlock::Create(ctx,"arm",fn);
            BasicBlock* next_bb = BasicBlock::Create(ctx,"next",fn);

            if (arm->value == "_") {
                // Wildcard — always taken
                B.CreateBr(arm_bb);
                B.SetInsertPoint(arm_bb);
                if (!arm->children.empty() && arm->children[0]) {
                    if (arm->children[0]->kind == NodeKind::Block) gen_block(*arm->children[0], fn);
                    else gen_expr(*arm->children[0]);
                }
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
                B.SetInsertPoint(next_bb);
                B.CreateBr(end_bb);
                break;
            } else {
                // Compare subject against pattern
                Value* cond;
                Type*  st = subj->getType();
                if (arm->value == "true" || arm->value == "false") {
                    // Bool pattern (`diverge true -> ...`): the subject
                    // is i1 (or a wider int holding 0/1).
                    int64_t pv = arm->value == "true" ? 1 : 0;
                    cond = st->isIntegerTy()
                        ? B.CreateICmpEQ(subj, ConstantInt::get(st, (uint64_t)pv))
                        : B.CreateICmpEQ(B.CreateICmpNE(subj, Constant::getNullValue(st)),
                                         B.getInt1(pv != 0));
                } else if (st->isFloatingPointTy()) {
                    cond = B.CreateFCmpOEQ(subj, ConstantFP::get(st, std::stod(arm->value)));
                } else if (st == B.getInt64Ty()) {
                    Value* pat = B.getInt64(std::stoll(arm->value));
                    cond = B.CreateICmpEQ(subj, pat);
                } else if (st == xpstr_ptr_ty()) {
                    Value* pat = make_cstr(arm->value);
                    cond = B.CreateCall(xprt_str_eq_cstr(), {subj, pat});
                } else if (st->isIntegerTy()) {
                    cond = B.CreateICmpEQ(subj,
                        ConstantInt::get(st, (uint64_t)std::stoll(arm->value)));
                } else {
                    throw std::runtime_error("probe pattern '" + arm->value +
                        "' cannot be compared with the subject type in the LLVM backend");
                }
                B.CreateCondBr(cond, arm_bb, next_bb);
                B.SetInsertPoint(arm_bb);
                if (!arm->children.empty() && arm->children[0]) {
                    if (arm->children[0]->kind == NodeKind::Block) gen_block(*arm->children[0], fn);
                    else gen_expr(*arm->children[0]);
                }
                if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
                B.SetInsertPoint(next_bb);
            }
        }
        if (!xp_has_terminator(B.GetInsertBlock())) B.CreateBr(end_bb);
        B.SetInsertPoint(end_bb);
    }

    // ── Enum type declaration ─────────────────────────────────
    void gen_enum(const ASTNode& n) {
        if (enum_types.count(n.value)) return;          // already sized (as a dependency)
        if (enum_sizing.count(n.value))
            throw std::runtime_error("enum '" + n.value + "' contains itself by value "
                "(directly or through another enum); a recursive type needs an indirect "
                "payload, which the LLVM backend does not support yet");
        enum_sizing.insert(n.value);

        EnumInfo info;
        unsigned tag = 0;
        for (auto& v : n.children) {
            if (!v || v->kind != NodeKind::EnumVariant) continue;
            EnumVariantInfo vi;
            vi.name = v->value;
            vi.tag  = tag++;
            unsigned off = 0;
            for (auto& pt : v->children) {
                std::string ft = pt ? pt->extra : std::string();
                // A field whose type is another enum needs THAT enum sized
                // first, so its inline width is known.
                auto dit = enum_decls.find(ft);
                if (dit != enum_decls.end()) gen_enum(*dit->second);
                unsigned w = field_words_of(ft);
                vi.field_types.push_back(ft);
                vi.field_off.push_back(off);
                vi.field_words.push_back(w);
                off += w;
            }
            info.slots = std::max<unsigned>(info.slots, off);
            info.variants.push_back(std::move(vi));
        }
        std::vector<Type*> members = { B.getInt32Ty() };
        // Always at least one word so the struct has a stable, non-empty
        // shape even for fieldless enums.
        members.push_back(ArrayType::get(B.getInt64Ty(), std::max(1u, info.slots)));
        info.type = StructType::create(ctx, members, "enum." + n.value);
        enum_types[n.value] = std::move(info);
        enum_sizing.erase(n.value);
    }

    // ── Forge type declaration ────────────────────────────────
    void gen_forge(const ASTNode& n) {
        std::vector<Type*> field_types;
        std::vector<std::string> field_names;
        if (!forge_field_types.count(n.value)) {
            // Not seen by gen_module's pre-pass (e.g. declared inside a
            // realm): record the field source types here too, so an enum
            // payload naming this forge can still be sized and stored.
            std::vector<std::string> fts;
            for (auto& f : n.children)
                if (f && f->kind == NodeKind::FieldDecl)
                    fts.push_back(qualify_src(f->extra, realm_prefix_of(n.value)));
            forge_field_types[n.value] = std::move(fts);
        }
        for (auto& f : n.children) {
            if (!f || f->kind != NodeKind::FieldDecl) continue;
            field_types.push_back(xp_type(
                qualify_src(f->extra, realm_prefix_of(n.value))));
            field_names.push_back(f->value);
            if (!f->children.empty() && f->children[0])
                forge_defaults[n.value][f->value] = f->children[0].get();
        }
        // gen_module pre-creates every forge's named StructType (opaque)
        // before this pass, so a forge whose field names another forge
        // declared LATER in the source still resolves that field's type
        // through forge_types instead of xp_type's i64 default — which
        // silently laid the outer struct out with an 8-byte slot where
        // the whole inner struct belonged. Fill the placeholder's body
        // in here; a forge the pre-pass never saw (e.g. declared inside
        // a realm) is created complete in one step as before.
        StructType* st = nullptr;
        auto existing = forge_types.find(n.value);
        if (existing != forge_types.end() && existing->second->isOpaque()) {
            st = existing->second;
            st->setBody(field_types);
        } else if (existing == forge_types.end()) {
            st = StructType::create(ctx, field_types, "forge." + n.value);
            forge_types[n.value] = st;
        } else {
            st = existing->second; // already complete; nothing to redo
        }
        forge_fields[n.value] = field_names;
    }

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
    FfiInfo ffi_layout_of(const std::string& t) {
        FfiInfo out;
        ffi_layout_rec(t, 0, out, 0);
        return out;
    }
    bool is_forge_src(const std::string& t) {
        return forge_types.count(
                   resolve_type_name(base_type_name(
                       xphage::fntype::strip_qualifiers(t)))) > 0;
    }
    std::string target_triple_str() {
#if LLVM_VERSION_MAJOR >= 21
        return M.getTargetTriple().str();
#else
        return M.getTargetTriple();
#endif
    }
    // Coerced LLVM types for one struct param/return. Sets
    // by_pointer when the ABI passes a pointer to a copy
    // (byval param / sret return).
    std::vector<Type*> ffi_coerced(const FfiInfo& L, bool& by_pointer,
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

    Function* gen_extern(const ASTNode& n) {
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
    Value* gen_extern_struct_call(Function* fn, const ExternShape& sh,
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
    Function* gen_pulse(const ASTNode& n, const std::string& receiver = "") {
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

    static std::string sanitize_id(const std::string& s) {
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
    static void flatten_realms(const Program& in, Program& out,
                                const std::string& prefix = "") {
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
    void gen_module(const Program& prog_in) {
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
};

// ─────────────────────────────────────────────────────────────
// Optimisation helper
// ─────────────────────────────────────────────────────────────
static void run_optimisations(Module& M, TargetMachine* TM, int opt_level) {
    if (opt_level == 0) return;

#ifdef XP_USE_NEW_PM
    LoopAnalysisManager      LAM;
    FunctionAnalysisManager  FAM;
    CGSCCAnalysisManager     CGAM;
    ModuleAnalysisManager    MAM;

    PassBuilder PB(TM);
    PB.registerModuleAnalyses(MAM);
    PB.registerCGSCCAnalyses(CGAM);
    PB.registerFunctionAnalyses(FAM);
    PB.registerLoopAnalyses(LAM);
    PB.crossRegisterProxies(LAM, FAM, CGAM, MAM);

    OptimizationLevel ol;
    switch (opt_level) {
        case 1:  ol = OptimizationLevel::O1; break;
        case 3:  ol = OptimizationLevel::O3; break;
        default: ol = OptimizationLevel::O2; break;
    }
    auto MPM = PB.buildPerModuleDefaultPipeline(ol);
    MPM.run(M, MAM);
#else
    legacy::PassManager PM;
    TM->addPassesToEmitFile(PM, *raw_null_ostream::Create(), nullptr,
                             XP_ASM_FILETYPE);
#endif
}

// ─────────────────────────────────────────────────────────────
// Public API
// ─────────────────────────────────────────────────────────────
namespace xphage::codegen_llvm {

bool is_available() { return true; }

std::string llvm_version_str() {
    return std::string(LLVM_VERSION_STRING) +
           " (LLVM " + std::to_string(LLVM_VERSION_MAJOR) + ")";
}

LLVMResult compile_ast(const Program& ast,
                        const std::string& output_obj,
                        const LLVMConfig& cfg) {
    LLVMResult res;
    auto t0 = std::chrono::steady_clock::now();

    // Initialise all LLVM targets
    InitializeAllTargetInfos();
    InitializeAllTargets();
    InitializeAllTargetMCs();
    InitializeAllAsmParsers();
    InitializeAllAsmPrinters();

    LLVMContext ctx;
    auto mod = std::make_unique<Module>("xphage", ctx);
    // The target triple must be on the module before codegen:
    // struct-by-value FFI classification reads it in gen_extern.
    {
        std::string triple0 = cfg.target_triple.empty()
            ? sys::getDefaultTargetTriple() : cfg.target_triple;
#if LLVM_VERSION_MAJOR >= 21
        mod->setTargetTriple(llvm::Triple(triple0));
#else
        mod->setTargetTriple(triple0);
#endif
    }

    // Codegen
    try {
        ASTCodegen cg(ctx, *mod);
        cg.gen_module(ast);
    } catch (const std::exception& e) {
        res.error = std::string("Codegen exception: ") + e.what();
        return res;
    }

    // Optional: dump LLVM IR
    if (cfg.emit_llvm_ir) {
        std::string ir_path = output_obj + ".ll";
        std::error_code ec;
        raw_fd_ostream ll_out(ir_path, ec);
        if (!ec) {
            mod->print(ll_out, nullptr);
            res.llvm_ir_path = ir_path;
        }
    }

    // Select target
    // LLVM 21: Module stores a Triple (setTargetTriple(Triple))
    // and Target::createTargetMachine takes a Triple.
    // LLVM 22: TargetRegistry::lookupTarget takes a Triple
    // (the StringRef overload is gone). Older LLVM takes the
    // triple as a string in all three places.
    std::string triple = cfg.target_triple.empty()
        ? sys::getDefaultTargetTriple() : cfg.target_triple;
    llvm::Triple target_triple(triple);
#if LLVM_VERSION_MAJOR >= 21
    mod->setTargetTriple(target_triple);
#else
    mod->setTargetTriple(triple);
#endif

    std::string err_str;
#if LLVM_VERSION_MAJOR >= 22
    const Target* tgt = TargetRegistry::lookupTarget(target_triple, err_str);
#else
    const Target* tgt = TargetRegistry::lookupTarget(triple, err_str);
#endif
    if (!tgt) { res.error = "Target lookup failed: " + err_str; return res; }

    TargetOptions opts;
    XP_RM rm;
    if (cfg.pic) rm = Reloc::PIC_;

    // "native" is a clang/llvm-mc CLI convenience alias — it is NOT a
    // real MCPU string the C++ TargetMachine API understands (caught
    // by actually running this against real LLVM for the first time:
    // createTargetMachine("native", ...) doesn't error out cleanly,
    // it silently produces a subtarget that doesn't match the host's
    // real capabilities — "'native' is not a recognized processor for
    // this target" from LLVM's own diagnostics, followed by a fatal
    // "64-bit code requested on a subtarget that doesn't support it").
    // The correct way to ask for "whatever CPU is actually running
    // this" in the C++ API is sys::getHostCPUName().
    std::string cpu = cfg.cpu.empty() || cfg.cpu == "native"
                     ? std::string(sys::getHostCPUName()) : cfg.cpu;
    std::string feat = cfg.features;

    auto TM = std::unique_ptr<TargetMachine>(
#if LLVM_VERSION_MAJOR >= 21
        tgt->createTargetMachine(target_triple, cpu, feat, opts, rm));
#else
        tgt->createTargetMachine(triple, cpu, feat, opts, rm));
#endif
    mod->setDataLayout(TM->createDataLayout());

    // Reloc::PIC_ on the TargetMachine alone was not enough — caught
    // by actually linking real generated output: a program with any
    // string literal (needing a real relocation against .rodata)
    // failed with "relocation R_X86_64_32 ... can not be used when
    // making a PIE object", even with cfg.pic true. The module itself
    // also needs its own PIC/PIE level module flags for the code
    // generator to consistently treat every relocation as PIC-safe —
    // Reloc::Model on the TargetMachine governs the default codegen
    // relocation model, but these module flags are what several
    // codegen paths (including how a global constant's address gets
    // materialized) actually key off of. BigPIC/Large matches what a
    // normal position-independent Linux executable needs — the same
    // thing `-fPIE -fPIC` would produce from clang/gcc — matching
    // what the system `cc` this backend shells out to for the final
    // link step (see link_binary below) links by default.
    if (cfg.pic) {
        mod->setPICLevel(PICLevel::BigPIC);
        mod->setPIELevel(PIELevel::Large);
    }

    // Optimise
    run_optimisations(*mod, TM.get(), cfg.opt_level);

    // Verify module
    std::string verr;
    raw_string_ostream vs(verr);
    if (verifyModule(*mod, &vs)) {
        if (cfg.verbose) errs() << "[xphage llvm] module verify warning: " << verr << "\n";
    }

    // Emit object
    std::error_code ec;
    raw_fd_ostream dest(output_obj, ec, sys::fs::OF_None);
    if (ec) { res.error = "Cannot open output: " + ec.message(); return res; }

    legacy::PassManager PM;
    if (TM->addPassesToEmitFile(PM, dest, nullptr, XP_OBJ_FILETYPE)) {
        res.error = "Cannot emit object file for this target";
        return res;
    }
    PM.run(*mod);
    dest.flush();

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
    res.output_obj  = output_obj;
    res.success     = true;

    if (cfg.verbose)
        outs() << "[llvm] " << triple << " → " << output_obj
               << "  (" << res.elapsed_ms << " ms)\n";
    return res;
}

LLVMResult compile_ir(const xphage::ir::IRModule& mod,
                       const std::string& output_obj,
                       const LLVMConfig& cfg) {
    LLVMResult r;
    r.error = "compile_ir: use compile_ast for Phase 4. LLVM IR module path in Phase 5.";
    return r;
}

bool link_binary(const std::vector<std::string>& objs,
                 const std::string& xprt_lib,
                 const std::string& output_bin,
                 bool verbose,
                 const std::vector<std::string>& extra_libs,
                 const std::string& target_triple) {
    // WASI target: link with the wasi-sdk clang driver (crt1 +
    // wasi-libc + emulated getpid/signal/process-clocks/pthread
    // stubs xprt is built against). The SDK is located via
    // $XPHAGE_WASI_SDK / $WASI_SDK_PATH; xprt_lib must be the
    // wasm32 runtime archive (xprt/libxprt-wasm32.a, built by
    // `make xprt-wasm`), which the interface resolves.
    if (target_triple.find("wasm") != std::string::npos) {
        std::string sdk;
        if (const char* e = std::getenv("XPHAGE_WASI_SDK")) sdk = e;
        else if (const char* e = std::getenv("WASI_SDK_PATH")) sdk = e;
        if (sdk.empty()) {
            errs() << "[xphage link] wasm target needs the wasi-sdk: "
                      "set XPHAGE_WASI_SDK (or WASI_SDK_PATH) to its "
                      "install directory\n";
            return false;
        }
        std::string cmd = "\"" + sdk + "/bin/clang\" --target=wasm32-wasi";
        for (auto& o : objs) cmd += " \"" + o + "\"";
        if (!xprt_lib.empty()) cmd += " \"" + xprt_lib + "\"";
        cmd += " -lwasi-emulated-getpid -lwasi-emulated-signal"
               " -lwasi-emulated-process-clocks -lwasi-emulated-pthread"
               " -lm";
        for (auto& lib : extra_libs) cmd += " " + lib;
        cmd += " -o \"" + output_bin + "\"";
        if (verbose) errs() << "[xphage link] " << cmd << "\n";
        return std::system(cmd.c_str()) == 0;
    }
    // Build link command: cc objs... xprt.a -lm -lpthread -o bin
    std::string cmd = "cc";
    for (auto& o : objs) cmd += " \"" + o + "\"";
    if (!xprt_lib.empty()) cmd += " \"" + xprt_lib + "\"";
    cmd += " -lm -lpthread";
    // User FFI libraries (-L/-l on the command line), as the other
    // backends already forward them; without this an extern "C"
    // call into a user library linked on every backend but LLVM.
    for (auto& lib : extra_libs) cmd += " " + lib;
#if defined(_WIN32)
    // xprt's net primitives are Winsock2-backed on Windows.
    cmd += " -lws2_32";
#endif
#if !defined(_WIN32) && !defined(__APPLE__) && !defined(__ANDROID__) && !defined(__FreeBSD__) && !defined(__OpenBSD__) && !defined(__NetBSD__) && !defined(__DragonFly__)
    // libstdc++fs is GCC-only; Apple Clang/libc++ has no such
    // library (see XP_FS_LINK_LIB in interface.cpp).
    cmd += " -lstdc++fs";
#endif
    std::string out = output_bin;
#if defined(_WIN32)
    if (out.size() < 4 || out.substr(out.size() - 4) != ".exe") out += ".exe";
#endif
    cmd += " -o \"" + out + "\"";
    if (verbose) errs() << "[xphage link] " << cmd << "\n";
    return std::system(cmd.c_str()) == 0;
}

} // namespace xphage::codegen_llvm

// Legacy bridge
void XPhageLLVMCompiler::compile_tokens(const std::vector<Token>& toks,
                                         std::string output_obj) {
    fprintf(stderr, "[llvm] token-based compile not supported in v4 — use compile_ast\n");
}

#endif // ENABLE_LLVM
