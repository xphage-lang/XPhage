/- XPhage formal core — AnalyserFfi: the FFI contract
   decision surface (XP3017 / XP3018).
   New layer module; imports the Finally layer above it. -/

import XPhageCore.Finally

namespace XPhageCore

/- ── FFI contract validation ────────────────────────

   Research grounding (ideas in XPhage's own form, no
   code copied): Patterson & Ahmed, "The Next 700
   Compiler Correctness Theorems", Proc. ACM Program.
   Lang. 3 (ICFP), 2019 — correctness in the presence
   of linking with foreign components is stated at the
   boundary, quantifying over what the foreign side
   may do; an FFI contract is that boundary statement
   made checkable.  Matthews & Findler, "Operational
   Semantics for Multi-Language Programs", ACM Trans.
   Program. Lang. Syst. 31(3), 2009 — the boundary is
   where values cross between languages, and the
   crossing conditions are the contract.  Pnueli,
   Siegel & Singerman, TACAS 1998, grounds the linkage
   table below, as in the earlier analyser layers.

   Why this gap, and why it is honestly provable:
   the Send/Sync layer mechanized XP3015/3016/3019
   and left the FFI contract checks beside them in
   `check_echo_ffi_safety` (capsule.cpp) unmechanized.
   Reading the compiler, that decision surface is
   small and pure.  An extern declaration either has
   no contract — then it warns XP3018 exactly when a
   raw pointer or C callback crosses (in a parameter
   or the return) and the declaration is not in the
   trusted stdlib layer — or it has a contract, a
   list of clauses, and each clause is judged on its
   own: `nonnull`/`nullable` must name one parameter
   of pointer or `str` type; `length` must name a
   pointer-or-`str` buffer and an integer count;
   `owner`/`free`/`thread`/`callback`/`encoding`
   take one value from a fixed set, and a scoped or
   stored callback additionally needs a callback
   parameter to exist; anything else — an unknown
   clause name, the wrong number of arguments, an
   unknown parameter — is malformed.  Every malformed
   clause is one XP3017, in clause order, and a
   contract's presence silences XP3018 entirely,
   even an empty contract.  At a call site the
   contract is proved against literal arguments only:
   `nonnull(p)` rejects a literal `null` or `0` in
   `p`'s position, `length(b, n)` rejects a negative
   integer literal in `n`'s position (`-0` and a
   computed negative are not literals and pass), and
   no other clause is call-site checked.  From a
   child task, each `thread(main)` or
   `thread(unsafe)` clause is one XP3017, and a
   risky extern with no contract at all warns XP3018
   for its undeclared thread-safety; both child
   checks, like the declaration XP3018, are waived
   for stdlib declarations, while contract
   malformedness (XP3017) is not.  Those decisions
   are what this layer mechanizes.

   What this layer adds: the parameter-kind
   vocabulary (`FfiParamKind`, `FfiParam`) with
   first-match parameter resolution (`paramKindFfi`);
   the clause decision (`clauseOkFfi`) with exact
   characterizations of every clause family; the
   risky-crossing predicate (`riskyFfi`); the
   declaration codes (`declCodesFfi`) — silence,
   warning and error characterized exactly, one
   XP3017 per malformed clause, order preserved;
   the call-site literal proof (`callCodesFfi`);
   the child-task thread gate (`childCodesFfi`);
   and the linkage table tying the decisions to the
   real C++ analyser.

   Honest scope: a parameter's kind is an input from
   the C++ front half — whether a type string
   contains `*mut`/`*const`, strips to `str`, is one
   of the integer spellings, contains a function
   type, or is the C callback shape `pulse() -> int`
   is type-string classification, unmechanized here
   exactly as it was an input to the Send/Sync layer.
   The contract clause list is likewise an input:
   splitting the serialized contract text on `;` and
   parentheses is not modelled.  Which declarations
   are externs, which file is a stdlib file, which
   call sites name which extern, and which calls run
   in a child task are inputs.  Foreign code behind
   a contract is a trusted boundary: the contract is
   checked, the C side is not.  The linkage is a
   corpus differential over the shapes in the table,
   not a refinement proof over all programs.  Not a
   whole-language or Rust-level claim; the
   limitations section stays, no `sorry`. -/

/-- The classification of an extern parameter (or
    return) type that the contract checks consult:
    a raw pointer (`*mut`/`*const` in the type
    string), `str`, an integer spelling, the C
    callback shape, or anything else. -/
inductive FfiParamKind where
  | rawPtr
  | str
  | int
  | callback
  | other
deriving DecidableEq, Repr

/-- One extern parameter: its name, its kind, and
    whether its type contains a function type at all
    (the `callback(scoped|stored)` existence check
    consults this, not the C-callback shape). -/
structure FfiParam where
  name : String
  kind : FfiParamKind
  hasFn : Bool
deriving DecidableEq, Repr

/-- One contract clause: a name and its arguments,
    as split from the serialized contract text. -/
structure FfiClause where
  name : String
  args : List String
deriving DecidableEq, Repr

/-- Parameter resolution: the kind of the first
    parameter with the given name, as the C++
    `param_type` scan returns the first match. -/
def paramKindFfi : List FfiParam → String →
    Option FfiParamKind
  | [], _ => none
  | p :: ps, a =>
      if p.name = a then some p.kind
      else paramKindFfi ps a

theorem paramKindFfi_nil (a : String) :
    paramKindFfi [] a = none := rfl

theorem paramKindFfi_cons_self (p : FfiParam)
    (ps : List FfiParam) :
    paramKindFfi (p :: ps) p.name = some p.kind := by
  simp [paramKindFfi]

theorem paramKindFfi_cons_of_ne {p : FfiParam}
    {ps : List FfiParam} {a : String}
    (h : p.name ≠ a) :
    paramKindFfi (p :: ps) a = paramKindFfi ps a := by
  simp [paramKindFfi, h]

/-- A resolved kind comes from a parameter of that
    name and kind in the list. -/
theorem paramKindFfi_some_mem {params : List FfiParam}
    {a : String} {k : FfiParamKind}
    (h : paramKindFfi params a = some k) :
    ∃ p ∈ params, p.name = a ∧ p.kind = k := by
  induction params with
  | nil => simp [paramKindFfi] at h
  | cons p ps ih =>
    by_cases hp : p.name = a
    · refine ⟨p, by simp, hp, ?_⟩
      simp [paramKindFfi, hp] at h
      exact h
    · obtain ⟨q, hq, h1, h2⟩ := ih (by
        simpa [paramKindFfi, hp] using h)
      exact ⟨q, List.mem_cons_of_mem p hq, h1, h2⟩

/-- Resolution fails exactly when no parameter has
    the name. -/
theorem paramKindFfi_none_iff {params : List FfiParam}
    {a : String} :
    paramKindFfi params a = none ↔
      ∀ p ∈ params, p.name ≠ a := by
  induction params with
  | nil => simp [paramKindFfi]
  | cons p ps ih =>
    by_cases hp : p.name = a
    · simp [paramKindFfi, hp]
    · simp [paramKindFfi, hp, ih]

/-- The first match wins over later parameters of
    the same name. -/
theorem paramKindFfi_append_of_some
    {params rest : List FfiParam} {a : String}
    {k : FfiParamKind}
    (h : paramKindFfi params a = some k) :
    paramKindFfi (params ++ rest) a = some k := by
  induction params with
  | nil => simp [paramKindFfi] at h
  | cons p ps ih =>
    by_cases hp : p.name = a
    · simp [paramKindFfi, hp] at h ⊢
      exact h
    · simp only [List.cons_append]
      rw [paramKindFfi_cons_of_ne hp]
      exact ih (by simpa [paramKindFfi, hp] using h)

/-- Appending parameters after a failed resolution
    resolves in the appended part. -/
theorem paramKindFfi_append_of_none
    {params rest : List FfiParam} {a : String}
    (h : paramKindFfi params a = none) :
    paramKindFfi (params ++ rest) a =
      paramKindFfi rest a := by
  induction params with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.name = a
    · simp [paramKindFfi, hp] at h
    · simp only [List.cons_append]
      rw [paramKindFfi_cons_of_ne hp]
      exact ih (by simpa [paramKindFfi, hp] using h)

/-- Whether the named parameter is a pointer or
    `str` — the `nonnull`/`nullable` target and the
    `length` buffer condition.  An unknown parameter
    is not. -/
def ptrOrStrParamFfi (params : List FfiParam)
    (a : String) : Bool :=
  match paramKindFfi params a with
  | some .rawPtr => true
  | some .str => true
  | _ => false

theorem ptrOrStrParamFfi_iff {params : List FfiParam}
    {a : String} :
    ptrOrStrParamFfi params a = true ↔
      paramKindFfi params a = some .rawPtr ∨
      paramKindFfi params a = some .str := by
  unfold ptrOrStrParamFfi
  cases h : paramKindFfi params a with
  | none => simp
  | some k => cases k <;> simp

/-- Whether the named parameter is an integer — the
    `length` count condition.  An unknown parameter
    is not. -/
def intParamFfi (params : List FfiParam)
    (a : String) : Bool :=
  match paramKindFfi params a with
  | some .int => true
  | _ => false

theorem intParamFfi_iff {params : List FfiParam}
    {a : String} :
    intParamFfi params a = true ↔
      paramKindFfi params a = some .int := by
  unfold intParamFfi
  cases h : paramKindFfi params a with
  | none => simp
  | some k => cases k <;> simp

/-- Whether any parameter's type contains a function
    type — the `callback(scoped|stored)` existence
    condition. -/
def hasCallbackParamFfi (params : List FfiParam) :
    Bool :=
  params.any (fun p => p.hasFn)

theorem hasCallbackParamFfi_iff
    {params : List FfiParam} :
    hasCallbackParamFfi params = true ↔
      ∃ p ∈ params, p.hasFn = true := by
  simp [hasCallbackParamFfi, List.any_eq_true]

/-- The clause decision: is this contract clause
    well-formed against these parameters?  Mirrors
    the clause walk in `check_echo_ffi_safety`:
    every branch that calls `bad` there is `false`
    here, and nothing else is. -/
def clauseOkFfi (params : List FfiParam)
    (cl : FfiClause) : Bool :=
  if cl.name = "nonnull" ∨ cl.name = "nullable" then
    match cl.args with
    | [a] => ptrOrStrParamFfi params a
    | _ => false
  else if cl.name = "length" then
    match cl.args with
    | [b, c] =>
        ptrOrStrParamFfi params b && intParamFfi params c
    | _ => false
  else if cl.name = "owner" then
    match cl.args with
    | [a] => decide (a = "caller" ∨ a = "callee" ∨
        a = "shared")
    | _ => false
  else if cl.name = "free" then
    match cl.args with
    | [a] => decide (a = "caller" ∨ a = "callee" ∨
        a = "none")
    | _ => false
  else if cl.name = "thread" then
    match cl.args with
    | [a] => decide (a = "safe" ∨ a = "unsafe" ∨
        a = "main")
    | _ => false
  else if cl.name = "callback" then
    match cl.args with
    | [a] => decide (a = "scoped" ∨ a = "stored" ∨
        a = "none") &&
        (decide (a = "none") || hasCallbackParamFfi params)
    | _ => false
  else if cl.name = "encoding" then
    match cl.args with
    | [a] => decide (a = "utf8" ∨ a = "bytes" ∨
        a = "ascii")
    | _ => false
  else
    false

theorem clauseOkFfi_nonnull {params : List FfiParam}
    {a : String} :
    clauseOkFfi params ⟨"nonnull", [a]⟩ =
      ptrOrStrParamFfi params a := by
  simp [clauseOkFfi]

theorem clauseOkFfi_nullable {params : List FfiParam}
    {a : String} :
    clauseOkFfi params ⟨"nullable", [a]⟩ =
      ptrOrStrParamFfi params a := by
  simp [clauseOkFfi]

/-- `nonnull` and `nullable` are judged identically:
    the difference is only in the call-site proof. -/
theorem clauseOkFfi_nonnull_nullable
    {params : List FfiParam} {args : List String} :
    clauseOkFfi params ⟨"nonnull", args⟩ =
      clauseOkFfi params ⟨"nullable", args⟩ := by
  cases args with
  | nil => simp [clauseOkFfi]
  | cons a rest =>
    cases rest with
    | nil => simp [clauseOkFfi]
    | cons b rest => simp [clauseOkFfi]

theorem clauseOkFfi_length {params : List FfiParam}
    {b c : String} :
    clauseOkFfi params ⟨"length", [b, c]⟩ =
      (ptrOrStrParamFfi params b &&
        intParamFfi params c) := by
  simp [clauseOkFfi]

/-- A `length` clause is well-formed exactly when
    the buffer resolves to a pointer or `str` and
    the count resolves to an integer. -/
theorem clauseOkFfi_length_iff {params : List FfiParam}
    {b c : String} :
    clauseOkFfi params ⟨"length", [b, c]⟩ = true ↔
      (paramKindFfi params b = some .rawPtr ∨
        paramKindFfi params b = some .str) ∧
      paramKindFfi params c = some .int := by
  rw [clauseOkFfi_length, Bool.and_eq_true,
    ptrOrStrParamFfi_iff, intParamFfi_iff]

theorem clauseOkFfi_owner_iff {params : List FfiParam}
    {a : String} :
    clauseOkFfi params ⟨"owner", [a]⟩ = true ↔
      a = "caller" ∨ a = "callee" ∨ a = "shared" := by
  simp [clauseOkFfi]

theorem clauseOkFfi_free_iff {params : List FfiParam}
    {a : String} :
    clauseOkFfi params ⟨"free", [a]⟩ = true ↔
      a = "caller" ∨ a = "callee" ∨ a = "none" := by
  simp [clauseOkFfi]

theorem clauseOkFfi_thread_iff {params : List FfiParam}
    {a : String} :
    clauseOkFfi params ⟨"thread", [a]⟩ = true ↔
      a = "safe" ∨ a = "unsafe" ∨ a = "main" := by
  simp [clauseOkFfi]

theorem clauseOkFfi_encoding_iff
    {params : List FfiParam} {a : String} :
    clauseOkFfi params ⟨"encoding", [a]⟩ = true ↔
      a = "utf8" ∨ a = "bytes" ∨ a = "ascii" := by
  simp [clauseOkFfi]

/-- A `callback` clause is well-formed exactly when
    its value is one of the three, and a scoped or
    stored callback has a callback parameter to
    govern; `callback(none)` needs none. -/
theorem clauseOkFfi_callback_iff
    {params : List FfiParam} {a : String} :
    clauseOkFfi params ⟨"callback", [a]⟩ = true ↔
      (a = "scoped" ∨ a = "stored" ∨ a = "none") ∧
      (a = "none" ∨
        ∃ p ∈ params, p.hasFn = true) := by
  simp [clauseOkFfi, hasCallbackParamFfi_iff]

/-- An unknown clause name is malformed whatever its
    arguments. -/
theorem clauseOkFfi_unknown {params : List FfiParam}
    {cl : FfiClause}
    (h : cl.name ≠ "nonnull" ∧ cl.name ≠ "nullable" ∧
      cl.name ≠ "length" ∧ cl.name ≠ "owner" ∧
      cl.name ≠ "free" ∧ cl.name ≠ "thread" ∧
      cl.name ≠ "callback" ∧ cl.name ≠ "encoding") :
    clauseOkFfi params cl = false := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp [clauseOkFfi, h1, h2, h3, h4, h5, h6, h7, h8]

/-- A known clause with the wrong number of
    arguments is malformed: the one-argument families
    reject zero and two-or-more. -/
theorem clauseOkFfi_arity_one {params : List FfiParam}
    {name : String} {args : List String}
    (hname : name = "nonnull" ∨ name = "nullable" ∨
      name = "owner" ∨ name = "free" ∨
      name = "thread" ∨ name = "callback" ∨
      name = "encoding")
    (hargs : args.length ≠ 1) :
    clauseOkFfi params ⟨name, args⟩ = false := by
  rcases hname with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · cases args with
      | nil => simp [clauseOkFfi]
      | cons a rest =>
        cases rest with
        | nil => simp at hargs
        | cons b rest => simp [clauseOkFfi]

theorem clauseOkFfi_length_arity
    {params : List FfiParam} {args : List String}
    (hargs : args.length ≠ 2) :
    clauseOkFfi params ⟨"length", args⟩ = false := by
  cases args with
  | nil => simp [clauseOkFfi]
  | cons a rest =>
    cases rest with
    | nil => simp [clauseOkFfi]
    | cons b rest =>
      cases rest with
      | nil => simp at hargs
      | cons c rest => simp [clauseOkFfi]

/-- Whether a pointer or callback crosses the
    boundary: in the return or in any parameter.
    A `str` parameter alone is not risky. -/
def riskyFfi (ret : FfiParamKind)
    (params : List FfiParam) : Bool :=
  decide (ret = .rawPtr) ||
    params.any (fun p =>
      decide (p.kind = .rawPtr ∨ p.kind = .callback))

theorem riskyFfi_iff {ret : FfiParamKind}
    {params : List FfiParam} :
    riskyFfi ret params = true ↔
      ret = .rawPtr ∨
      ∃ p ∈ params,
        p.kind = .rawPtr ∨ p.kind = .callback := by
  simp [riskyFfi, List.any_eq_true]

theorem riskyFfi_ret_ptr {params : List FfiParam} :
    riskyFfi .rawPtr params = true := by
  simp [riskyFfi]

theorem riskyFfi_scalar {ret : FfiParamKind}
    {params : List FfiParam}
    (hret : ret ≠ .rawPtr)
    (hparams : ∀ p ∈ params,
      p.kind ≠ .rawPtr ∧ p.kind ≠ .callback) :
    riskyFfi ret params = false := by
  rw [← Bool.not_eq_true, riskyFfi_iff]
  rintro (h | ⟨p, hp, h | h⟩)
  · exact hret h
  · exact (hparams p hp).1 h
  · exact (hparams p hp).2 h

/-- Adding parameters never un-risks a crossing. -/
theorem riskyFfi_mono_append {ret : FfiParamKind}
    {params rest : List FfiParam}
    (h : riskyFfi ret params = true) :
    riskyFfi ret (params ++ rest) = true := by
  rw [riskyFfi_iff] at h ⊢
  rcases h with h | ⟨p, hp, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, List.mem_append_left rest hp, hk⟩

/-- The declaration codes for one extern: with no
    contract, XP3018 exactly when the crossing is
    risky and the declaration is not stdlib; with a
    contract, one XP3017 per malformed clause, in
    clause order, and no XP3018. -/
def declCodesFfi (stdlib : Bool) (ret : FfiParamKind)
    (params : List FfiParam)
    (contract : Option (List FfiClause)) : List Nat :=
  match contract with
  | none =>
      if riskyFfi ret params && !stdlib then [3018]
      else []
  | some clauses =>
      (clauses.filter
        (fun cl => !clauseOkFfi params cl)).map
        (fun _ => 3017)

theorem declCodesFfi_none_risky {ret : FfiParamKind}
    {params : List FfiParam}
    (h : riskyFfi ret params = true) :
    declCodesFfi false ret params none = [3018] := by
  simp [declCodesFfi, h]

theorem declCodesFfi_none_safe {ret : FfiParamKind}
    {params : List FfiParam}
    (h : riskyFfi ret params = false) :
    declCodesFfi false ret params none = [] := by
  simp [declCodesFfi, h]

/-- The stdlib waiver: a risky extern declared in
    the trusted layer draws no XP3018. -/
theorem declCodesFfi_none_stdlib {ret : FfiParamKind}
    {params : List FfiParam} :
    declCodesFfi true ret params none = [] := by
  simp [declCodesFfi]

/-- XP3018 at a declaration exactly when there is
    no contract, the crossing is risky, and the
    declaration is not stdlib. -/
theorem declCodesFfi_eq_3018_iff {stdlib : Bool}
    {ret : FfiParamKind} {params : List FfiParam}
    {contract : Option (List FfiClause)} :
    declCodesFfi stdlib ret params contract = [3018] ↔
      contract = none ∧ riskyFfi ret params = true ∧
      stdlib = false := by
  cases contract with
  | none =>
    cases hs : stdlib <;> cases hr : riskyFfi ret params <;>
      simp [declCodesFfi, hs, hr]
  | some clauses =>
    simp only [declCodesFfi]
    constructor
    · intro h
      have hmem : 3018 ∈ (clauses.filter
          (fun cl => !clauseOkFfi params cl)).map
          (fun _ => 3017) := by rw [h]; simp
      simp at hmem
    · rintro ⟨h, -, -⟩
      simp at h

/-- A contract — even an empty one — silences
    XP3018: its codes are XP3017s only. -/
theorem declCodesFfi_some_no_3018 {stdlib : Bool}
    {ret : FfiParamKind} {params : List FfiParam}
    {clauses : List FfiClause} :
    3018 ∉ declCodesFfi stdlib ret params
      (some clauses) := by
  simp [declCodesFfi]

theorem declCodesFfi_some_empty {stdlib : Bool}
    {ret : FfiParamKind} {params : List FfiParam} :
    declCodesFfi stdlib ret params (some []) = [] := by
  simp [declCodesFfi]

/-- Contract malformedness is not waived for
    stdlib declarations, unlike XP3018. -/
theorem declCodesFfi_some_stdlib_same
    {ret : FfiParamKind} {params : List FfiParam}
    {clauses : List FfiClause} :
    declCodesFfi true ret params (some clauses) =
      declCodesFfi false ret params (some clauses) :=
  rfl

/-- One XP3017 per malformed clause: the code count
    is the malformed count. -/
theorem declCodesFfi_some_length {stdlib : Bool}
    {ret : FfiParamKind} {params : List FfiParam}
    {clauses : List FfiClause} :
    (declCodesFfi stdlib ret params
      (some clauses)).length =
      (clauses.filter
        (fun cl => !clauseOkFfi params cl)).length := by
  simp [declCodesFfi]

/-- Every contract code is XP3017. -/
theorem declCodesFfi_some_all_3017 {stdlib : Bool}
    {ret : FfiParamKind} {params : List FfiParam}
    {clauses : List FfiClause}
    {code : Nat}
    (h : code ∈ declCodesFfi stdlib ret params
      (some clauses)) :
    code = 3017 := by
  simp [declCodesFfi] at h
  obtain ⟨cl, -, rfl⟩ := h
  rfl

/-- A contract is silent exactly when every clause
    is well-formed. -/
theorem declCodesFfi_some_nil_iff {stdlib : Bool}
    {ret : FfiParamKind} {params : List FfiParam}
    {clauses : List FfiClause} :
    declCodesFfi stdlib ret params (some clauses) =
        [] ↔
      ∀ cl ∈ clauses, clauseOkFfi params cl = true := by
  simp [declCodesFfi, List.filter_eq_nil_iff]

/-- XP3017 occurs exactly when some clause is
    malformed. -/
theorem declCodesFfi_some_mem_3017_iff
    {stdlib : Bool} {ret : FfiParamKind}
    {params : List FfiParam}
    {clauses : List FfiClause} :
    3017 ∈ declCodesFfi stdlib ret params
        (some clauses) ↔
      ∃ cl ∈ clauses, clauseOkFfi params cl = false := by
  simp [declCodesFfi]

/-- Clause order is code order: appending contracts
    appends codes. -/
theorem declCodesFfi_some_append {stdlib : Bool}
    {ret : FfiParamKind} {params : List FfiParam}
    {a b : List FfiClause} :
    declCodesFfi stdlib ret params (some (a ++ b)) =
      declCodesFfi stdlib ret params (some a) ++
      declCodesFfi stdlib ret params (some b) := by
  simp [declCodesFfi, List.filter_append]

/-- A duplicate clause is judged twice: there is no
    de-duplication in the clause walk. -/
theorem declCodesFfi_some_dup {stdlib : Bool}
    {ret : FfiParamKind} {params : List FfiParam}
    {cl : FfiClause}
    (h : clauseOkFfi params cl = false) :
    declCodesFfi stdlib ret params (some [cl, cl]) =
      [3017, 3017] := by
  simp [declCodesFfi, h]

/-- The shape of a call argument that the call-site
    proof can see: a literal `null`, a literal `0`,
    a negative integer literal (the unary minus of a
    nonzero literal — `-0` is `other`), or anything
    else, whose value is not literal-provable. -/
inductive FfiArg where
  | nullLit
  | intZero
  | negIntLit
  | other
deriving DecidableEq, Repr

/-- The argument in a named parameter's position:
    parameters and arguments are zipped in order,
    first name match wins, a missing position is
    `none` and proves nothing. -/
def argOfFfi : List String → List FfiArg → String →
    Option FfiArg
  | [], _, _ => none
  | _ :: _, [], _ => none
  | n :: ns, a :: as, pn =>
      if n = pn then some a else argOfFfi ns as pn

theorem argOfFfi_head {n : String} {ns : List String}
    {a : FfiArg} {as : List FfiArg} :
    argOfFfi (n :: ns) (a :: as) n = some a := by
  simp [argOfFfi]

theorem argOfFfi_cons_of_ne {n pn : String}
    {ns : List String} {a : FfiArg} {as : List FfiArg}
    (h : n ≠ pn) :
    argOfFfi (n :: ns) (a :: as) pn =
      argOfFfi ns as pn := by
  simp [argOfFfi, h]

theorem argOfFfi_missing_args {ns : List String}
    {pn : String} :
    argOfFfi ns [] pn = none := by
  cases ns <;> simp [argOfFfi]

/-- Whether one clause is provably violated by the
    literal arguments at a call site.  Only
    `nonnull` and `length` are call-site checked. -/
def callClauseBadFfi (pnames : List String)
    (args : List FfiArg) (cl : FfiClause) : Bool :=
  if cl.name = "nonnull" then
    match cl.args with
    | [a] =>
        decide (argOfFfi pnames args a = some .nullLit ∨
          argOfFfi pnames args a = some .intZero)
    | _ => false
  else if cl.name = "length" then
    match cl.args with
    | [_, c] =>
        decide (argOfFfi pnames args c =
          some .negIntLit)
    | _ => false
  else
    false

theorem callClauseBadFfi_nonnull_iff
    {pnames : List String} {args : List FfiArg}
    {a : String} :
    callClauseBadFfi pnames args ⟨"nonnull", [a]⟩ =
        true ↔
      argOfFfi pnames args a = some .nullLit ∨
      argOfFfi pnames args a = some .intZero := by
  simp [callClauseBadFfi]

theorem callClauseBadFfi_length_iff
    {pnames : List String} {args : List FfiArg}
    {b c : String} :
    callClauseBadFfi pnames args ⟨"length", [b, c]⟩ =
        true ↔
      argOfFfi pnames args c = some .negIntLit := by
  simp [callClauseBadFfi]

/-- `nullable` admits the literal null that
    `nonnull` rejects: it is never call-site bad. -/
theorem callClauseBadFfi_nullable
    {pnames : List String} {args : List FfiArg}
    {cargs : List String} :
    callClauseBadFfi pnames args
      ⟨"nullable", cargs⟩ = false := by
  simp [callClauseBadFfi]

/-- No other clause family is call-site checked:
    owner, free, thread, callback and encoding are
    declaration-time decisions only. -/
theorem callClauseBadFfi_other {pnames : List String}
    {args : List FfiArg} {cl : FfiClause}
    (h : cl.name ≠ "nonnull" ∧ cl.name ≠ "length") :
    callClauseBadFfi pnames args cl = false := by
  simp [callClauseBadFfi, h.1, h.2]

/-- A computed or variable argument proves nothing:
    with every argument `other`, no clause is
    call-site bad. -/
theorem callClauseBadFfi_all_other
    {pnames : List String} {args : List FfiArg}
    {cl : FfiClause}
    (hargs : ∀ a ∈ args, a = .other) :
    callClauseBadFfi pnames args cl = false := by
  unfold callClauseBadFfi
  by_cases h1 : cl.name = "nonnull"
  · rw [ite_eq_left h1]
    cases hc : cl.args with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil =>
        simp only []
        rw [decide_eq_false_iff_not]
        rintro (h | h)
        · -- argOf is some other or none, never nullLit
          induction pnames generalizing args with
          | nil => simp [argOfFfi] at h
          | cons n ns ih =>
            cases args with
            | nil => simp [argOfFfi] at h
            | cons x xs =>
              by_cases hn : n = a
              · simp [argOfFfi, hn] at h
                rw [hargs x (by simp)] at h
                simp at h
              · exact ih (fun y hy =>
                  hargs y (List.mem_cons_of_mem x hy))
                  (by simpa [argOfFfi, hn] using h)
        · induction pnames generalizing args with
          | nil => simp [argOfFfi] at h
          | cons n ns ih =>
            cases args with
            | nil => simp [argOfFfi] at h
            | cons x xs =>
              by_cases hn : n = a
              · simp [argOfFfi, hn] at h
                rw [hargs x (by simp)] at h
                simp at h
              · exact ih (fun y hy =>
                  hargs y (List.mem_cons_of_mem x hy))
                  (by simpa [argOfFfi, hn] using h)
      | cons b rest => rfl
  · rw [ite_eq_right h1]
    by_cases h2 : cl.name = "length"
    · rw [ite_eq_left h2]
      cases hc : cl.args with
      | nil => rfl
      | cons b rest =>
        cases rest with
        | nil => rfl
        | cons c rest =>
          cases rest with
          | nil =>
            rw [decide_eq_false_iff_not]
            intro h
            induction pnames generalizing args with
            | nil => simp [argOfFfi] at h
            | cons n ns ih =>
              cases args with
              | nil => simp [argOfFfi] at h
              | cons x xs =>
                by_cases hn : n = c
                · simp [argOfFfi, hn] at h
                  rw [hargs x (by simp)] at h
                  simp at h
                · exact ih (fun y hy =>
                    hargs y (List.mem_cons_of_mem x hy))
                    (by simpa [argOfFfi, hn] using h)
          | cons d rest => rfl
    · rw [ite_eq_right h2]

/-- The call-site codes: one XP3017 per clause the
    literal arguments provably violate, in clause
    order. -/
def callCodesFfi (pnames : List String)
    (args : List FfiArg) (clauses : List FfiClause) :
    List Nat :=
  (clauses.filter
    (callClauseBadFfi pnames args)).map (fun _ => 3017)

theorem callCodesFfi_length {pnames : List String}
    {args : List FfiArg} {clauses : List FfiClause} :
    (callCodesFfi pnames args clauses).length =
      (clauses.filter
        (callClauseBadFfi pnames args)).length := by
  simp [callCodesFfi]

theorem callCodesFfi_all_3017 {pnames : List String}
    {args : List FfiArg} {clauses : List FfiClause}
    {code : Nat}
    (h : code ∈ callCodesFfi pnames args clauses) :
    code = 3017 := by
  simp [callCodesFfi] at h
  obtain ⟨cl, -, rfl⟩ := h
  rfl

theorem callCodesFfi_nil_iff {pnames : List String}
    {args : List FfiArg} {clauses : List FfiClause} :
    callCodesFfi pnames args clauses = [] ↔
      ∀ cl ∈ clauses,
        callClauseBadFfi pnames args cl = false := by
  simp [callCodesFfi, List.filter_eq_nil_iff]

theorem callCodesFfi_append {pnames : List String}
    {args : List FfiArg} {a b : List FfiClause} :
    callCodesFfi pnames args (a ++ b) =
      callCodesFfi pnames args a ++
      callCodesFfi pnames args b := by
  simp [callCodesFfi, List.filter_append]

/-- Whether a clause bars the extern from a child
    task: `thread(main)` or `thread(unsafe)`, one
    argument exactly. -/
def childClauseBadFfi (cl : FfiClause) : Bool :=
  decide (cl.name = "thread" ∧
    (cl.args = ["main"] ∨ cl.args = ["unsafe"]))

theorem childClauseBadFfi_iff {cl : FfiClause} :
    childClauseBadFfi cl = true ↔
      cl.name = "thread" ∧
      (cl.args = ["main"] ∨ cl.args = ["unsafe"]) := by
  simp [childClauseBadFfi]

theorem childClauseBadFfi_thread_safe :
    childClauseBadFfi ⟨"thread", ["safe"]⟩ = false := by
  decide

/-- A well-formed thread clause that bars a child is
    exactly `thread(main)` or `thread(unsafe)`: the
    gate and the malformedness check partition the
    well-formed values. -/
theorem childClauseBadFfi_of_ok {params : List FfiParam}
    {a : String}
    (hok : clauseOkFfi params ⟨"thread", [a]⟩ = true)
    (hbad : childClauseBadFfi ⟨"thread", [a]⟩ =
      false) :
    a = "safe" := by
  rw [clauseOkFfi_thread_iff] at hok
  simp [childClauseBadFfi] at hbad
  rcases hok with rfl | rfl | rfl
  · rfl
  · simp at hbad
  · simp at hbad

/-- The child-task codes for calling this extern
    from a child: waived for stdlib declarations;
    with a contract, one XP3017 per barring thread
    clause; with no contract, XP3018 exactly when
    the crossing is risky, for the undeclared
    thread-safety. -/
def childCodesFfi (stdlib : Bool) (ret : FfiParamKind)
    (params : List FfiParam)
    (contract : Option (List FfiClause)) : List Nat :=
  if stdlib then []
  else
    match contract with
    | none => if riskyFfi ret params then [3018] else []
    | some clauses =>
        (clauses.filter childClauseBadFfi).map
          (fun _ => 3017)

theorem childCodesFfi_stdlib {ret : FfiParamKind}
    {params : List FfiParam}
    {contract : Option (List FfiClause)} :
    childCodesFfi true ret params contract = [] := by
  simp [childCodesFfi]

theorem childCodesFfi_none_risky {ret : FfiParamKind}
    {params : List FfiParam}
    (h : riskyFfi ret params = true) :
    childCodesFfi false ret params none = [3018] := by
  simp [childCodesFfi, h]

theorem childCodesFfi_none_safe {ret : FfiParamKind}
    {params : List FfiParam}
    (h : riskyFfi ret params = false) :
    childCodesFfi false ret params none = [] := by
  simp [childCodesFfi, h]

/-- A contract with only `thread(safe)` — or no
    thread clause at all — admits the child call. -/
theorem childCodesFfi_some_nil_iff
    {ret : FfiParamKind} {params : List FfiParam}
    {clauses : List FfiClause} :
    childCodesFfi false ret params (some clauses) =
        [] ↔
      ∀ cl ∈ clauses, childClauseBadFfi cl = false := by
  simp [childCodesFfi, List.filter_eq_nil_iff]

theorem childCodesFfi_some_length {ret : FfiParamKind}
    {params : List FfiParam}
    {clauses : List FfiClause} :
    (childCodesFfi false ret params
      (some clauses)).length =
      (clauses.filter childClauseBadFfi).length := by
  simp [childCodesFfi]

theorem childCodesFfi_some_all_3017
    {ret : FfiParamKind} {params : List FfiParam}
    {clauses : List FfiClause} {code : Nat}
    (h : code ∈ childCodesFfi false ret params
      (some clauses)) :
    code = 3017 := by
  simp [childCodesFfi] at h
  obtain ⟨cl, -, rfl⟩ := h
  rfl

/-- Two barring thread clauses bar twice: the child
    walk does not de-duplicate either. -/
theorem childCodesFfi_two_thread {ret : FfiParamKind}
    {params : List FfiParam} :
    childCodesFfi false ret params
        (some [⟨"thread", ["main"]⟩,
          ⟨"thread", ["unsafe"]⟩]) =
      [3017, 3017] := by
  simp [childCodesFfi, childClauseBadFfi]

/-- The declaration and child XP3018s coincide: a
    risky contract-less extern warns at its
    declaration and again at a child call site, and
    in exactly the same circumstances. -/
theorem decl_child_3018_coincide {stdlib : Bool}
    {ret : FfiParamKind} {params : List FfiParam} :
    declCodesFfi stdlib ret params none =
      childCodesFfi stdlib ret params none := by
  cases stdlib <;> cases hr : riskyFfi ret params <;>
    simp [declCodesFfi, childCodesFfi, hr]

/- ── Linkage table ──────────────────────────────────

   Generated shapes against the real C++ analyser
   (tests/formal/check_ffi_linkage.py): each row is
   the exact diagnostic code list, in order, that
   the sema driver emits for the shape.  The
   callback-shape rows pin that only `pulse() -> int`
   crosses: a closure-typed parameter is XP2076 and
   draws no contract warning beside it. -/

def ffiLinkageTable :
    List (String × List Nat) := [
  ("ffi:noContractPtr", [3018]),
  ("ffi:noContractScalar", []),
  ("ffi:noContractRetPtr", [3018]),
  ("ffi:noContractStr", []),
  ("ffi:noContractCallback", [3018]),
  ("ffi:validContract", []),
  ("ffi:emptyContract", []),
  ("ffi:unknownClause", [3017]),
  ("ffi:nonnullUnknownParam", [3017]),
  ("ffi:nonnullScalarParam", [3017]),
  ("ffi:nonnullTwoArgs", [3017]),
  ("ffi:nullableStrOk", []),
  ("ffi:lengthUnknown", [3017]),
  ("ffi:lengthBufferScalar", [3017]),
  ("ffi:lengthCountPtr", [3017]),
  ("ffi:lengthOneArg", [3017]),
  ("ffi:lengthUsizeOk", []),
  ("ffi:lengthFloatBad", [3017]),
  ("ffi:ownerBad", [3017]),
  ("ffi:freeBad", [3017]),
  ("ffi:threadBad", [3017]),
  ("ffi:callbackBad", [3017]),
  ("ffi:callbackScopedNoCb", [3017]),
  ("ffi:callbackNoneNoCb", []),
  ("ffi:callbackScopedOk", []),
  ("ffi:callbackStoredOk", []),
  ("ffi:encodingBad", [3017]),
  ("ffi:twoBad", [3017, 3017]),
  ("ffi:dupOwnerOk", []),
  ("ffi:callNullNonnull", [3017]),
  ("ffi:callNegLength", [3017]),
  ("ffi:callNegZeroLength", []),
  ("ffi:callVarLength", []),
  ("ffi:callNullNullable", []),
  ("ffi:threadMainChild", [3017]),
  ("ffi:threadSafeChild", []),
  ("ffi:noContractScalarChild", []),
  ("ffi:twoThreadClausesChild", [3017, 3017]),
  ("ffi:threadMainTop", []),
  ("ffi:closureParamMasked", [2076])
]

theorem ffiLinkageTable_length :
    ffiLinkageTable.length = 40 := by decide

theorem ffiLinkageTable_keys_nodup :
    (ffiLinkageTable.map Prod.fst).Nodup := by
  decide

/-- Every code the FFI shapes emit is XP3017,
    XP3018 or the XP2076 callback-shape error, and
    each occurs; accepted shapes occur too. -/
theorem ffiLinkageTable_codes :
    (∀ row ∈ ffiLinkageTable,
      ∀ code ∈ row.2,
        code = 3017 ∨ code = 3018 ∨ code = 2076) ∧
    (∃ row ∈ ffiLinkageTable, 3017 ∈ row.2) ∧
    (∃ row ∈ ffiLinkageTable, 3018 ∈ row.2) ∧
    (∃ row ∈ ffiLinkageTable, 2076 ∈ row.2) ∧
    (∃ row ∈ ffiLinkageTable, row.2 = []) := by
  decide

end XPhageCore
