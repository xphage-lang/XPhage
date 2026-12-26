/- XPhage formal core — Linkage: ownership linkage and diagnostic state machine.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.Algo

namespace XPhageCore

/- ── Ownership linkage, diagnostic state machine,
   and parser progress ──

   Research grounding (ideas in XPhage's own form, no code
   copied): Pnueli, Siegel & Singerman, "Translation
   Validation", TACAS 1998 — rather than proving a translator
   correct once for all inputs, mechanically validate the
   artefact against the model decision by decision, with
   refinement as the stated relation.  Leroy, "Formal
   Verification of a Realistic Compiler", CACM 2009
   (CompCert), cited above, is the standard this does not
   meet: there is no proof that the C++ analyser refines
   this model on every program.  Jung et al., RustBelt,
   POPL 2018, and Weiss et al., Oxide, arXiv:1903.00982,
   cited above, ground the ownership discipline itself.
   Pratt, POPL 1973, cited above, grounds the parser shape
   whose progress is proved below.

   What this section adds: a decision table for the
   ownership block XP3001-XP3021: every combination of the
   modelled decision axes (qualifier flow, same-place call
   borrows, stored-borrow position, borrow-return origin,
   move/copy/borrow then use, loop move, iteration
   invalidation, write qualifier, capsule escape, loan
   liveness, trust-zone capability, task/Echo capture, FFI
   contract shape, placeholder origin, partial move), with
   the exact diagnostic codes, in order, that decision
   emits.  `tests/formal/check_ownership_linkage.py`, run
   by `make check-formal`, generates one program per row,
   runs the real C++ analyser (the zone analysis for
   XP3010-XP3014), and fails on any disagreement, on a key
   present on only one side, or if its flipped-expectation
   self-test is not caught.  The flow, pair, stored, and
   write rows are additionally proved below to agree with
   the abstract model's own decision functions
   (`flowDiag`, `ownPairDiag`, `storedOk`), so those rows
   are the model, not a transcription of the C++.

   The diagnostic state machine below (`ownDiagStep`) is
   the same machine as `semaStep` with each rejection
   naming its XP3xxx code (0 for the rejections that are
   not ownership diagnostics: duplicate or unknown
   binding, ending a borrow that is not live).  It is
   proved to accept exactly the steps `semaStep` accepts,
   and accepted sequences from an invariant state satisfy
   the all-inputs soundness statement: aliasing-XOR-
   mutability throughout, a moved binding's read/move
   rejected as XP3001 at every position, a live binding
   readable, and a mutable borrow unique among live
   borrows of its origin.

   Parser progress (`parser_progress`): on every token
   list, every successful expression, statement, block,
   and declaration parse strictly advances and leaves a
   suffix of its input; the statement-list and
   declaration-list parsers never go backwards and leave
   suffix remainders; failure is exactly `none`, a
   definite error.  There is no successful-but-stuck
   parse, so no list loop in the fragment can spin without
   consuming input.

   Honest scope.  The table is exhaustive over the stated
   finite axes, realised by one generated program shape per
   combination; it is not exhaustive over all programs, and
   shapes reaching the same decision by other routes (deeper
   place paths, generics, closures capturing borrows,
   summaries, multi-file zone crossings) are covered only
   by the corpora and golden tests.  The state machine
   models one binding table with live/moved state and live
   borrows; place paths, branch joins, loop depth, loan
   origins and region inference are the earlier cores, not
   this one.  Parser progress is about the modelled
   fragment (postfix call/index/member/`?`, generics and
   the rest of the declaration grammar are not in it), and
   says nothing about the C++ parser beyond the corpus and
   table refinement already pinned.  No whole-language or
   Rust-level claim is made; the limitations section
   stays. -/

/-- The ownership decision table: one row per combination
    of the modelled axes, keyed `family:axis:...`, with the
    diagnostic codes that decision emits, in order (empty:
    accepted).  Checked against the real C++ analyser by
    `tests/formal/check_ownership_linkage.py`. -/
def ownLinkageTable : List (String × List Nat) := [
  ("flow:plain:plain", []),
  ("flow:plain:own", []),
  ("flow:plain:ref", []),
  ("flow:plain:mut_ref", []),
  ("flow:own:plain", []),
  ("flow:own:own", []),
  ("flow:own:ref", [3006]),
  ("flow:own:mut_ref", [3006]),
  ("flow:ref:plain", []),
  ("flow:ref:own", []),
  ("flow:ref:ref", []),
  ("flow:ref:mut_ref", []),
  ("flow:mut_ref:plain", []),
  ("flow:mut_ref:own", []),
  ("flow:mut_ref:ref", [3003]),
  ("flow:mut_ref:mut_ref", []),
  ("pair:own:own", [3002]),
  ("pair:own:ref", [3002]),
  ("pair:own:mut_ref", [3002]),
  ("pair:ref:own", [3002]),
  ("pair:ref:ref", []),
  ("pair:ref:mut_ref", [3002]),
  ("pair:mut_ref:own", [3002]),
  ("pair:mut_ref:ref", [3002]),
  ("pair:mut_ref:mut_ref", [3002]),
  ("stored:field:plain", []),
  ("stored:field:own", []),
  ("stored:field:ref", [3007]),
  ("stored:field:mut_ref", [3007]),
  ("stored:vec:plain", []),
  ("stored:vec:own", []),
  ("stored:vec:ref", [3007]),
  ("stored:vec:mut_ref", [3007]),
  ("stored:closure:plain", []),
  ("stored:closure:own", []),
  ("stored:closure:ref", []),
  ("stored:closure:mut_ref", []),
  ("return:local:ref", [3005]),
  ("return:local:mut_ref", [3005]),
  ("return:plainParam:ref", [3005]),
  ("return:plainParam:mut_ref", [3005]),
  ("return:ownParam:ref", [3005]),
  ("return:ownParam:mut_ref", [3005]),
  ("return:refParam:ref", []),
  ("return:refParam:mut_ref", [3003]),
  ("return:mutRefParam:ref", []),
  ("return:mutRefParam:mut_ref", []),
  ("moveseq:move:read", [3001]),
  ("moveseq:move:move", [3001]),
  ("moveseq:move:push", [3001]),
  ("moveseq:move:reinitRead", []),
  ("moveseq:copy:read", []),
  ("moveseq:copy:move", []),
  ("moveseq:copy:push", []),
  ("moveseq:copy:reinitRead", []),
  ("moveseq:borrow:read", []),
  ("moveseq:borrow:move", []),
  ("moveseq:borrow:push", []),
  ("moveseq:borrow:reinitRead", []),
  ("moveseq:none:read", []),
  ("moveseq:none:move", []),
  ("moveseq:none:push", []),
  ("moveseq:none:reinitRead", []),
  ("loopmove:outside:noReassign", [3004]),
  ("loopmove:outside:reassign", [3004]),
  ("loopmove:inside:noReassign", []),
  ("loopmove:inside:reassign", []),
  ("iter:same:push", [3008]),
  ("iter:same:assign", [3008]),
  ("iter:same:move", [3008]),
  ("iter:same:read", []),
  ("iter:other:push", []),
  ("iter:other:assign", []),
  ("iter:other:move", [3004]),
  ("iter:other:read", []),
  ("write:plain:push", []),
  ("write:plain:len", []),
  ("write:own:push", []),
  ("write:own:len", []),
  ("write:ref:push", [3003]),
  ("write:ref:len", []),
  ("write:mut_ref:push", []),
  ("write:mut_ref:len", []),
  ("capsule:agg:outside", [3009]),
  ("capsule:agg:inside", []),
  ("capsule:scalar:outside", []),
  ("capsule:scalar:inside", []),
  ("loan:live:same:direct", [3020]),
  ("loan:live:same:chain", [3020]),
  ("loan:live:other:direct", []),
  ("loan:live:other:chain", []),
  ("loan:dead:same:direct", []),
  ("loan:dead:same:chain", []),
  ("loan:dead:other:direct", []),
  ("loan:dead:other:chain", []),
  ("zone:extern:logic", [3010]),
  ("zone:extern:ui", [3010]),
  ("zone:extern:engine", []),
  ("zone:unsafe:logic", [3011, 3011]),
  ("zone:unsafe:ui", [3011, 3011]),
  ("zone:unsafe:engine", []),
  ("zone:bypass:logic", [3012]),
  ("zone:bypass:ui", [3012]),
  ("zone:bypass:engine", []),
  ("zone:toplevel:logic", [3013]),
  ("zone:toplevel:ui", [3013]),
  ("zone:toplevel:engine", []),
  ("zone:mutrefReturn:logic", [3014]),
  ("zone:mutrefReturn:ui", [3014, 3014]),
  ("zone:mutrefReturn:engine", []),
  ("zone:mutrefParam:logic", []),
  ("zone:mutrefParam:ui", [3014]),
  ("zone:mutrefParam:engine", []),
  ("zone:flux:logic", []),
  ("zone:flux:ui", []),
  ("zone:flux:engine", []),
  ("task:task:mutGlobal", [3015, 3015]),
  ("task:task:scalarLocal", []),
  ("task:task:mutRefParam", [3016, 3016]),
  ("task:task:aggLocalMutate", [3019]),
  ("task:task:aggLocalRead", []),
  ("task:echo:mutGlobal", [3015, 3015]),
  ("task:echo:scalarLocal", []),
  ("task:echo:mutRefParam", [3016, 3016]),
  ("task:echo:aggLocalMutate", [3019]),
  ("task:echo:aggLocalRead", []),
  ("ffi:good:ptr", []),
  ("ffi:badOwner:ptr", [3017]),
  ("ffi:badNonnull:ptr", [3017]),
  ("ffi:badLength:ptr", [3017]),
  ("ffi:none:ptr", [3018]),
  ("ffi:none:noptr", []),
  ("placeholder:localLoan:store", [3021]),
  ("placeholder:localLoan:read", []),
  ("placeholder:paramRef:store", []),
  ("placeholder:paramRef:read", []),
  ("partial:movedField", [3001]),
  ("partial:sibling", []),
  ("partial:whole", [3001])
]

set_option maxRecDepth 8192 in
theorem ownLinkageTable_length :
    ownLinkageTable.length = 139 := by decide

set_option maxRecDepth 8192 in
theorem ownLinkageTable_keys_nodup :
    (ownLinkageTable.map Prod.fst).Nodup := by decide

set_option maxRecDepth 8192 in
/-- Every ownership code XP3001-XP3021 is actually emitted
    by some row, so none is silently dropped from the
    table. -/
theorem ownLinkageTable_covers_block :
    ∀ code ∈ [3001, 3002, 3003, 3004, 3005, 3006, 3007,
        3008, 3009, 3010, 3011, 3012, 3013, 3014, 3015,
        3016, 3017, 3018, 3019, 3020, 3021],
      ∃ row ∈ ownLinkageTable, code ∈ row.2 := by
  decide

set_option maxRecDepth 8192 in
/-- No row emits a code outside the ownership block. -/
theorem ownLinkageTable_codes_in_block :
    ∀ row ∈ ownLinkageTable, ∀ code ∈ row.2,
      3001 ≤ code ∧ code ≤ 3021 := by
  decide

def qualName : Qual → String
  | .plain => "plain"
  | .own => "own"
  | .ref => "ref"
  | .mutRef => "mut_ref"

def ownLinkageLookup (key : String) : Option (List Nat) :=
  ownLinkageTable.lookup key

set_option maxRecDepth 8192 in
/-- The flow rows are exactly the model's qualifier-flow
    diagnostic (`flowDiag`), for every want/source pair. -/
theorem ownLinkageTable_flow (want src : Qual) :
    ownLinkageLookup
        ("flow:" ++ qualName want ++ ":" ++ qualName src) =
      some (flowDiag want src).toList := by
  cases want <;> cases src <;> decide

/-- The same-place call-borrow decision: XP3002 unless both
    borrows are shared. -/
def ownPairDiag (a b : Qual) : List Nat :=
  if a = .ref ∧ b = .ref then [] else [3002]

set_option maxRecDepth 8192 in
theorem ownLinkageTable_pair (a b : Qual)
    (ha : a ≠ .plain) (hb : b ≠ .plain) :
    ownLinkageLookup
        ("pair:" ++ qualName a ++ ":" ++ qualName b) =
      some (ownPairDiag a b) := by
  cases a <;> cases b <;> simp_all <;> decide

set_option maxRecDepth 8192 in
/-- The stored-borrow rows are exactly `storedOk` on the
    modelled type shapes: a borrow in a field or generic
    argument is XP3007, the same borrow as a closure
    parameter is at a boundary and accepted. -/
theorem ownLinkageTable_stored (q : Qual) :
    (ownLinkageLookup ("stored:field:" ++ qualName q) =
      some (if storedOk (.field (match q with
        | .ref => OwnTy.refOf .scalar
        | .mutRef => OwnTy.mutRefOf .scalar
        | .own => OwnTy.ownOf .scalar
        | .plain => OwnTy.scalar)) then [] else [3007])) ∧
    (ownLinkageLookup ("stored:closure:" ++ qualName q) =
      some []) := by
  cases q <;> simp only [storedOk, qualName] <;> decide

set_option maxRecDepth 8192 in
/-- The write rows: writing through a `ref` is XP3003,
    reading through any qualifier is accepted. -/
theorem ownLinkageTable_write (q : Qual) :
    ownLinkageLookup ("write:" ++ qualName q ++ ":push") =
      some (if q = .ref then [3003] else []) ∧
    ownLinkageLookup ("write:" ++ qualName q ++ ":len") =
      some [] := by
  cases q <;> decide


/-- The ownership state machine with its diagnostic: the
    same transitions as `semaStep`, but a rejection names
    its code — XP3001 use/move of a moved binding, XP3002
    borrow conflict, XP3003 write or upgrade through a
    `ref`, XP3005 borrow return of non-parameter storage,
    XP3006 borrowed storage into `own`, XP3007 stored
    borrow, XP3008 move while borrowed, XP3020 write or
    reinitialise while a loan is live.  Code 0 marks the
    rejections that are not ownership diagnostics in the
    real analyser either (duplicate declaration, unknown
    binding, ending a borrow that is not live): they are
    name-resolution or internal errors, recorded here as
    0 rather than dressed as an XP3xxx code. -/
def ownDiagStep (st : SemaState) : SemaOp → Except Nat SemaState
  | .declare id qual isParam origin =>
      if semaLookup st id = none then
        .ok { st with
          bindings :=
            (id, ⟨qual, true, isParam, origin⟩) :: st.bindings }
      else .error 0
  | .read id =>
      match semaLookup st id with
      | some b => if b.live then .ok st else .error 3001
      | none => .error 0
  | .copyPlain id =>
      match semaLookup st id with
      | some b => if b.live then .ok st else .error 3001
      | none => .error 0
  | .write id =>
      match semaLookup st id with
      | some b =>
          if b.live && b.qual != .ref &&
              !(anyBorrowOf id st.borrows) then
            .ok st
          else
            .error (if !b.live then 3001
              else if b.qual = .ref then 3003 else 3020)
      | none => .error 0
  | .moveOwn id =>
      match semaLookup st id with
      | some b =>
          if b.live && flowOk .own b.qual &&
              b.origin = none &&
              !(anyBorrowOf id st.borrows) then
            .ok { st with
              bindings :=
                (id, { b with live := false }) :: st.bindings }
          else
            .error (if !b.live then 3001
              else if !(flowOk .own b.qual) ||
                  !(b.origin = none) then 3006
              else 3008)
      | none => .error 0
  | .borrowShared id =>
      match semaLookup st id with
      | some b =>
          if b.live &&
              !(anyMutBorrowOf (semaOrigin id b) st.borrows) then
            .ok { st with
              borrows := (semaOrigin id b, false) :: st.borrows }
          else .error (if !b.live then 3001 else 3002)
      | none => .error 0
  | .borrowMut id =>
      match semaLookup st id with
      | some b =>
          if b.live && flowOk .mutRef b.qual &&
              !(anyBorrowOf (semaOrigin id b) st.borrows) then
            .ok { st with
              borrows := (semaOrigin id b, true) :: st.borrows }
          else
            .error (if !b.live then 3001
              else if !(flowOk .mutRef b.qual) then 3003
              else 3002)
      | none => .error 0
  | .endBorrow origin mutable =>
      if (origin, mutable) ∈ st.borrows then
        .ok { st with
          borrows := st.borrows.erase (origin, mutable) }
      else .error 0
  | .returnBorrow id =>
      match semaLookup st id with
      | some b =>
          if b.live && b.isParam &&
              (b.qual == .ref || b.qual == .mutRef) then
            .ok st
          else .error (if !b.live then 3001 else 3005)
      | none => .error 0
  | .storeBorrow ty =>
      if storedOk ty then .ok st else .error 3007
  | .reinit id =>
      match semaLookup st id with
      | some b =>
          if !(anyBorrowOf id st.borrows) then
            .ok { st with
              bindings :=
                (id, { b with live := true }) :: st.bindings }
          else .error 3020
      | none => .error 0

/-- The diagnostic machine accepts exactly the steps the
    ownership checker accepts, to the same state: the
    codes are a refinement of the rejection, never a
    different decision. -/
theorem ownDiagStep_ok_iff {st st' : SemaState} {op : SemaOp} :
    ownDiagStep st op = .ok st' ↔ semaStep st op = some st' := by
  cases op <;>
    simp only [ownDiagStep, semaStep] <;>
    split <;> simp_all <;>
    split <;> simp_all <;>
    split <;> simp_all

/-- Every rejection code is an ownership code or the
    recorded non-ownership 0. -/
theorem ownDiagStep_error_code {st : SemaState} {op : SemaOp}
    {c : Nat} (h : ownDiagStep st op = .error c) :
    c ∈ [0, 3001, 3002, 3003, 3005, 3006, 3007, 3008, 3020] := by
  cases op <;>
    simp only [ownDiagStep] at h <;>
    (try split at h) <;> (try simp_all) <;>
    (try split at h) <;> (try simp_all) <;>
    (try split at h) <;> (try simp_all) <;>
    (try split at h) <;> simp_all

/-- A moved binding is rejected, by name, on read and on
    a second move: use-after-move and double-move are
    XP3001 in every state, not just in the corpus. -/
theorem ownDiagStep_moved {st : SemaState} {id : Nat}
    {b : SemaBinding} (hLook : semaLookup st id = some b)
    (hMoved : b.live = false) :
    ownDiagStep st (.read id) = .error 3001 ∧
    ownDiagStep st (.moveOwn id) = .error 3001 ∧
    ownDiagStep st (.write id) = .error 3001 ∧
    ownDiagStep st (.borrowShared id) = .error 3001 ∧
    ownDiagStep st (.borrowMut id) = .error 3001 := by
  simp [ownDiagStep, hLook, hMoved]

/-- A live binding can always be read: acceptance never
    strands a live value. -/
theorem ownDiagStep_live_read {st : SemaState} {id : Nat}
    {b : SemaBinding} (hLook : semaLookup st id = some b)
    (hLive : b.live = true) :
    ownDiagStep st (.read id) = .ok st := by
  simp [ownDiagStep, hLook, hLive]

/-- Running a concatenation splits at the join: every
    step of an accepted sequence was itself accepted from
    the state the prefix reached. -/
theorem semaRun_append {ops₁ ops₂ : List SemaOp}
    {st st' : SemaState}
    (h : semaRun (ops₁ ++ ops₂) st = some st') :
    ∃ stMid, semaRun ops₁ st = some stMid ∧
      semaRun ops₂ stMid = some st' := by
  induction ops₁ generalizing st with
  | nil => exact ⟨st, rfl, h⟩
  | cons op ops₁ ih =>
      simp only [List.cons_append, semaRun] at h
      cases hStep : semaStep st op with
      | none => rw [hStep] at h; cases h
      | some stNext =>
          rw [hStep] at h
          obtain ⟨stMid, hPre, hPost⟩ := ih h
          exact ⟨stMid, by simp [semaRun, hStep, hPre], hPost⟩

/-- No step of an accepted sequence is a diagnostic
    rejection: in particular no accepted sequence contains
    a use-after-move, a second mutable borrow, or a write
    through a `ref`, at any position. -/
theorem ownRun_no_rejected_step {pre post : List SemaOp}
    {op : SemaOp} {st st' : SemaState}
    (h : semaRun (pre ++ op :: post) st = some st') :
    ∃ stMid stNext, semaRun pre st = some stMid ∧
      ownDiagStep stMid op = .ok stNext := by
  obtain ⟨stMid, hPre, hRest⟩ := semaRun_append h
  simp only [semaRun] at hRest
  cases hStep : semaStep stMid op with
  | none => rw [hStep] at hRest; cases hRest
  | some stNext =>
      exact ⟨stMid, stNext, hPre,
        ownDiagStep_ok_iff.mpr hStep⟩

/-- All-inputs soundness of the ownership state machine.
    From an invariant state, every accepted sequence ends
    in a state where aliasing-XOR-mutability holds, every
    mutable borrow is the only live borrow of its origin,
    every live binding is readable, and every moved
    binding's read and second move are XP3001.  What is
    not modelled is stated in the section header: place
    paths, branch joins, loop depth, loan origins and
    regions are the earlier cores. -/
theorem ownRun_sound (ops : List SemaOp) {st st' : SemaState}
    (hInv : NoMutAlias st.borrows)
    (hRun : semaRun ops st = some st') :
    NoMutAlias st'.borrows ∧
    (∀ x ∈ st'.borrows, x.2 = true →
      ∀ y ∈ st'.borrows, y.1 = x.1 → y = x) ∧
    (∀ (id : Nat) (b : SemaBinding),
      semaLookup st' id = some b →
      (b.live = true → ownDiagStep st' (.read id) = .ok st') ∧
      (b.live = false →
        ownDiagStep st' (.read id) = .error 3001 ∧
        ownDiagStep st' (.moveOwn id) = .error 3001)) := by
  have hInv' := ownRun_preserves ops hInv hRun
  refine ⟨hInv', ?_, ?_⟩
  · intro x hx hxMut y hy hyOrigin
    cases hInv' x hx y hy hyOrigin.symm with
    | inl h => exact h.symm
    | inr h => rw [hxMut] at h; cases h.1
  · intro id b hLook
    constructor
    · intro hLive; exact ownDiagStep_live_read hLook hLive
    · intro hMoved
      have := ownDiagStep_moved hLook hMoved
      exact ⟨this.1, this.2.1⟩


/-- A remainder is a suffix of its input. -/
def TokSuffix (rest toks : List FrontTok) : Prop :=
  ∃ pre, toks = pre ++ rest

theorem TokSuffix.length_le {rest toks : List FrontTok}
    (h : TokSuffix rest toks) : rest.length ≤ toks.length := by
  obtain ⟨pre, rfl⟩ := h
  simp

theorem TokSuffix.cons {t : FrontTok} {rest toks : List FrontTok}
    (h : TokSuffix rest toks) : TokSuffix rest (t :: toks) := by
  obtain ⟨pre, rfl⟩ := h
  exact ⟨t :: pre, rfl⟩

theorem TokSuffix.trans {a b c : List FrontTok}
    (h₁ : TokSuffix a b) (h₂ : TokSuffix b c) :
    TokSuffix a c := by
  obtain ⟨pre₁, rfl⟩ := h₁
  obtain ⟨pre₂, rfl⟩ := h₂
  exact ⟨pre₂ ++ pre₁, by simp [List.append_assoc]⟩

/-- Expression-parser progress, by fuel induction on both
    halves of the Pratt loop at once: a successful
    `parseExprF` strictly advances (its remainder is a
    shorter suffix), and a successful `parseContinueF`
    never goes backwards.  Failure is `none`, a definite
    error; there is no partial result to get stuck on. -/
theorem parseExpr_progress_aux : ∀ fuel : Nat,
    (∀ (minPrec : Nat) (toks : List FrontTok) (e : FrontExpr)
        (rest : List FrontTok),
      parseExprF fuel minPrec toks = some (e, rest) →
      rest.length < toks.length ∧ TokSuffix rest toks) ∧
    (∀ (minPrec : Nat) (e : FrontExpr) (toks : List FrontTok)
        (e' : FrontExpr) (rest : List FrontTok),
      parseContinueF fuel minPrec e toks = some (e', rest) →
      rest.length ≤ toks.length ∧ TokSuffix rest toks) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro minPrec toks e rest h
        simp [parseExprF] at h
      · intro minPrec e toks e' rest h
        simp only [parseContinueF] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
  | succ fuel ih =>
      obtain ⟨ihExpr, ihCont⟩ := ih
      constructor
      · intro minPrec toks e rest h
        cases toks with
        | nil => simp [parseExprF] at h
        | cons t toks =>
            cases t with
            | intLit s sfx =>
                by_cases hsfx : sfx = ""
                · subst hsfx
                  simp only [parseExprF] at h
                  obtain ⟨hlen, hsuf⟩ := ihCont _ _ _ _ _ h
                  exact ⟨by simp; omega, hsuf.cons⟩
                · simp [parseExprF, hsfx] at h
            | floatLit s sfx =>
                simp only [parseExprF] at h
                obtain ⟨hlen, hsuf⟩ := ihCont _ _ _ _ _ h
                exact ⟨by simp; omega, hsuf.cons⟩
            | stringLit s =>
                simp only [parseExprF] at h
                obtain ⟨hlen, hsuf⟩ := ihCont _ _ _ _ _ h
                exact ⟨by simp; omega, hsuf.cons⟩
            | ident s =>
                simp only [parseExprF] at h
                obtain ⟨hlen, hsuf⟩ := ihCont _ _ _ _ _ h
                exact ⟨by simp; omega, hsuf.cons⟩
            | op o =>
                by_cases ho : o = "-" ∨ o = "!" ∨ o = "~" ∨ o = "("
                · rcases ho with rfl | rfl | rfl | rfl
                  · simp only [parseExprF] at h
                    cases hInner : parseExprF fuel 14 toks with
                    | none => simp [hInner] at h
                    | some p =>
                        obtain ⟨e₁, rest₁⟩ := p
                        simp only [hInner] at h
                        obtain ⟨hlen₁, hsuf₁⟩ :=
                          ihExpr _ _ _ _ hInner
                        obtain ⟨hlen, hsuf⟩ := ihCont _ _ _ _ _ h
                        exact ⟨by simp; omega,
                          (hsuf.trans hsuf₁).cons⟩
                  · simp only [parseExprF] at h
                    cases hInner : parseExprF fuel 14 toks with
                    | none => simp [hInner] at h
                    | some p =>
                        obtain ⟨e₁, rest₁⟩ := p
                        simp only [hInner] at h
                        obtain ⟨hlen₁, hsuf₁⟩ :=
                          ihExpr _ _ _ _ hInner
                        obtain ⟨hlen, hsuf⟩ := ihCont _ _ _ _ _ h
                        exact ⟨by simp; omega,
                          (hsuf.trans hsuf₁).cons⟩
                  · simp only [parseExprF] at h
                    cases hInner : parseExprF fuel 14 toks with
                    | none => simp [hInner] at h
                    | some p =>
                        obtain ⟨e₁, rest₁⟩ := p
                        simp only [hInner] at h
                        obtain ⟨hlen₁, hsuf₁⟩ :=
                          ihExpr _ _ _ _ hInner
                        obtain ⟨hlen, hsuf⟩ := ihCont _ _ _ _ _ h
                        exact ⟨by simp; omega,
                          (hsuf.trans hsuf₁).cons⟩
                  · simp only [parseExprF] at h
                    cases hInner : parseExprF fuel 0 toks with
                    | none => simp [hInner] at h
                    | some p =>
                        obtain ⟨e₁, rest₁⟩ := p
                        cases rest₁ with
                        | nil => simp [hInner] at h
                        | cons t₁ rest₂ =>
                            cases t₁ with
                            | op o₁ =>
                                by_cases ho₁ : o₁ = ")"
                                · subst ho₁
                                  simp only [hInner] at h
                                  obtain ⟨hlen₁, hsuf₁⟩ :=
                                    ihExpr _ _ _ _ hInner
                                  obtain ⟨hlen, hsuf⟩ :=
                                    ihCont _ _ _ _ _ h
                                  refine ⟨by simp at hlen₁ ⊢; omega,
                                    ?_⟩
                                  have hRParen :
                                      TokSuffix rest₂
                                        (FrontTok.op ")" ::
                                          rest₂) :=
                                    ⟨[FrontTok.op ")"], rfl⟩
                                  exact (hsuf.trans
                                    (hRParen.trans hsuf₁)).cons
                                · simp [hInner, ho₁] at h
                            | ident s => simp [hInner] at h
                            | keyword s => simp [hInner] at h
                            | intLit s sfx => simp [hInner] at h
                            | floatLit s sfx => simp [hInner] at h
                            | stringLit s => simp [hInner] at h
                            | fstringLit s => simp [hInner] at h
                            | charLit n => simp [hInner] at h
                            | link => simp [hInner] at h
                            | error c => simp [hInner] at h
                            | eof => simp [hInner] at h
                · simp only [parseExprF] at h
                  split at h <;> simp_all
            | keyword s => simp [parseExprF] at h
            | fstringLit s => simp [parseExprF] at h
            | charLit n => simp [parseExprF] at h
            | link => simp [parseExprF] at h
            | error c => simp [parseExprF] at h
            | eof => simp [parseExprF] at h
      · intro minPrec e toks e' rest h
        cases toks with
        | nil =>
            simp only [parseContinueF] at h
            injection h with h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
        | cons t toks =>
            cases t with
            | op o =>
                simp only [parseContinueF] at h
                split at h
                · injection h with h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                  exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
                · split at h
                  · split at h
                    · injection h with h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                      exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
                    · cases hRhs :
                          parseExprF fuel (frontPrec o - 1) toks with
                      | none => simp [hRhs] at h
                      | some p =>
                          obtain ⟨rhs, rest₁⟩ := p
                          simp only [hRhs] at h
                          obtain ⟨hlen₁, hsuf₁⟩ :=
                            ihExpr _ _ _ _ hRhs
                          obtain ⟨hlen, hsuf⟩ :=
                            ihCont _ _ _ _ _ h
                          exact ⟨by simp; omega,
                            (hsuf.trans hsuf₁).cons⟩
                  · split at h
                    · injection h with h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                      exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
                    · cases hRhs :
                          parseExprF fuel (frontPrec o) toks with
                      | none => simp [hRhs] at h
                      | some p =>
                          obtain ⟨rhs, rest₁⟩ := p
                          simp only [hRhs] at h
                          obtain ⟨hlen₁, hsuf₁⟩ :=
                            ihExpr _ _ _ _ hRhs
                          obtain ⟨hlen, hsuf⟩ :=
                            ihCont _ _ _ _ _ h
                          exact ⟨by simp; omega,
                            (hsuf.trans hsuf₁).cons⟩
            | ident s =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | keyword s =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | intLit s sfx =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | floatLit s sfx =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | stringLit s =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | fstringLit s =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | charLit n =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | link =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | error c =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | eof =>
                simp only [parseContinueF] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩

/-- Every successful expression parse, at any fuel and
    minimum precedence, strictly advances. -/
theorem parseExprF_progress {fuel minPrec : Nat}
    {toks : List FrontTok} {e : FrontExpr}
    {rest : List FrontTok}
    (h : parseExprF fuel minPrec toks = some (e, rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks :=
  (parseExpr_progress_aux fuel).1 minPrec toks e rest h

/-- The Pratt loop never goes backwards. -/
theorem parseContinueF_progress {fuel minPrec : Nat}
    {e e' : FrontExpr} {toks rest : List FrontTok}
    (h : parseContinueF fuel minPrec e toks = some (e', rest)) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks :=
  (parseExpr_progress_aux fuel).2 minPrec e toks e' rest h

theorem dropSemi_suffix (toks : List FrontTok) :
    TokSuffix (dropSemi toks) toks ∧
    (dropSemi toks).length ≤ toks.length := by
  cases toks with
  | nil => exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
  | cons t toks =>
      cases t with
      | op o =>
          by_cases ho : o = ";"
          · subst ho
            constructor
            · exact ⟨[FrontTok.op ";"], rfl⟩
            · simp [dropSemi]
          · have hDrop : dropSemi (FrontTok.op o :: toks) =
                FrontTok.op o :: toks := by
              simp [dropSemi, ho]
            rw [hDrop]
            exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | ident s =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | keyword s =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | intLit s sfx =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | floatLit s sfx =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | stringLit s =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | fstringLit s =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | charLit n =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | link =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | error c =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
      | eof =>
          simp only [dropSemi]
          exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩

theorem parseExprF_nil {fuel minPrec : Nat} :
    parseExprF fuel minPrec [] = none := by
  cases fuel <;> simp [parseExprF]

theorem parseExprF_keyword {fuel minPrec : Nat} {k : String}
    {toks : List FrontTok} :
    parseExprF fuel minPrec (FrontTok.keyword k :: toks) =
      none := by
  cases fuel <;> simp [parseExprF]

/-- Statement/block parser progress, by fuel induction on
    all three halves at once: a successful statement or
    block parse strictly advances, a successful statement
    list parse never goes backwards, and every remainder
    is a suffix of its input.  Together with
    `parseExprF_progress` this is the no-stuck-parser
    statement for the modelled fragment: each iteration
    of the statement list consumes at least one token or
    the parse fails with `none`, a definite error. -/
theorem parseStmt_progress_aux : ∀ fuel : Nat,
    (∀ (toks : List FrontTok) (stmt : FrontStmt)
        (rest : List FrontTok),
      parseStmtF fuel toks = some (stmt, rest) →
      rest.length < toks.length ∧ TokSuffix rest toks) ∧
    (∀ (toks : List FrontTok) (stmts : List FrontStmt)
        (rest : List FrontTok),
      parseStmtsF fuel toks = some (stmts, rest) →
      rest.length ≤ toks.length ∧ TokSuffix rest toks) ∧
    (∀ (toks : List FrontTok) (stmts : List FrontStmt)
        (rest : List FrontTok),
      parseBlockF fuel toks = some (stmts, rest) →
      rest.length < toks.length ∧ TokSuffix rest toks) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> intro toks a rest h <;>
        simp [parseStmtF, parseStmtsF, parseBlockF] at h
  | succ fuel ih =>
      obtain ⟨ihStmt, ihStmts, ihBlock⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · -- statement
        intro toks stmt rest h
        cases toks with
        | nil =>
            rw [parseStmtF.eq_8] at h
            · simp [parseExprF_nil] at h
            · intro name rest₁ hEq; simp at hEq
            · intro rest₁ hEq; simp at hEq
            · intro rest₁ hEq; simp at hEq
            · intro rest₁ hEq; simp at hEq
            · intro rest₁ hEq; simp at hEq
        | cons t toks =>
            cases t with
            | keyword k =>
                by_cases hk : k = "shadow" ∨ k = "return" ∨
                    k = "beam" ∨ k = "if" ∨ k = "while"
                · rcases hk with rfl | rfl | rfl | rfl | rfl
                  · -- shadow
                    cases toks with
                    | nil =>
                        rw [parseStmtF.eq_8] at h
                        · simp [parseExprF_keyword] at h
                        · intro name rest₁ hEq; simp at hEq
                        · intro rest₁ hEq
                          injection hEq with hEq _
                          injection hEq with hEq
                          simp at hEq
                        · intro rest₁ hEq
                          injection hEq with hEq _
                          injection hEq with hEq
                          simp at hEq
                        · intro rest₁ hEq
                          injection hEq with hEq _
                          injection hEq with hEq
                          simp at hEq
                        · intro rest₁ hEq
                          injection hEq with hEq _
                          injection hEq with hEq
                          simp at hEq
                    | cons t₂ toks₂ =>
                        cases t₂ with
                        | ident name =>
                            cases toks₂ with
                            | nil =>
                                rw [parseStmtF.eq_3] at h
                                · injection h with h
                                  obtain ⟨rfl, rfl⟩ :=
                                    Prod.mk.inj h
                                  obtain ⟨hsuf, hlen⟩ :=
                                    dropSemi_suffix []
                                  exact ⟨by
                                    simp only [List.length_cons,
                                      List.length_nil] at hlen ⊢
                                    omega, hsuf.cons.cons⟩
                                · intro rest₁ hEq; simp at hEq
                            | cons t₃ toks₃ =>
                                cases t₃ with
                                | op o =>
                                    by_cases ho : o = "="
                                    · subst ho
                                      rw [parseStmtF.eq_2] at h
                                      cases hSub :
                                          parseExprF fuel 0
                                            toks₃ with
                                      | none =>
                                          simp [hSub] at h
                                      | some p =>
                                          obtain ⟨e, rest₁⟩ := p
                                          simp only [hSub] at h
                                          injection h with h
                                          obtain ⟨rfl, rfl⟩ :=
                                            Prod.mk.inj h
                                          obtain ⟨hlen₁, hsuf₁⟩ :=
                                            parseExprF_progress
                                              hSub
                                          obtain ⟨hsuf, hlen⟩ :=
                                            dropSemi_suffix rest₁
                                          exact ⟨by
                                            simp only
                                              [List.length_cons]
                                              at hlen ⊢
                                            omega,
                                            (hsuf.trans
                                              hsuf₁).cons.cons.cons⟩
                                    · rw [parseStmtF.eq_3] at h
                                      · injection h with h
                                        obtain ⟨rfl, rfl⟩ :=
                                          Prod.mk.inj h
                                        obtain ⟨hsuf, hlen⟩ :=
                                          dropSemi_suffix
                                            (FrontTok.op o ::
                                              toks₃)
                                        exact ⟨by
                                          simp only
                                            [List.length_cons]
                                            at hlen ⊢
                                          omega,
                                          hsuf.cons.cons⟩
                                      · intro rest₁ hEq
                                        injection hEq with
                                          hEq _
                                        injection hEq with hEq
                                        exact ho hEq
                                | ident s =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.ident s ::
                                            toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                                | keyword s =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.keyword s ::
                                            toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                                | intLit s sfx =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.intLit s
                                            sfx :: toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                                | floatLit s sfx =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.floatLit s
                                            sfx :: toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                                | stringLit s =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.stringLit s ::
                                            toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                                | fstringLit s =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.fstringLit s ::
                                            toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                                | charLit n =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.charLit n ::
                                            toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                                | link =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.link ::
                                            toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                                | error c =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.error c ::
                                            toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                                | eof =>
                                    rw [parseStmtF.eq_3] at h
                                    · injection h with h
                                      obtain ⟨rfl, rfl⟩ :=
                                        Prod.mk.inj h
                                      obtain ⟨hsuf, hlen⟩ :=
                                        dropSemi_suffix
                                          (FrontTok.eof ::
                                            toks₃)
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlen ⊢
                                        omega, hsuf.cons.cons⟩
                                    · intro rest₁ hEq
                                      simp at hEq
                        | keyword s =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                        | intLit s sfx =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                        | floatLit s sfx =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                        | stringLit s =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                        | fstringLit s =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                        | charLit n =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                        | op o =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                        | link =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                        | error c =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                        | eof =>
                            rw [parseStmtF.eq_8] at h
                            · simp [parseExprF_keyword] at h
                            · intro name rest₁ hEq
                              injection hEq with _ hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                            · intro rest₁ hEq
                              injection hEq with hEq _
                              injection hEq with hEq
                              simp at hEq
                  · -- return
                    rw [parseStmtF.eq_4] at h
                    by_cases hCan : canStartExpr toks = true
                    · simp only [hCan, ↓reduceIte] at h
                      cases hSub : parseExprF fuel 0 toks with
                      | none => simp [hSub] at h
                      | some p =>
                          obtain ⟨e, rest₁⟩ := p
                          simp only [hSub] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                          obtain ⟨hlen₁, hsuf₁⟩ :=
                            parseExprF_progress hSub
                          obtain ⟨hsuf, hlen⟩ :=
                            dropSemi_suffix rest₁
                          exact ⟨by
                            simp only [List.length_cons]
                              at hlen ⊢
                            omega, (hsuf.trans hsuf₁).cons⟩
                    · have hCan' : ¬canStartExpr toks = true :=
                        hCan
                      simp only [hCan', ↓reduceIte] at h
                      injection h with h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                      obtain ⟨hsuf, hlen⟩ :=
                        dropSemi_suffix toks
                      exact ⟨by
                        simp only [List.length_cons] at hlen ⊢
                        omega, hsuf.cons⟩
                  · -- beam
                    rw [parseStmtF.eq_5] at h
                    cases hSub : parseExprF fuel 0 toks with
                    | none => simp [hSub] at h
                    | some p =>
                        obtain ⟨e, rest₁⟩ := p
                        simp only [hSub] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₁, hsuf₁⟩ :=
                          parseExprF_progress hSub
                        obtain ⟨hsuf, hlen⟩ :=
                          dropSemi_suffix rest₁
                        exact ⟨by
                          simp only [List.length_cons]
                            at hlen ⊢
                          omega, (hsuf.trans hsuf₁).cons⟩
                  · -- if
                    rw [parseStmtF.eq_6] at h
                    cases hCond : parseExprF fuel 0 toks with
                    | none => simp [hCond] at h
                    | some p =>
                        obtain ⟨cond, rest₁⟩ := p
                        simp only [hCond] at h
                        obtain ⟨hlenC, hsufC⟩ :=
                          parseExprF_progress hCond
                        cases hThen :
                            parseBlockF fuel rest₁ with
                        | none => simp [hThen] at h
                        | some q =>
                            obtain ⟨thenBody, rest₂⟩ := q
                            obtain ⟨hlenT, hsufT⟩ :=
                              ihBlock rest₁ thenBody rest₂
                                hThen
                            cases rest₂ with
                            | nil =>
                                simp only [hThen] at h
                                injection h with h
                                obtain ⟨rfl, rfl⟩ :=
                                  Prod.mk.inj h
                                exact ⟨by
                                  simp only [List.length_cons]
                                    at hlenC hlenT ⊢
                                  omega,
                                  (hsufT.trans hsufC).cons⟩
                            | cons t₂ rest₃ =>
                                cases t₂ with
                                | keyword k₂ =>
                                    by_cases hk₂ : k₂ = "else"
                                    · subst hk₂
                                      simp only [hThen] at h
                                      cases hElse :
                                          parseBlockF fuel
                                            rest₃ with
                                      | none =>
                                          simp [hElse] at h
                                      | some r =>
                                          obtain ⟨elseBody,
                                            rest₄⟩ := r
                                          simp only [hElse]
                                            at h
                                          injection h with h
                                          obtain ⟨rfl, rfl⟩ :=
                                            Prod.mk.inj h
                                          obtain ⟨hlenE,
                                            hsufE⟩ :=
                                            ihBlock rest₃
                                              elseBody rest₄
                                              hElse
                                          have hSufElse :
                                              TokSuffix rest₃
                                                (FrontTok.keyword
                                                  "else" ::
                                                  rest₃) :=
                                            ⟨[FrontTok.keyword
                                              "else"], rfl⟩
                                          exact ⟨by
                                            simp only
                                              [List.length_cons]
                                              at hlenC hlenT
                                                hlenE ⊢
                                            omega,
                                            ((hsufE.trans
                                              hSufElse).trans
                                              (hsufT.trans
                                                hsufC)).cons⟩
                                    · simp [hThen, hk₂] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      exact ⟨by
                                        simp only
                                          [List.length_cons]
                                          at hlenC hlenT ⊢
                                        omega,
                                        (hsufT.trans
                                          hsufC).cons⟩
                                | ident s =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                                | intLit s sfx =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                                | floatLit s sfx =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                                | stringLit s =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                                | fstringLit s =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                                | charLit n =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                                | op o =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                                | link =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                                | error c =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                                | eof =>
                                    simp only [hThen] at h
                                    injection h with h
                                    obtain ⟨rfl, rfl⟩ :=
                                      Prod.mk.inj h
                                    exact ⟨by
                                      simp only
                                        [List.length_cons]
                                        at hlenC hlenT ⊢
                                      omega,
                                      (hsufT.trans hsufC).cons⟩
                  · -- while
                    rw [parseStmtF.eq_7] at h
                    cases hCond : parseExprF fuel 0 toks with
                    | none => simp [hCond] at h
                    | some p =>
                        obtain ⟨cond, rest₁⟩ := p
                        simp only [hCond] at h
                        obtain ⟨hlenC, hsufC⟩ :=
                          parseExprF_progress hCond
                        cases hBody :
                            parseBlockF fuel rest₁ with
                        | none => simp [hBody] at h
                        | some q =>
                            obtain ⟨body, rest₂⟩ := q
                            simp only [hBody] at h
                            injection h with h
                            obtain ⟨rfl, rfl⟩ :=
                              Prod.mk.inj h
                            obtain ⟨hlenB, hsufB⟩ :=
                              ihBlock rest₁ body rest₂ hBody
                            exact ⟨by
                              simp only [List.length_cons]
                                at hlenC hlenB ⊢
                              omega,
                              (hsufB.trans hsufC).cons⟩
                · -- other keyword: fallback, expr fails
                  rw [parseStmtF.eq_8] at h
                  · simp [parseExprF_keyword] at h
                  · intro name rest₁ hEq
                    injection hEq with hEq _
                    injection hEq with hEq
                    exact hk (Or.inl hEq)
                  · intro rest₁ hEq
                    injection hEq with hEq _
                    injection hEq with hEq
                    exact hk (Or.inr (Or.inl hEq))
                  · intro rest₁ hEq
                    injection hEq with hEq _
                    injection hEq with hEq
                    exact hk (Or.inr (Or.inr (Or.inl hEq)))
                  · intro rest₁ hEq
                    injection hEq with hEq _
                    injection hEq with hEq
                    exact hk
                      (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
                  · intro rest₁ hEq
                    injection hEq with hEq _
                    injection hEq with hEq
                    exact hk
                      (Or.inr (Or.inr (Or.inr (Or.inr hEq))))
            | ident s =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.ident s :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
            | intLit s sfx =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.intLit s sfx :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
            | floatLit s sfx =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.floatLit s sfx :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
            | stringLit s =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.stringLit s :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
            | fstringLit s =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.fstringLit s :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
            | charLit n =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.charLit n :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
            | op o =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.op o :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
            | link =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.link :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
            | error c =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.error c :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
            | eof =>
                simp only [parseStmtF] at h
                cases hSub :
                    parseExprF fuel 0
                      (FrontTok.eof :: toks) with
                | none => simp [hSub] at h
                | some p =>
                    obtain ⟨e, rest₁⟩ := p
                    simp only [hSub] at h
                    injection h with h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseExprF_progress hSub
                    obtain ⟨hsuf, hlen⟩ :=
                      dropSemi_suffix rest₁
                    exact ⟨by omega, hsuf.trans hsuf₁⟩
      · -- statement list
        intro toks stmts rest h
        cases toks with
        | nil =>
            rw [parseStmtsF.eq_2] at h
            injection h with h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
        | cons t toks =>
            cases t with
            | op o =>
                by_cases ho : o = "}"
                · subst ho
                  rw [parseStmtsF.eq_3] at h
                  injection h with h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                  exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
                · rw [parseStmtsF.eq_5] at h
                  · cases hStmt :
                        parseStmtF fuel
                          (FrontTok.op o :: toks) with
                    | none => simp [hStmt] at h
                    | some p =>
                        obtain ⟨stmt₁, rest₁⟩ := p
                        simp only [hStmt] at h
                        obtain ⟨hlen₁, hsuf₁⟩ :=
                          ihStmt _ stmt₁ rest₁ hStmt
                        cases hRest :
                            parseStmtsF fuel rest₁ with
                        | none => simp [hRest] at h
                        | some q =>
                            obtain ⟨stmts₁, rest₂⟩ := q
                            simp only [hRest] at h
                            injection h with h
                            obtain ⟨rfl, rfl⟩ :=
                              Prod.mk.inj h
                            obtain ⟨hlen₂, hsuf₂⟩ :=
                              ihStmts rest₁ stmts₁ rest₂
                                hRest
                            exact ⟨by omega,
                              hsuf₂.trans hsuf₁⟩
                  · intro hEq; simp at hEq
                  · intro rest₁ hEq
                    injection hEq with hEq _
                    injection hEq with hEq
                    exact ho hEq
                  · intro rest₁ hEq; simp at hEq
            | eof =>
                rw [parseStmtsF.eq_4] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
            | ident s =>
                rw [parseStmtsF.eq_5] at h
                · cases hStmt :
                      parseStmtF fuel
                        (FrontTok.ident s :: toks) with
                  | none => simp [hStmt] at h
                  | some p =>
                      obtain ⟨stmt₁, rest₁⟩ := p
                      simp only [hStmt] at h
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmt _ stmt₁ rest₁ hStmt
                      cases hRest :
                          parseStmtsF fuel rest₁ with
                      | none => simp [hRest] at h
                      | some q =>
                          obtain ⟨stmts₁, rest₂⟩ := q
                          simp only [hRest] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihStmts rest₁ stmts₁ rest₂ hRest
                          exact ⟨by omega,
                            hsuf₂.trans hsuf₁⟩
                · intro hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
            | keyword s =>
                rw [parseStmtsF.eq_5] at h
                · cases hStmt :
                      parseStmtF fuel
                        (FrontTok.keyword s :: toks) with
                  | none => simp [hStmt] at h
                  | some p =>
                      obtain ⟨stmt₁, rest₁⟩ := p
                      simp only [hStmt] at h
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmt _ stmt₁ rest₁ hStmt
                      cases hRest :
                          parseStmtsF fuel rest₁ with
                      | none => simp [hRest] at h
                      | some q =>
                          obtain ⟨stmts₁, rest₂⟩ := q
                          simp only [hRest] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihStmts rest₁ stmts₁ rest₂ hRest
                          exact ⟨by omega,
                            hsuf₂.trans hsuf₁⟩
                · intro hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
            | intLit s sfx =>
                rw [parseStmtsF.eq_5] at h
                · cases hStmt :
                      parseStmtF fuel
                        (FrontTok.intLit s sfx :: toks) with
                  | none => simp [hStmt] at h
                  | some p =>
                      obtain ⟨stmt₁, rest₁⟩ := p
                      simp only [hStmt] at h
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmt _ stmt₁ rest₁ hStmt
                      cases hRest :
                          parseStmtsF fuel rest₁ with
                      | none => simp [hRest] at h
                      | some q =>
                          obtain ⟨stmts₁, rest₂⟩ := q
                          simp only [hRest] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihStmts rest₁ stmts₁ rest₂ hRest
                          exact ⟨by omega,
                            hsuf₂.trans hsuf₁⟩
                · intro hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
            | floatLit s sfx =>
                rw [parseStmtsF.eq_5] at h
                · cases hStmt :
                      parseStmtF fuel
                        (FrontTok.floatLit s sfx :: toks) with
                  | none => simp [hStmt] at h
                  | some p =>
                      obtain ⟨stmt₁, rest₁⟩ := p
                      simp only [hStmt] at h
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmt _ stmt₁ rest₁ hStmt
                      cases hRest :
                          parseStmtsF fuel rest₁ with
                      | none => simp [hRest] at h
                      | some q =>
                          obtain ⟨stmts₁, rest₂⟩ := q
                          simp only [hRest] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihStmts rest₁ stmts₁ rest₂ hRest
                          exact ⟨by omega,
                            hsuf₂.trans hsuf₁⟩
                · intro hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
            | stringLit s =>
                rw [parseStmtsF.eq_5] at h
                · cases hStmt :
                      parseStmtF fuel
                        (FrontTok.stringLit s :: toks) with
                  | none => simp [hStmt] at h
                  | some p =>
                      obtain ⟨stmt₁, rest₁⟩ := p
                      simp only [hStmt] at h
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmt _ stmt₁ rest₁ hStmt
                      cases hRest :
                          parseStmtsF fuel rest₁ with
                      | none => simp [hRest] at h
                      | some q =>
                          obtain ⟨stmts₁, rest₂⟩ := q
                          simp only [hRest] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihStmts rest₁ stmts₁ rest₂ hRest
                          exact ⟨by omega,
                            hsuf₂.trans hsuf₁⟩
                · intro hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
            | fstringLit s =>
                rw [parseStmtsF.eq_5] at h
                · cases hStmt :
                      parseStmtF fuel
                        (FrontTok.fstringLit s :: toks) with
                  | none => simp [hStmt] at h
                  | some p =>
                      obtain ⟨stmt₁, rest₁⟩ := p
                      simp only [hStmt] at h
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmt _ stmt₁ rest₁ hStmt
                      cases hRest :
                          parseStmtsF fuel rest₁ with
                      | none => simp [hRest] at h
                      | some q =>
                          obtain ⟨stmts₁, rest₂⟩ := q
                          simp only [hRest] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihStmts rest₁ stmts₁ rest₂ hRest
                          exact ⟨by omega,
                            hsuf₂.trans hsuf₁⟩
                · intro hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
            | charLit n =>
                rw [parseStmtsF.eq_5] at h
                · cases hStmt :
                      parseStmtF fuel
                        (FrontTok.charLit n :: toks) with
                  | none => simp [hStmt] at h
                  | some p =>
                      obtain ⟨stmt₁, rest₁⟩ := p
                      simp only [hStmt] at h
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmt _ stmt₁ rest₁ hStmt
                      cases hRest :
                          parseStmtsF fuel rest₁ with
                      | none => simp [hRest] at h
                      | some q =>
                          obtain ⟨stmts₁, rest₂⟩ := q
                          simp only [hRest] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihStmts rest₁ stmts₁ rest₂ hRest
                          exact ⟨by omega,
                            hsuf₂.trans hsuf₁⟩
                · intro hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
            | link =>
                rw [parseStmtsF.eq_5] at h
                · cases hStmt :
                      parseStmtF fuel
                        (FrontTok.link :: toks) with
                  | none => simp [hStmt] at h
                  | some p =>
                      obtain ⟨stmt₁, rest₁⟩ := p
                      simp only [hStmt] at h
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmt _ stmt₁ rest₁ hStmt
                      cases hRest :
                          parseStmtsF fuel rest₁ with
                      | none => simp [hRest] at h
                      | some q =>
                          obtain ⟨stmts₁, rest₂⟩ := q
                          simp only [hRest] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihStmts rest₁ stmts₁ rest₂ hRest
                          exact ⟨by omega,
                            hsuf₂.trans hsuf₁⟩
                · intro hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
            | error c =>
                rw [parseStmtsF.eq_5] at h
                · cases hStmt :
                      parseStmtF fuel
                        (FrontTok.error c :: toks) with
                  | none => simp [hStmt] at h
                  | some p =>
                      obtain ⟨stmt₁, rest₁⟩ := p
                      simp only [hStmt] at h
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmt _ stmt₁ rest₁ hStmt
                      cases hRest :
                          parseStmtsF fuel rest₁ with
                      | none => simp [hRest] at h
                      | some q =>
                          obtain ⟨stmts₁, rest₂⟩ := q
                          simp only [hRest] at h
                          injection h with h
                          obtain ⟨rfl, rfl⟩ :=
                            Prod.mk.inj h
                          obtain ⟨hlen₂, hsuf₂⟩ :=
                            ihStmts rest₁ stmts₁ rest₂ hRest
                          exact ⟨by omega,
                            hsuf₂.trans hsuf₁⟩
                · intro hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
                · intro rest₁ hEq; simp at hEq
      · -- block
        intro toks stmts rest h
        cases toks with
        | nil =>
            rw [parseBlockF.eq_3] at h
            · cases h
            · intro rest₁ hEq; simp at hEq
        | cons t toks =>
            cases t with
            | op o =>
                by_cases ho : o = "{"
                · subst ho
                  rw [parseBlockF.eq_2] at h
                  cases hStmts :
                      parseStmtsF fuel toks with
                  | none => simp [hStmts] at h
                  | some p =>
                      obtain ⟨stmts₁, rest₁⟩ := p
                      obtain ⟨hlen₁, hsuf₁⟩ :=
                        ihStmts toks stmts₁ rest₁ hStmts
                      cases rest₁ with
                      | nil => simp [hStmts] at h
                      | cons t₂ rest₂ =>
                          cases t₂ with
                          | op o₂ =>
                              by_cases ho₂ : o₂ = "}"
                              · subst ho₂
                                simp only [hStmts] at h
                                injection h with h
                                obtain ⟨rfl, rfl⟩ :=
                                  Prod.mk.inj h
                                have hSufR :
                                    TokSuffix rest₂
                                      (FrontTok.op "}" ::
                                        rest₂) :=
                                  ⟨[FrontTok.op "}"], rfl⟩
                                exact ⟨by
                                  simp only
                                    [List.length_cons]
                                    at hlen₁ ⊢
                                  omega,
                                  (hSufR.trans
                                    hsuf₁).cons⟩
                              · simp [hStmts, ho₂] at h
                          | ident s => simp [hStmts] at h
                          | keyword s => simp [hStmts] at h
                          | intLit s sfx =>
                              simp [hStmts] at h
                          | floatLit s sfx =>
                              simp [hStmts] at h
                          | stringLit s => simp [hStmts] at h
                          | fstringLit s =>
                              simp [hStmts] at h
                          | charLit n => simp [hStmts] at h
                          | link => simp [hStmts] at h
                          | error c => simp [hStmts] at h
                          | eof => simp [hStmts] at h
                · rw [parseBlockF.eq_3] at h
                  · cases h
                  · intro rest₁ hEq
                    injection hEq with hEq _
                    injection hEq with hEq
                    exact ho hEq
            | ident s =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq
            | keyword s =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq
            | intLit s sfx =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq
            | floatLit s sfx =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq
            | stringLit s =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq
            | fstringLit s =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq
            | charLit n =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq
            | link =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq
            | error c =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq
            | eof =>
                rw [parseBlockF.eq_3] at h
                · cases h
                · intro rest₁ hEq; simp at hEq

/-- Every successful statement parse strictly advances. -/
theorem parseStmtF_progress {fuel : Nat}
    {toks : List FrontTok} {stmt : FrontStmt}
    {rest : List FrontTok}
    (h : parseStmtF fuel toks = some (stmt, rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks :=
  (parseStmt_progress_aux fuel).1 toks stmt rest h

/-- Every successful statement-list parse never goes
    backwards, and stops only at `}`, EOF, or the end. -/
theorem parseStmtsF_progress {fuel : Nat}
    {toks : List FrontTok} {stmts : List FrontStmt}
    {rest : List FrontTok}
    (h : parseStmtsF fuel toks = some (stmts, rest)) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks :=
  (parseStmt_progress_aux fuel).2.1 toks stmts rest h

/-- Every successful block parse strictly advances. -/
theorem parseBlockF_progress {fuel : Nat}
    {toks : List FrontTok} {stmts : List FrontStmt}
    {rest : List FrontTok}
    (h : parseBlockF fuel toks = some (stmts, rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks :=
  (parseStmt_progress_aux fuel).2.2 toks stmts rest h

/-- A successful type-name parse strictly advances. -/
theorem parseTyName_progress {toks : List FrontTok}
    {ty : String} {rest : List FrontTok}
    (h : parseTyName toks = some (ty, rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks := by
  cases toks with
  | nil => simp [parseTyName] at h
  | cons t toks =>
      cases t with
      | ident s =>
          simp only [parseTyName] at h
          injection h with h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨by simp, ⟨[FrontTok.ident s], rfl⟩⟩
      | keyword s =>
          simp only [parseTyName] at h
          injection h with h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨by simp, ⟨[FrontTok.keyword s], rfl⟩⟩
      | intLit s sfx =>
          simp [parseTyName] at h
      | floatLit s sfx =>
          simp [parseTyName] at h
      | stringLit s =>
          simp [parseTyName] at h
      | fstringLit s =>
          simp [parseTyName] at h
      | charLit n =>
          simp [parseTyName] at h
      | op o =>
          simp [parseTyName] at h
      | link  =>
          simp [parseTyName] at h
      | error c =>
          simp [parseTyName] at h
      | eof  =>
          simp [parseTyName] at h

/-- A successful mode/type parse strictly advances: the
    qualifier, when present, and the type name are both
    consumed. -/
theorem parseModeTy_progress {toks : List FrontTok}
    {mode ty : String} {rest : List FrontTok}
    (h : parseModeTy toks = some (mode, ty, rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks := by
  cases toks with
  | nil =>
      simp [parseModeTy, parseTyName] at h
  | cons t toks =>
      cases t with
      | keyword k =>
          by_cases hk : k = "own" ∨ k = "ref" ∨
              k = "mut_ref"
          · rcases hk with rfl | rfl | rfl <;>
              · simp only [parseModeTy] at h
                cases hTy : parseTyName toks with
                | none => simp [hTy] at h
                | some p =>
                    obtain ⟨ty₁, rest₁⟩ := p
                    simp only [hTy] at h
                    injection h with h
                    obtain ⟨rfl, rfl, rfl⟩ :=
                      Prod.mk.inj h
                    obtain ⟨hlen, hsuf⟩ :=
                      parseTyName_progress hTy
                    exact ⟨by
                      simp only [List.length_cons]
                      omega, hsuf.cons⟩
          · have h1 : k ≠ "own" := fun e => hk (Or.inl e)
            have h2 : k ≠ "ref" :=
              fun e => hk (Or.inr (Or.inl e))
            have h3 : k ≠ "mut_ref" :=
              fun e => hk (Or.inr (Or.inr e))
            simp [parseModeTy, h1, h2, h3, parseTyName] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨by simp, ⟨[FrontTok.keyword k], rfl⟩⟩
      | ident s =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.ident s :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy
      | intLit s sfx =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.intLit s sfx :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy
      | floatLit s sfx =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.floatLit s sfx :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy
      | stringLit s =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.stringLit s :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy
      | fstringLit s =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.fstringLit s :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy
      | charLit n =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.charLit n :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy
      | op o =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.op o :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy
      | link  =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.link :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy
      | error c =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.error c :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy
      | eof  =>
          simp only [parseModeTy] at h
          cases hTy : parseTyName (FrontTok.eof :: toks) with
          | none => simp [hTy] at h
          | some p =>
              obtain ⟨ty₁, rest₁⟩ := p
              simp only [hTy] at h
              injection h with h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
              exact parseTyName_progress hTy

/-- Parameter-list progress, by fuel induction: success
    never goes backwards and the remainder is a suffix.
    The closing parenthesis is always consumed, so the
    caller sees strict progress overall. -/
theorem parseParams_progress_aux : ∀ fuel : Nat,
    ∀ (toks : List FrontTok) (params : List FrontParam)
      (rest : List FrontTok),
    parseParamsF fuel toks = some (params, rest) →
    rest.length ≤ toks.length ∧ TokSuffix rest toks := by
  intro fuel
  induction fuel with
  | zero => intro toks params rest h; simp [parseParamsF] at h
  | succ fuel ih =>
      intro toks params rest h
      cases toks with
      | nil =>
          rw [parseParamsF.eq_4] at h
          · cases h
          · intro rest₁ hEq; simp at hEq
          · intro name rest₁ hEq; simp at hEq
      | cons t toks =>
          cases t with
          | op o =>
              by_cases ho : o = ")"
              · subst ho
                rw [parseParamsF.eq_2] at h
                injection h with h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨by simp, ⟨[FrontTok.op ")"], rfl⟩⟩
              · rw [parseParamsF.eq_4] at h
                · cases h
                · intro rest₁ hEq
                  injection hEq with hEq _
                  injection hEq with hEq
                  exact ho hEq
                · intro name rest₁ hEq; simp at hEq
          | ident name =>
              cases toks with
              | nil =>
                  rw [parseParamsF.eq_4] at h
                  · cases h
                  · intro rest₁ hEq; simp at hEq
                  · intro name₁ rest₁ hEq; simp at hEq
              | cons t₂ toks₂ =>
                  cases t₂ with
                  | op o =>
                      by_cases ho : o = ":"
                      · subst ho
                        rw [parseParamsF.eq_3] at h
                        cases hMode : parseModeTy toks₂ with
                        | none => simp [hMode] at h
                        | some p =>
                            obtain ⟨mode, ty, rest₁⟩ := p
                            obtain ⟨hlenM, hsufM⟩ :=
                              parseModeTy_progress hMode
                            cases rest₁ with
                            | nil => simp [hMode] at h
                            | cons t₃ rest₂ =>
                                cases t₃ with
                                | op o₃ =>
                                    by_cases ho₃ :
                                        o₃ = "," ∨ o₃ = ")"
                                    · rcases ho₃ with rfl | rfl
                                      · simp only [hMode] at h
                                        cases hRest :
                                            parseParamsF fuel
                                              rest₂ with
                                        | none =>
                                            simp [hRest] at h
                                        | some q =>
                                            obtain ⟨params₁,
                                              rest₃⟩ := q
                                            simp only [hRest]
                                              at h
                                            injection h with h
                                            obtain ⟨rfl, rfl⟩ :=
                                              Prod.mk.inj h
                                            obtain ⟨hlen₂,
                                              hsuf₂⟩ :=
                                              ih rest₂ params₁
                                                rest₃ hRest
                                            have hSufComma :
                                                TokSuffix rest₂
                                                  (FrontTok.op
                                                    "," ::
                                                    rest₂) :=
                                              ⟨[FrontTok.op
                                                ","], rfl⟩
                                            exact ⟨by
                                              simp only
                                                [List.length_cons]
                                                at hlenM ⊢
                                              omega,
                                              ((hsuf₂.trans
                                                hSufComma).trans
                                                hsufM).cons.cons⟩
                                      · simp only [hMode] at h
                                        injection h with h
                                        obtain ⟨rfl, rfl⟩ :=
                                          Prod.mk.inj h
                                        have hSufParen :
                                            TokSuffix rest₂
                                              (FrontTok.op ")" ::
                                                rest₂) :=
                                          ⟨[FrontTok.op ")"],
                                            rfl⟩
                                        exact ⟨by
                                          simp only
                                            [List.length_cons]
                                            at hlenM ⊢
                                          omega,
                                          (hSufParen.trans
                                            hsufM).cons.cons⟩
                                    · have h1 : o₃ ≠ "," :=
                                        fun e =>
                                          ho₃ (Or.inl e)
                                      have h2 : o₃ ≠ ")" :=
                                        fun e =>
                                          ho₃ (Or.inr e)
                                      simp [hMode, h1, h2]
                                        at h
                                | ident s => simp [hMode] at h
                                | keyword s =>
                                    simp [hMode] at h
                                | intLit s sfx =>
                                    simp [hMode] at h
                                | floatLit s sfx =>
                                    simp [hMode] at h
                                | stringLit s =>
                                    simp [hMode] at h
                                | fstringLit s =>
                                    simp [hMode] at h
                                | charLit n =>
                                    simp [hMode] at h
                                | link => simp [hMode] at h
                                | error c => simp [hMode] at h
                                | eof => simp [hMode] at h
                      · rw [parseParamsF.eq_4] at h
                        · cases h
                        · intro rest₁ hEq; simp at hEq
                        · intro name₁ rest₁ hEq
                          injection hEq with _ hEq
                          injection hEq with hEq _
                          injection hEq with hEq
                          exact ho hEq
                  | ident s =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
                  | keyword s =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
                  | intLit s sfx =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
                  | floatLit s sfx =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
                  | stringLit s =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
                  | fstringLit s =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
                  | charLit n =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
                  | link  =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
                  | error c =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
                  | eof  =>
                      rw [parseParamsF.eq_4] at h
                      · cases h
                      · intro rest₁ hEq; simp at hEq
                      · intro name₁ rest₁ hEq; simp at hEq
          | keyword s =>
              rw [parseParamsF.eq_4] at h
              · cases h
              · intro rest₁ hEq; simp at hEq
              · intro name₁ rest₁ hEq; simp at hEq
          | intLit s sfx =>
              rw [parseParamsF.eq_4] at h
              · cases h
              · intro rest₁ hEq; simp at hEq
              · intro name₁ rest₁ hEq; simp at hEq
          | floatLit s sfx =>
              rw [parseParamsF.eq_4] at h
              · cases h
              · intro rest₁ hEq; simp at hEq
              · intro name₁ rest₁ hEq; simp at hEq
          | stringLit s =>
              rw [parseParamsF.eq_4] at h
              · cases h
              · intro rest₁ hEq; simp at hEq
              · intro name₁ rest₁ hEq; simp at hEq
          | fstringLit s =>
              rw [parseParamsF.eq_4] at h
              · cases h
              · intro rest₁ hEq; simp at hEq
              · intro name₁ rest₁ hEq; simp at hEq
          | charLit n =>
              rw [parseParamsF.eq_4] at h
              · cases h
              · intro rest₁ hEq; simp at hEq
              · intro name₁ rest₁ hEq; simp at hEq
          | link  =>
              rw [parseParamsF.eq_4] at h
              · cases h
              · intro rest₁ hEq; simp at hEq
              · intro name₁ rest₁ hEq; simp at hEq
          | error c =>
              rw [parseParamsF.eq_4] at h
              · cases h
              · intro rest₁ hEq; simp at hEq
              · intro name₁ rest₁ hEq; simp at hEq
          | eof  =>
              rw [parseParamsF.eq_4] at h
              · cases h
              · intro rest₁ hEq; simp at hEq
              · intro name₁ rest₁ hEq; simp at hEq

theorem parseParamsF_progress {fuel : Nat}
    {toks : List FrontTok} {params : List FrontParam}
    {rest : List FrontTok}
    (h : parseParamsF fuel toks = some (params, rest)) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks :=
  parseParams_progress_aux fuel toks params rest h


/-- Every successful declaration parse strictly
    advances: `pulse`, name, `(`, parameters, optional
    return type, and the block body are all consumed. -/
theorem parseDeclF_progress {fuel : Nat}
    {toks : List FrontTok} {decl : FrontDecl}
    {rest : List FrontTok}
    (h : parseDeclF fuel toks = some (decl, rest)) :
    rest.length < toks.length ∧ TokSuffix rest toks := by
  cases fuel with
  | zero => simp [parseDeclF] at h
  | succ fuel =>
      cases toks with
      | nil =>
          rw [parseDeclF.eq_3] at h
          · cases h
          · intro name rest₁ hEq; simp at hEq
      | cons t toks =>
          cases t with
          | keyword k =>
              by_cases hk : k = "pulse"
              · subst hk
                cases toks with
                | nil =>
                    rw [parseDeclF.eq_3] at h
                    · cases h
                    · intro name rest₁ hEq; simp at hEq
                | cons t₂ toks₂ =>
                    cases t₂ with
                    | ident name =>
                        cases toks₂ with
                        | nil =>
                            rw [parseDeclF.eq_3] at h
                            · cases h
                            · intro name₁ rest₁ hEq
                              simp at hEq
                        | cons t₃ toks₃ =>
                            cases t₃ with
                            | op o =>
                                by_cases ho : o = "("
                                · subst ho

                                  rw [parseDeclF.eq_2] at h
                                  cases hParams :
                                      parseParamsF fuel toks₃ with
                                  | none => simp [hParams] at h
                                  | some p =>
                                      obtain ⟨params, rest₁⟩ := p
                                      obtain ⟨hlenP, hsufP⟩ :=
                                        parseParamsF_progress hParams
                                      cases rest₁ with
                                      | nil =>
                                          have hBlockNil :
                                              parseBlockF fuel [] =
                                                none := by
                                            cases fuel <;>
                                              simp [parseBlockF]
                                          simp [hParams, hBlockNil]
                                            at h
                                      | cons t₄ rest₂ =>
                                          cases t₄ with
                                          | op o₄ =>
                                              by_cases ho₄ : o₄ = "->"
                                              · subst ho₄
                                                simp only [hParams] at h
                                                cases hMode :
                                                    parseModeTy rest₂ with
                                                | none =>
                                                    simp [hMode] at h
                                                | some q =>
                                                    obtain ⟨retMode, retTy,
                                                      rest₃⟩ := q
                                                    simp only [hMode] at h
                                                    obtain ⟨hlenM,
                                                      hsufM⟩ :=
                                                      parseModeTy_progress
                                                        hMode
                                                    cases hBlock :
                                                        parseBlockF fuel
                                                          rest₃ with
                                                    | none =>
                                                        simp [hBlock] at h
                                                    | some r =>
                                                        obtain ⟨body,
                                                          rest₄⟩ := r
                                                        simp only [hBlock]
                                                          at h
                                                        injection h with h
                                                        obtain ⟨rfl, rfl⟩ :=
                                                          Prod.mk.inj h
                                                        obtain ⟨hlenB,
                                                          hsufB⟩ :=
                                                          parseBlockF_progress
                                                            hBlock
                                                        have hSufArrow :
                                                            TokSuffix rest₂
                                                              (FrontTok.op
                                                                "->" ::
                                                                rest₂) :=
                                                          ⟨[FrontTok.op
                                                            "->"], rfl⟩
                                                        exact ⟨by
                                                          simp only
                                                            [List.length_cons]
                                                            at hlenP hlenM
                                                              hlenB ⊢
                                                          omega,
                                                          (((hsufB.trans
                                                            hsufM).trans
                                                            hSufArrow).trans
                                                            hsufP).cons.cons.cons⟩
                                              · cases hBlock :
                                                    parseBlockF fuel
                                                      (FrontTok.op o₄ ::
                                                        rest₂) with
                                                | none =>
                                                    simp [hParams, ho₄,
                                                      hBlock] at h
                                                | some r =>
                                                    obtain ⟨body, rest₃⟩ := r
                                                    simp [hParams, ho₄,
                                                      hBlock] at h
                                                    obtain ⟨rfl, rfl⟩ := h
                                                    obtain ⟨hlenB, hsufB⟩ :=
                                                      parseBlockF_progress
                                                        hBlock
                                                    exact ⟨by
                                                      simp only
                                                        [List.length_cons]
                                                        at hlenP hlenB ⊢
                                                      omega,
                                                      (hsufB.trans
                                                        hsufP).cons.cons.cons⟩
                                          | ident s =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.ident s ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                          | keyword s =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.keyword s ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                          | intLit s sfx =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.intLit s sfx ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                          | floatLit s sfx =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.floatLit s sfx ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                          | stringLit s =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.stringLit s ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                          | fstringLit s =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.fstringLit s ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                          | charLit n =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.charLit n ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                          | link =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.link ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                          | error c =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.error c ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                          | eof =>
                                              simp only [hParams] at h
                                              cases hBlock :
                                                  parseBlockF fuel
                                                    (FrontTok.eof ::
                                                      rest₂) with
                                              | none => simp [hBlock] at h
                                              | some r =>
                                                  obtain ⟨body, rest₃⟩ := r
                                                  simp only [hBlock] at h
                                                  injection h with h
                                                  obtain ⟨rfl, rfl⟩ :=
                                                    Prod.mk.inj h
                                                  obtain ⟨hlenB, hsufB⟩ :=
                                                    parseBlockF_progress
                                                      hBlock
                                                  exact ⟨by
                                                    simp only
                                                      [List.length_cons]
                                                      at hlenP hlenB ⊢
                                                    omega,
                                                    (hsufB.trans
                                                      hsufP).cons.cons.cons⟩
                                · rw [parseDeclF.eq_3] at h
                                  · cases h
                                  · intro name₁ rest₁ hEq
                                    injection hEq with _ hEq
                                    injection hEq with _ hEq
                                    injection hEq with hEq _
                                    injection hEq with hEq
                                    exact ho hEq
                            | ident s =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                            | keyword s =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                            | intLit s sfx =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                            | floatLit s sfx =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                            | stringLit s =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                            | fstringLit s =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                            | charLit n =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                            | link  =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                            | error c =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                            | eof  =>
                                rw [parseDeclF.eq_3] at h
                                · cases h
                                · intro name₁ rest₁ hEq
                                  simp at hEq
                    | keyword s =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
                    | intLit s sfx =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
                    | floatLit s sfx =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
                    | stringLit s =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
                    | fstringLit s =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
                    | charLit n =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
                    | op o =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
                    | link  =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
                    | error c =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
                    | eof  =>
                        rw [parseDeclF.eq_3] at h
                        · cases h
                        · intro name₁ rest₁ hEq; simp at hEq
              · rw [parseDeclF.eq_3] at h
                · cases h
                · intro name rest₁ hEq
                  injection hEq with hEq _
                  injection hEq with hEq
                  exact hk hEq
          | ident s =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq
          | intLit s sfx =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq
          | floatLit s sfx =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq
          | stringLit s =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq
          | fstringLit s =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq
          | charLit n =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq
          | op o =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq
          | link  =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq
          | error c =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq
          | eof  =>
              rw [parseDeclF.eq_3] at h
              · cases h
              · intro name rest₁ hEq; simp at hEq

/-- Declaration-list progress, by fuel induction: success
    never goes backwards, the remainder is a suffix, and
    each declaration consumed strictly advances, so the
    list loop cannot spin on one declaration.  It stops
    only at the end or at the EOF sentinel. -/
theorem parseDecls_progress_aux : ∀ fuel : Nat,
    ∀ (toks : List FrontTok) (decls : List FrontDecl)
      (rest : List FrontTok),
    parseDeclsF fuel toks = some (decls, rest) →
    rest.length ≤ toks.length ∧ TokSuffix rest toks := by
  intro fuel
  induction fuel with
  | zero => intro toks decls rest h; simp [parseDeclsF] at h
  | succ fuel ih =>
      intro toks decls rest h
      cases toks with
      | nil =>
          rw [parseDeclsF.eq_2] at h
          injection h with h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
      | cons t toks =>
          cases t with
          | eof =>
              rw [parseDeclsF.eq_3] at h
              injection h with h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact ⟨Nat.le_refl _, ⟨[], rfl⟩⟩
          | ident s =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel
                      (FrontTok.ident s :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq
          | keyword s =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel (FrontTok.keyword s :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq
          | intLit s sfx =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel (FrontTok.intLit s sfx :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq
          | floatLit s sfx =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel (FrontTok.floatLit s sfx :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq
          | stringLit s =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel (FrontTok.stringLit s :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq
          | fstringLit s =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel (FrontTok.fstringLit s :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq
          | charLit n =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel (FrontTok.charLit n :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq
          | op o =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel (FrontTok.op o :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq
          | link  =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel (FrontTok.link :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq
          | error c =>
              rw [parseDeclsF.eq_4] at h
              · cases hDecl :
                    parseDeclF fuel (FrontTok.error c :: toks) with
                | none => simp [hDecl] at h
                | some p =>
                    obtain ⟨decl₁, rest₁⟩ := p
                    simp only [hDecl] at h
                    obtain ⟨hlen₁, hsuf₁⟩ :=
                      parseDeclF_progress hDecl
                    cases hRest :
                        parseDeclsF fuel rest₁ with
                    | none => simp [hRest] at h
                    | some q =>
                        obtain ⟨decls₁, rest₂⟩ := q
                        simp only [hRest] at h
                        injection h with h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                        obtain ⟨hlen₂, hsuf₂⟩ :=
                          ih rest₁ decls₁ rest₂ hRest
                        exact ⟨by omega, hsuf₂.trans hsuf₁⟩
              · intro hEq; simp at hEq
              · intro rest₁ hEq; simp at hEq

theorem parseDeclsF_progress {fuel : Nat}
    {toks : List FrontTok} {decls : List FrontDecl}
    {rest : List FrontTok}
    (h : parseDeclsF fuel toks = some (decls, rest)) :
    rest.length ≤ toks.length ∧ TokSuffix rest toks :=
  parseDecls_progress_aux fuel toks decls rest h

/-- The parser-progress statement for the whole modelled
    fragment, in one place: on every token list, every
    successful expression, statement, block, and
    declaration parse strictly advances and leaves a
    suffix remainder; every successful statement-list
    and declaration-list parse never goes backwards and
    leaves a suffix remainder.  Failure is `none`, a
    definite error: there is no successful-but-stuck
    parse, so no list loop in the fragment can spin
    without consuming input.  Scope: the modelled
    fragment only — it excludes postfix call/index/
    member/`?`, generics, and the rest of the real
    declaration grammar, and it says nothing about the
    C++ parser beyond the corpus differential that pins
    the fragment's behaviour. -/
theorem parser_progress {fuel : Nat}
    {toks : List FrontTok} :
    (∀ (e : FrontExpr) (rest : List FrontTok),
      parseExprF fuel 0 toks = some (e, rest) →
      rest.length < toks.length ∧ TokSuffix rest toks) ∧
    (∀ (stmt : FrontStmt) (rest : List FrontTok),
      parseStmtF fuel toks = some (stmt, rest) →
      rest.length < toks.length ∧ TokSuffix rest toks) ∧
    (∀ (stmts : List FrontStmt) (rest : List FrontTok),
      parseBlockF fuel toks = some (stmts, rest) →
      rest.length < toks.length ∧ TokSuffix rest toks) ∧
    (∀ (decl : FrontDecl) (rest : List FrontTok),
      parseDeclF fuel toks = some (decl, rest) →
      rest.length < toks.length ∧ TokSuffix rest toks) ∧
    (∀ (stmts : List FrontStmt) (rest : List FrontTok),
      parseStmtsF fuel toks = some (stmts, rest) →
      rest.length ≤ toks.length ∧ TokSuffix rest toks) ∧
    (∀ (decls : List FrontDecl) (rest : List FrontTok),
      parseDeclsF fuel toks = some (decls, rest) →
      rest.length ≤ toks.length ∧ TokSuffix rest toks) :=
  ⟨fun _ _ h => parseExprF_progress h,
   fun _ _ h => parseStmtF_progress h,
   fun _ _ h => parseBlockF_progress h,
   fun _ _ h => parseDeclF_progress h,
   fun _ _ h => parseStmtsF_progress h,
   fun _ _ h => parseDeclsF_progress h⟩


end XPhageCore
