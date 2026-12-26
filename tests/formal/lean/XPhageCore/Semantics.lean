/- XPhage formal core — Semantics: surface discipline, composition, operational generation, lowering.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.BackendAbi

namespace XPhageCore

/- ── Boundary checks: what validation recovers ── -/

/-- Post-return validation of the descriptor, the
    runtime form of the contract clauses: nonnull,
    pointer in the lent range, length within
    capacity, tag and bound.  Liveness is not
    checked because a descriptor cannot show it. -/
def ffiValidateReturn (base cap expected depth : Nat)
    (r : FfiReturn) : Bool :=
  (r.ptr != 0) && decide (base ≤ r.ptr) &&
  decide (r.ptr < base + cap) &&
  decide (0 ≤ r.len) && decide (r.len ≤ (cap : Int)) &&
  (r.tag == expected) && decide (r.bound ≤ depth)

/-- Validation is exact for the checked clauses:
    it accepts precisely the descriptors satisfying
    them — no false accept, no false reject. -/
theorem ffiValidateReturn_iff
    {base cap expected depth : Nat} {r : FfiReturn} :
    ffiValidateReturn base cap expected depth r =
        true ↔
      ffiReturnChecked base cap expected depth r := by
  simp [ffiValidateReturn, ffiReturnChecked, ffiLent,
    and_assoc]

/-- Each lying descriptor is rejected: null,
    over-capacity or negative length, wrong tag,
    too-deep bound, and a pointer outside the lent
    buffer (a private-cell alias). -/
theorem ffiValidateReturn_rejects
    {base cap expected depth : Nat} {r : FfiReturn}
    (h : r.ptr = 0 ∨ (cap : Int) < r.len ∨
      r.len < 0 ∨ r.tag ≠ expected ∨
      depth < r.bound ∨ ¬ ffiLent base cap r.ptr) :
    ffiValidateReturn base cap expected depth r =
      false := by
  cases hv : ffiValidateReturn base cap expected
      depth r with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ffiValidateReturn_iff.mp hv
      rcases h with h | h | h | h | h | h
      · exact h1 h
      · omega
      · omega
      · exact h h5
      · omega
      · exact h h2

/-- The runtime pre-call checks of `library/ffi`:
    `ffi_require_nonnull_word` and `ffi_require_len`
    as total predicates (the surface panics). -/
def ffiRequireNonnull (word : Nat) : Bool :=
  word != 0

def ffiRequireLen (len : Int) (cap : Nat) : Bool :=
  decide (0 ≤ len ∧ len ≤ (cap : Int))

theorem ffiRequireNonnull_iff {word : Nat} :
    ffiRequireNonnull word = true ↔ word ≠ 0 := by
  simp [ffiRequireNonnull]

theorem ffiRequireLen_iff {len : Int} {cap : Nat} :
    ffiRequireLen len cap = true ↔
      0 ≤ len ∧ len ≤ (cap : Int) := by
  simp [ffiRequireLen]

/-- Nonnull is not valid: a private-cell address
    passes the nonnull check while lying outside
    the lent buffer.  The check stops exactly the
    null case, no more. -/
theorem ffiRequireNonnull_not_valid :
    ffiRequireNonnull 3 = true ∧
    ¬ ffiLent 10 4 3 := by
  refine ⟨rfl, ?_⟩
  simp [ffiLent]

/-- A checked call: foreign code runs, then the
    descriptor is validated.  The resulting store
    is kept either way — validation can refuse the
    descriptor, it cannot un-run the call. -/
def ffiCheckedCall (base cap expected depth : Nat)
    (f : ForeignFn) (s : FfiCells) :
    FfiCells × Option FfiReturn :=
  let out := f s
  if ffiValidateReturn base cap expected depth out.2
  then (out.1, some out.2)
  else (out.1, none)

/-- Validation restores the descriptor half against
    any foreign function, honest or lying: a result
    the checked call accepts satisfies every checked
    clause.  No honesty hypothesis is needed. -/
theorem ffiCheckedCall_some_checked
    {base cap expected depth : Nat} {f : ForeignFn}
    {s : FfiCells} {r : FfiReturn}
    (h : (ffiCheckedCall base cap expected depth
      f s).2 = some r) :
    ffiReturnChecked base cap expected depth r := by
  unfold ffiCheckedCall at h
  by_cases hv : ffiValidateReturn base cap expected
      depth (f s).2
  · rw [ite_eq_left hv] at h
    have hr : r = (f s).2 := by
      simpa using h.symm
    subst hr
    exact ffiValidateReturn_iff.mp hv
  · rw [ite_eq_right hv] at h
    simp at h

/-- Validation does not falsely reject honest
    foreign code: its descriptor is always accepted. -/
theorem ffiCheckedCall_honest_accepts
    {base cap expected depth : Nat} {f : ForeignFn}
    (hf : ForeignHonest base cap expected depth f)
    (s : FfiCells) :
    (ffiCheckedCall base cap expected depth f s).2 =
      some (f s).2 := by
  unfold ffiCheckedCall
  rw [ite_eq_left (ffiValidateReturn_iff.mpr
    (hf s).2.1)]

/-- The full wrapper: pre-call argument checks,
    then the checked call.  A failed pre-check means
    foreign code never runs. -/
def ffiWrappedCall (base cap expected depth : Nat)
    (argPtr : Nat) (argLen : Int)
    (f : ForeignFn) (s : FfiCells) :
    FfiCells × Option FfiReturn :=
  if ffiRequireNonnull argPtr &&
      ffiRequireLen argLen cap
  then ffiCheckedCall base cap expected depth f s
  else (s, none)

/-- A failed pre-check leaves the store literally
    unchanged and yields no result, whatever the
    foreign function would have done: pre-validation
    prevents the call, unlike post-validation. -/
theorem ffiWrappedCall_precheck_fail
    {base cap expected depth argPtr : Nat}
    {argLen : Int} {f : ForeignFn} {s : FfiCells}
    (h : (ffiRequireNonnull argPtr &&
      ffiRequireLen argLen cap) = false) :
    ffiWrappedCall base cap expected depth argPtr
        argLen f s = (s, none) := by
  unfold ffiWrappedCall
  rw [ite_eq_right (by simp [h])]

/-- An accepted wrapped result satisfies the checked
    clauses for any foreign function, and the
    argument checks that admitted the call held. -/
theorem ffiWrappedCall_some_checked
    {base cap expected depth argPtr : Nat}
    {argLen : Int} {f : ForeignFn} {s : FfiCells}
    {r : FfiReturn}
    (h : (ffiWrappedCall base cap expected depth
      argPtr argLen f s).2 = some r) :
    ffiReturnChecked base cap expected depth r ∧
    argPtr ≠ 0 ∧ 0 ≤ argLen ∧
    argLen ≤ (cap : Int) := by
  unfold ffiWrappedCall at h
  by_cases hpre : (ffiRequireNonnull argPtr &&
      ffiRequireLen argLen cap) = true
  · rw [ite_eq_left hpre] at h
    have hargs := Bool.and_eq_true_iff.mp hpre
    exact ⟨ffiCheckedCall_some_checked h,
      ffiRequireNonnull_iff.mp hargs.1,
      ffiRequireLen_iff.mp hargs.2⟩
  · rw [ite_eq_right hpre] at h
    simp at h

/- ── Lying foreign code: the counterexamples ──
   One concrete boundary throughout: lent buffer
   `[10, 14)`, expected tag 7, caller depth 2,
   private cell 3.  A valid return is
   `⟨10, 4, 7, 2, true⟩`; each liar breaks one
   clause. -/

/-- Lies about nonnull: returns a null pointer. -/
def ffiLyingNull : ForeignFn :=
  fun s => (s, ⟨0, 4, 7, 2, true⟩)

/-- Lies about length: one past capacity, so a
    caller trusting it reads cell 14, private. -/
def ffiLyingLen : ForeignFn :=
  fun s => (s, ⟨10, 5, 7, 2, true⟩)

/-- Lies about length the other way: negative. -/
def ffiLyingNegLen : ForeignFn :=
  fun s => (s, ⟨10, -1, 7, 2, true⟩)

/-- Lies about the tag: the caller would dispatch
    on variant 7, the payload is variant 8. -/
def ffiLyingTag : ForeignFn :=
  fun s => (s, ⟨10, 4, 8, 2, true⟩)

/-- Lies about the bound: a value from deeper than
    the caller's capsule, the escape XP3009 bans. -/
def ffiLyingBound : ForeignFn :=
  fun s => (s, ⟨10, 4, 7, 3, true⟩)

/-- Lies by aliasing: returns a pointer to private
    cell 3, handing the caller a second name for
    state it believed exclusive. -/
def ffiLyingAlias : ForeignFn :=
  fun s => (s, ⟨3, 4, 7, 2, true⟩)

/-- Lies by undeclared mutation: writes private
    cell 3, then returns a perfectly valid
    descriptor.  The most dangerous shape, because
    every descriptor check passes. -/
def ffiLyingMutate : ForeignFn :=
  fun s => (xUpdate s 3 999, ⟨10, 4, 7, 2, true⟩)

/-- Lies about liveness: the descriptor is valid
    but the result was already freed — the
    `owner`/`free` lie no descriptor check sees. -/
def ffiLyingDangling : ForeignFn :=
  fun s => (s, ⟨10, 4, 7, 2, false⟩)

/-- Wrong contents, valid everything: garbage
    written inside the lent buffer.  Safety-honest,
    functionally wrong. -/
def ffiWrongValue : ForeignFn :=
  fun s => (xUpdate s 10 999, ⟨10, 4, 7, 2, true⟩)

/-- Every descriptor liar is unsafe at this
    boundary, for every input store: null, length
    both ways, tag, bound and private alias each
    break call safety on their own. -/
theorem ffi_lying_descriptor_unsafe (s : FfiCells) :
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingNull s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingLen s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingNegLen s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingTag s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingBound s) ∧
    ¬ ffiCallSafe 10 4 7 2 s (ffiLyingAlias s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rintro ⟨-, h, -⟩
      simp [ffiLyingNull, ffiLyingLen, ffiLyingNegLen,
        ffiLyingTag, ffiLyingBound, ffiLyingAlias,
        ffiReturnChecked, ffiLent] at h

/-- The over-capacity length reaches a private cell:
    trusting it, the caller's last read is cell 14,
    outside the lent buffer, holding whatever
    private value was there. -/
theorem ffi_lying_len_reaches_private :
    ¬ ffiLent 10 4 14 ∧
    (fun i => if i = 14 then (777 : Int) else 0) 14 =
      777 :=
  ⟨by simp [ffiLent], rfl⟩

/-- The aliasing return breaks exclusivity: writing
    through the returned pointer writes private
    cell 3, visible under its private name. -/
theorem ffi_lying_alias_writes_private
    (s : FfiCells) :
    ¬ ffiLent 10 4 (ffiLyingAlias s).2.ptr ∧
    xUpdate s (ffiLyingAlias s).2.ptr 999 3 = 999 :=
  ⟨by simp [ffiLyingAlias, ffiLent],
   by simp [ffiLyingAlias, xUpdate]⟩

/-- Undeclared mutation breaks the frame invariant
    and honesty itself, behind a valid return. -/
theorem ffi_lying_mutate_unsafe :
    ¬ ffiCallSafe 10 4 7 2 (fun _ => 0)
      (ffiLyingMutate (fun _ => 0)) ∧
    ¬ ForeignHonest 10 4 7 2 ffiLyingMutate := by
  have hcell :
      (ffiLyingMutate (fun _ => (0 : Int))).1 3 =
        999 := by
    simp [ffiLyingMutate, xUpdate]
  constructor
  · rintro ⟨hframe, -⟩
    have h3 := hframe 3 (by simp [ffiLent])
    rw [hcell] at h3
    simp at h3
  · intro hh
    have h3 := (hh (fun _ => 0)).1 3
      (by simp [ffiLent])
    rw [hcell] at h3
    simp at h3

/-- Validation catches every descriptor liar: the
    checked call refuses each of their results.
    This is the half of the lie checks recover. -/
theorem ffi_checked_rejects_liars (s : FfiCells) :
    (ffiCheckedCall 10 4 7 2 ffiLyingNull s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingLen s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingNegLen s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingTag s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingBound s).2 =
      none ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingAlias s).2 =
      none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · unfold ffiCheckedCall
      rw [ite_eq_right]
      simp [ffiValidateReturn, ffiLyingNull,
        ffiLyingLen, ffiLyingNegLen, ffiLyingTag,
        ffiLyingBound, ffiLyingAlias]

/-- Validation cannot roll back undeclared
    mutation: the mutating liar's descriptor is
    accepted and private cell 3 is already changed.
    Post-return checks filter descriptors; they do
    not restore the store. -/
theorem ffi_checked_cannot_undo_mutation :
    (ffiCheckedCall 10 4 7 2 ffiLyingMutate
        (fun _ => 0)).2 = some ⟨10, 4, 7, 2, true⟩ ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingMutate
        (fun _ => 0)).1 3 = 999 := by
  constructor
  · unfold ffiCheckedCall
    rw [ite_eq_left (by
      simp [ffiLyingMutate, ffiValidateReturn])]
    rfl
  · simp [ffiCheckedCall, ffiLyingMutate, xUpdate,
      ffiValidateReturn]

/-- Validation cannot see liveness: the dangling
    liar passes every descriptor check and is
    accepted, yet its return is not safe.  Checked
    is not safe; the `owner`/`free` terms stay
    trusted. -/
theorem ffi_checked_cannot_see_dangling
    (s : FfiCells) :
    ffiValidateReturn 10 4 7 2
        (ffiLyingDangling s).2 = true ∧
    (ffiCheckedCall 10 4 7 2 ffiLyingDangling s).2 =
      some ⟨10, 4, 7, 2, false⟩ ∧
    ¬ ffiReturnSafe 10 4 7 2
      (ffiLyingDangling s).2 := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨-, hlive⟩
  simp [ffiLyingDangling] at hlive

/-- Safety is not correctness: wrong contents
    inside the lent buffer meet every safety clause
    — the function is honest by this contract —
    while the buffer holds garbage.  No boundary
    check distinguishes it from a correct result. -/
theorem ffi_safety_not_correctness :
    ForeignHonest 10 4 7 2 ffiWrongValue ∧
    ∀ s, (ffiWrongValue s).1 10 = 999 := by
  constructor
  · intro s
    refine ⟨fun i hi => ?_, ?_⟩
    · simp [ffiWrongValue, xUpdate]
      intro h10
      subst h10
      exact absurd ⟨by omega, by omega⟩ hi
    · refine ⟨?_, rfl⟩
      exact ⟨by simp [ffiWrongValue],
        by simp [ffiWrongValue, ffiLent],
        by simp [ffiWrongValue],
        by simp [ffiWrongValue],
        by simp [ffiWrongValue],
        by simp [ffiWrongValue]⟩
  · intro s
    simp [ffiWrongValue, xUpdate]

/-- The unconditional claim is false, not merely
    unproved: it is not the case that every foreign
    function preserves safety at this boundary. -/
theorem ffi_no_universal_foreign_safety :
    ¬ ∀ (f : ForeignFn) (s : FfiCells),
      ffiCallSafe 10 4 7 2 s (f s) := by
  intro hall
  exact (ffi_lying_descriptor_unsafe
    (fun _ => 0)).1 (hall ffiLyingNull (fun _ => 0))

/-- A declared contract with a conforming call site
    does not make the foreign side safe: XP3017
    finds nothing to flag, and the foreign function
    still lies.  The contract declares the boundary;
    it does not verify the implementation. -/
theorem ffi_contract_alone_not_safety :
    ∃ f : ForeignFn,
      contractViolated ⟨true, true, true, true⟩
          ⟨false, false, false, false⟩ = false ∧
      ¬ ForeignHonest 10 4 7 2 f :=
  ⟨ffiLyingMutate, rfl,
   ffi_lying_mutate_unsafe.2⟩

/-- A missing contract (the XP3018 warning class)
    is the same trust, undeclared: the warning
    fires, and nothing about the foreign function
    is thereby constrained. -/
theorem ffi_missing_contract_not_safety :
    ∃ f : ForeignFn,
      contractMissing true none = true ∧
      ¬ ForeignHonest 10 4 7 2 f :=
  ⟨ffiLyingMutate, rfl,
   ffi_lying_mutate_unsafe.2⟩

/-- What survives a lying foreign function is the
    XPhage side of the boundary, because it never
    depended on foreign behaviour: Logic and UI
    still hold no FFI capability (XP3010), no zone
    grants a mutable alias (XP3014), a revoked
    callback guard still refuses its work, and a
    provably violating call site is still flagged
    (XP3017).  These are guarantees about the
    program the compiler accepted, not about what
    foreign code does once running. -/
theorem ffi_lying_surviving_guarantees
    {c : Contract} {s : CallSite}
    (hc : c.nonnull = true)
    (hs : s.literalNull = true) (work : Int) :
    zoneAllows .logic .ffi = false ∧
    zoneAllows .ui .ffi = false ∧
    (∀ z : Zone, zoneAllows z .mutAlias = false) ∧
    cbCall .revoked work = some (-1) ∧
    contractViolated c s = true :=
  ⟨rfl, rfl, mutAlias_never_allowed, rfl,
   contract_null_violation hc hs⟩

/- ── Mixed surface discipline: DRF-SC settled ──
   Boehm & Adve, "Foundations of the C++
   Concurrency Memory Model", PLDI 2008: a
   data-race-free program is given sequentially
   consistent semantics.  Lahav, Vafeiadis, Kang,
   Hur & Dreyer, "Repairing Sequential Consistency
   in C/C++11", PLDI 2017 (RC11): SC accesses
   restore the interleaving semantics when the
   program, under SC semantics, only has races on
   SC accesses.  The candidate-acyclicity section
   above left one regime stated: the mixed surface
   discipline, plain data guarded by
   acquire/release flags, where every mode is one
   of plain/acquire/release/acqRel (the surface
   has no relaxed and no SC).  This section
   settles that regime at the graph level, in
   both directions, and the negative direction is
   the headline: candidate acyclicity is FALSE
   for the mixed discipline.  Release/acquire
   store buffering still allows both reads stale
   — release orders prior accesses before the
   write and acquire orders later accesses after
   the read, but neither orders the write before
   the following read on the same thread, which
   is exactly the edge the store-buffering cycle
   needs.  The exhibited execution below uses
   only surface modes, is consistent and
   race-free, and is candidate-cyclic, so neither
   `rcScOrder` nor `rcScFullOrder` acyclicity
   follows from consistency, race-freedom and
   surface modes together.  This does not
   contradict Boehm & Adve or RC11: their
   guarantee is about SC accesses, and the
   surface has none, so there is no SC order for
   the flag accesses to be acyclic in; the
   candidate orders here are a would-be SC order
   the model never promised.  What does hold in
   the mixed regime is the guarded plain package.
   A single coherence step (rf, mo or fr) between
   two plain events is happens-before, in an
   arbitrary mixed execution: the step's
   endpoints conflict, so race-freedom (across
   threads) or po totality (within one) makes
   them hb-comparable, and coherence forbids the
   reverse direction.  The closure form needs one
   more hypothesis, a plain-location discipline
   (a location accessed plainly is accessed only
   plainly), because an eco path between plain
   reads can pass through an atomic write —
   fr then rf — with no hb between the reads.
   Under that discipline every event on an eco
   path between plain events is plain, so eco
   between plain events is hb, and the plain
   candidate order (hb plus eco between plain
   events, closed) is acyclic: it collapses into
   hb.  Without the discipline, the step form of
   that order (hb plus plain-plain coherence
   steps) is still acyclic.  So any candidate
   cycle in a mixed execution must use a
   coherence step touching a non-plain event —
   in the exhibited cycle, the fr steps out of
   the acquire reads.  Still stated, not
   claimed: the surface-to-graph translation
   (that surface executions produce exactly
   these graphs, with the plain-location
   discipline and po totality), and any SC
   semantics for flag accesses themselves. -/

/-- A surface mode: plain, acquire, release or
    acq-rel.  The surface produces no relaxed and
    no SC accesses. -/
def rcSurfaceMode (m : RCMode) : Prop :=
  m = .plain ∨ m = .acquire ∨
  m = .release ∨ m = .acqRel

/-- Store buffering in surface modes only:
    0 = init `x` (plain), 1 = release write `x`
    (thread 0), 2 = acquire read `y` stale
    (thread 0), 3 = release write `y` (thread 1),
    4 = acquire read `x` stale (thread 1),
    5 = init `y` (plain).  Events past 5 are
    padding plain writes to fresh locations. -/
def rcSbSurface : RCExec where
  lab n := match n with
    | 0 => ⟨2, 0, 0, .write, .plain⟩
    | 1 => ⟨0, 0, 1, .write, .release⟩
    | 2 => ⟨0, 1, 0, .read, .acquire⟩
    | 3 => ⟨1, 1, 1, .write, .release⟩
    | 4 => ⟨1, 0, 0, .read, .acquire⟩
    | 5 => ⟨2, 1, 0, .write, .plain⟩
    | m + 6 => ⟨2, m + 2, 0, .write, .plain⟩
  po a b := (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)
  rf a b := (a = 5 ∧ b = 2) ∨ (a = 0 ∧ b = 4)
  mo a b := (a = 0 ∧ b = 1) ∨ (a = 5 ∧ b = 3)

/-- Every event of the exhibited execution has a
    surface mode: no relaxed, no SC anywhere. -/
theorem rcSbSurface_surface (n : Nat) :
    rcSurfaceMode (rcSbSurface.lab n).mode := by
  rcases n with _|_|_|_|_|_|_|n <;>
    simp [rcSbSurface, rcSurfaceMode]

theorem rcSbSurface_kind_ne_rmw (n : Nat) :
    (rcSbSurface.lab n).kind ≠ .rmw := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | m + 6 =>
      show (⟨2, m + 2, 0, .write, .plain⟩ :
        RCEv).kind ≠ .rmw
      intro h
      cases h

theorem rcSbSurface_read_cases {n : Nat}
    (h : rcIsRead (rcSbSurface.lab n)) :
    n = 2 ∨ n = 4 := by
  match n, h with
  | 0, h => exact absurd h (by
      simp [rcSbSurface, rcIsRead])
  | 1, h => exact absurd h (by
      simp [rcSbSurface, rcIsRead])
  | 2, _ => exact Or.inl rfl
  | 3, h => exact absurd h (by
      simp [rcSbSurface, rcIsRead])
  | 4, _ => exact Or.inr rfl
  | 5, h => exact absurd h (by
      simp [rcSbSurface, rcIsRead])
  | m + 6, h => exact absurd h (by
      show ¬ rcIsRead (⟨2, m + 2, 0, .write,
        .plain⟩ : RCEv)
      simp [rcIsRead])

/-- The plain events are exactly the initial and
    padding writes, all on the padding thread:
    a plain-plain pair never spans two threads,
    which is what makes the execution race-free
    below. -/
theorem rcSbSurface_plain_tid {n : Nat}
    (h : (rcSbSurface.lab n).mode = .plain) :
    (rcSbSurface.lab n).tid = 2 := by
  rcases n with _|_|_|_|_|_|_|n <;>
    simp_all [rcSbSurface]

/-- Release sequences in the exhibited execution
    are trivial: program order only reaches the
    two reads, and there are no RMWs, so neither
    release-sequence step can fire. -/
theorem rcSbSurface_rs_eq {w w' : Nat}
    (h : RcRs rcSbSurface w w') : w = w' := by
  induction h with
  | refl _ => rfl
  | poLoc _ hpo hw _ _ _ =>
      rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [rcSbSurface, rcIsWrite] at hw
  | rmw _ _ hk _ =>
      exact absurd hk (rcSbSurface_kind_ne_rmw _)

/-- No synchronizes-with edge: both reads read
    from plain initial writes, which do not
    release, and no fence precedes them in
    program order.  The release writes are never
    read, so they synchronize with nothing —
    the whole reason the stale outcome survives
    release/acquire. -/
theorem rcSbSurface_no_sw {a b : Nat} :
    ¬ rcSw rcSbSurface a b := by
  rintro ⟨w, w', r, hhead, hrs, hrf, -⟩
  have hw : w = w' := rcSbSurface_rs_eq hrs
  rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hhead with ⟨rfl, -, hrel⟩ |
      ⟨-, -, hpo, -⟩
  · rw [hw] at hrel
    simp [rcSbSurface, rcReleases] at hrel
  · rcases hpo with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      omega
  · rw [hw] at hrel
    simp [rcSbSurface, rcReleases] at hrel
  · rcases hpo with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      omega

/-- The exhibited surface store-buffering
    execution is RC11-consistent: both acquire
    reads stale is allowed with release writes,
    exactly as with relaxed accesses. -/
theorem rcSbSurface_consistent :
    RCConsistent rcSbSurface := by
  have hhb : ∀ a b, rcHb rcSbSurface a b →
      (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) := by
    intro a b h
    induction h with
    | base h =>
        rcases h with h | h
        · exact h
        · exact absurd h rcSbSurface_no_sw
    | trans _ _ ih1 ih2 =>
        rcases ih1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ih2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          omega
  have heco : ∀ a b, rcEco rcSbSurface a b →
      (a = 5 ∧ (b = 2 ∨ b = 3)) ∨
      (a = 0 ∧ (b = 4 ∨ b = 1)) ∨
      (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 1) := by
    intro a b h
    induction h with
    | base h =>
        rcases h with h | h | h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
          · exact Or.inl ⟨rfl, Or.inr rfl⟩
        · obtain ⟨w, hrf, hmo⟩ := h
          rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hmo with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · omega
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · omega
    | trans _ _ ih1 ih2 =>
        rcases ih1 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ih2 with ⟨h1, hc⟩ | ⟨h1, hc⟩ |
          ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp_all <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro a h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl,
        by decide⟩
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro b hb
    rcases rcSbSurface_read_cases hb with rfl | rfl
    · exact ⟨5, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Or.inl rfl, Or.inl rfl, rfl, by decide⟩
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro a b hwa hwb hloc hne
    rcases a with _|_|_|_|_|_|_|a <;>
      rcases b with _|_|_|_|_|_|_|m <;>
      simp_all [rcSbSurface, rcIsWrite] <;> omega
  · intro a b hhb' hback
    rcases hhb a b hhb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hback with h | h
      · omega
      · rcases heco 2 1 h with ⟨h1, -⟩ | ⟨h1, -⟩ |
          ⟨-, h2⟩ | ⟨h1, -⟩ <;> omega
    · rcases hback with h | h
      · omega
      · rcases heco 4 3 h with ⟨h1, -⟩ | ⟨h1, -⟩ |
          ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
  · intro w r x hrmw _ _
    exact absurd hrmw (rcSbSurface_kind_ne_rmw r)
  · intro a h
    have hempty : ∀ x y, rcPsc rcSbSurface x y →
        False := by
      intro x y hxy
      induction hxy with
      | @base x y h =>
          rcases rcSbSurface_surface x with
            hm | hm | hm | hm <;>
            rw [hm] at h <;> cases h.1
      | trans _ _ ih1 _ => exact ih1
    exact hempty a a h
  · intro a h
    have hshape : ∀ x y,
        RCClos (fun u v => rcSbSurface.po u v ∨
          rcSbSurface.rf u v) x y →
        (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 5) ∧
        (y = 2 ∨ y = 4) := by
      intro x y hxy
      induction hxy with
      | base h =>
          rcases h with h | h <;>
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by simp, by simp⟩
      | trans _ _ ih1 ih2 =>
          rcases ih1 with ⟨-, hb⟩
          rcases ih2 with ⟨hb', -⟩
          rcases hb with rfl | rfl <;>
            rcases hb' with h | h | h | h <;> omega
    obtain ⟨h1, h2⟩ := hshape a a h
    rcases h1 with rfl | rfl | rfl | rfl <;>
      rcases h2 with h | h <;> omega

/-- The exhibited execution is race-free: the
    only plain events are the initial and padding
    writes, all on one thread, so no plain-plain
    pair spans two threads.  The flag accesses
    are atomic and never race. -/
theorem rcSbSurface_raceFree :
    rcRaceFree rcSbSurface := by
  intro a b h
  have ha := rcSbSurface_plain_tid h.2.2.1
  have hb := rcSbSurface_plain_tid h.2.2.2.1
  exact h.2.1 (ha.trans hb.symm)

/-- The exhibited execution is candidate-cyclic:
    release write `x`, acquire read `y` stale,
    release write `y`, acquire read `x` stale —
    hb across each thread, fr back across.  This
    is the store-buffering cycle SC forbids and
    release/acquire allows. -/
theorem rcSbSurface_scOrder_cycle :
    rcScOrder rcSbSurface 1 1 := by
  have hb12 : rcHb rcSbSurface 1 2 :=
    .base (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have fr23 : rcFr rcSbSurface 2 3 :=
    ⟨5, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hb34 : rcHb rcSbSurface 3 4 :=
    .base (Or.inl (Or.inr ⟨rfl, rfl⟩))
  have fr41 : rcFr rcSbSurface 4 1 :=
    ⟨0, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact rcScOrder_trans
    (rcScOrder_trans
      (rcScOrder_trans (rcScOrder_of_hb hb12)
        (rcScOrder_of_fr fr23))
      (rcScOrder_of_hb hb34))
    (rcScOrder_of_fr fr41)

/-- Candidate acyclicity is not derivable for
    the mixed surface discipline: consistency,
    race-freedom and surface modes on every event
    together still allow the store-buffering
    cycle.  The missing ingredient is SC accesses
    for the races to be restricted to, in Lahav
    et al.'s (PLDI 2017) formulation, and the
    surface has none. -/
theorem rcMixed_scOrder_acyclic_not_derivable :
    ¬ ∀ G : RCExec, RCConsistent G →
      rcRaceFree G →
      (∀ e, rcSurfaceMode (G.lab e).mode) →
      ∀ a, ¬ rcScOrder G a a :=
  fun h => h rcSbSurface rcSbSurface_consistent
    rcSbSurface_raceFree rcSbSurface_surface 1
    rcSbSurface_scOrder_cycle

/-- The full candidate order is likewise cyclic
    in the mixed surface discipline, by the same
    exhibited execution. -/
theorem rcMixed_scFullOrder_acyclic_not_derivable :
    ¬ ∀ G : RCExec, RCConsistent G →
      rcRaceFree G →
      (∀ e, rcSurfaceMode (G.lab e).mode) →
      ∀ a, ¬ rcScFullOrder G a a :=
  fun h => h rcSbSurface rcSbSurface_consistent
    rcSbSurface_raceFree rcSbSurface_surface 1
    (rcDrfSc_scOrder_le_full
      rcSbSurface_scOrder_cycle)

/-- The plain-location discipline: a location
    accessed plainly is accessed only plainly, so
    every location is plain-only or plain-free.
    This is the graph form of plain data guarded
    by flags on their own locations.  It applies
    to every event in the graph, initial writes
    included; whether surface executions satisfy
    it is the surface-to-graph translation, not
    claimed here. -/
def rcPlainLocDiscipline (G : RCExec) : Prop :=
  ∀ a b, (G.lab a).loc = (G.lab b).loc →
    (G.lab a).mode = .plain →
    (G.lab b).mode = .plain

/-- Coherence order never changes location: rf,
    mo and fr each stay within one location, and
    so does their closure. -/
theorem rcMixed_eco_loc {G : RCExec}
    (hG : RCConsistent G) {a b : Nat}
    (h : rcEco G a b) :
    (G.lab a).loc = (G.lab b).loc := by
  induction h with
  | @base a b h =>
      rcases h with h | h | h
      · exact (hG.rf_shape h).2.2.1
      · exact (hG.mo_shape h).2.2.1
      · obtain ⟨w, hrf, hmo⟩ := h
        exact ((hG.rf_shape hrf).2.2.1).symm.trans
          (hG.mo_shape hmo).2.2.1
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- One coherence step between plain events is
    happens-before, in an arbitrary mixed
    execution — the other events may have any
    modes, and no location discipline is needed.
    The step's endpoints conflict, so they are
    hb-comparable (race-freedom across threads,
    po totality within one), and coherence
    forbids the direction against the step.  The
    no-RMW hypothesis excludes the fr self-loop;
    po totality is explicit because the model's
    po axioms omit it. -/
theorem rcMixed_plain_eco_step_hb {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a)
    {a b : Nat}
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain)
    (hstep : G.rf a b ∨ G.mo a b ∨ rcFr G a b) :
    rcHb G a b := by
  have hconf : rcConflict G a b := by
    rcases hstep with h | h | h
    · obtain ⟨hw, -, hloc, -, hne⟩ :=
        hG.rf_shape h
      exact ⟨hloc, hne, Or.inl hw⟩
    · obtain ⟨hwa, -, hloc, hne⟩ :=
        hG.mo_shape h
      exact ⟨hloc, hne, Or.inl hwa⟩
    · obtain ⟨w, hrf, hmo⟩ := h
      obtain ⟨-, -, hloc1, -, -⟩ := hG.rf_shape hrf
      obtain ⟨-, hwb, hloc2, -⟩ := hG.mo_shape hmo
      have hne : a ≠ b := by
        intro heq
        subst heq
        exact hnormw a
          (rcDrfSc_fr_self_rmw hG ⟨w, hrf, hmo⟩)
      exact ⟨hloc1.symm.trans hloc2, hne,
        Or.inr hwb⟩
  have heco : rcEco G a b := by
    rcases hstep with h | h | h
    · exact .base (Or.inl h)
    · exact .base (Or.inr (Or.inl h))
    · exact .base (Or.inr (Or.inr h))
  have hcomp : rcHb G a b ∨ rcHb G b a := by
    by_cases htid : (G.lab a).tid = (G.lab b).tid
    · rcases hpo a b hconf.2.1 htid with h | h
      · exact Or.inl (.base (Or.inl h))
      · exact Or.inr (.base (Or.inl h))
    · exact rcRaceFree_comparable hdrf hconf htid
        ha hb
  rcases hcomp with h | h
  · exact h
  · exact False.elim
      (rcDrfSc_hb_eco_acyclic hG h heco)

/-- Coherence order between plain events is
    happens-before in a mixed execution under
    the plain-location discipline: every event
    on the eco path shares the endpoints'
    location, so the discipline makes it plain,
    and each step is hb by the step lemma.  This
    is the guarded visibility statement: plain
    data ordered by coherence is ordered by
    synchronization.  Without the discipline the
    closure form fails — an eco path between
    plain reads through an atomic write (fr
    then rf) need not be hb. -/
theorem rcMixed_plain_eco_hb {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hdisc : rcPlainLocDiscipline G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    ∀ {a b : Nat},
      (G.lab a).mode = .plain →
      (G.lab b).mode = .plain →
      rcEco G a b → rcHb G a b := by
  intro a b ha hb h
  induction h with
  | @base a b h =>
      exact rcMixed_plain_eco_step_hb hG hdrf
        hnormw hpo ha hb h
  | @trans a c b h1 h2 ih1 ih2 =>
      have hc : (G.lab c).mode = .plain :=
        hdisc a c (rcMixed_eco_loc hG h1) ha
      exact .trans (ih1 ha hc) (ih2 hc hb)

/-- The plain candidate edges: happens-before,
    plus coherence order between plain events. -/
def rcPlainScRel (G : RCExec) (a b : Nat) : Prop :=
  rcHb G a b ∨
  ((G.lab a).mode = .plain ∧
    (G.lab b).mode = .plain ∧ rcEco G a b)

/-- The plain candidate order: those edges,
    closed.  It is the restriction of the full
    candidate order that the guarded discipline
    can keep acyclic. -/
def rcPlainScOrder (G : RCExec) :
    Nat → Nat → Prop :=
  RCClos (rcPlainScRel G)

/-- The plain candidate order is contained in
    the full candidate order, edge by edge. -/
theorem rcMixed_plainScOrder_le_full {G : RCExec}
    {a b : Nat} (h : rcPlainScOrder G a b) :
    rcScFullOrder G a b := by
  induction h with
  | @base a b h =>
      rcases h with h | ⟨-, -, h⟩
      · exact .base (Or.inl h)
      · exact .base (Or.inr h)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The plain candidate order is acyclic in the
    mixed regime under the plain-location
    discipline: every plain candidate edge is
    happens-before, so the order collapses into
    hb, which coherence keeps irreflexive.  The
    full candidate order does not share this —
    its cycles run through coherence steps
    touching flag events, as the exhibited
    store-buffering execution shows. -/
theorem rcMixed_plainScOrder_acyclic {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hdisc : rcPlainLocDiscipline G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    ∀ a, ¬ rcPlainScOrder G a a := by
  have key : ∀ x y, rcPlainScOrder G x y →
      rcHb G x y := by
    intro x y h
    induction h with
    | @base x y h =>
        rcases h with h | ⟨hx, hy, heco⟩
        · exact h
        · exact rcMixed_plain_eco_hb hG hdrf hdisc
            hnormw hpo hx hy heco
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  intro a h
  exact rcHb_irrefl hG a (key a a h)

/-- The step form of the plain candidate edges:
    happens-before, plus single coherence steps
    between plain events. -/
def rcPlainStepScRel (G : RCExec)
    (a b : Nat) : Prop :=
  rcHb G a b ∨
  ((G.lab a).mode = .plain ∧
    (G.lab b).mode = .plain ∧
    (G.rf a b ∨ G.mo a b ∨ rcFr G a b))

/-- The step form of the plain candidate order,
    closed. -/
def rcPlainStepScOrder (G : RCExec) :
    Nat → Nat → Prop :=
  RCClos (rcPlainStepScRel G)

/-- The step form is contained in the full
    candidate order, edge by edge. -/
theorem rcMixed_plainStepScOrder_le_full
    {G : RCExec} {a b : Nat}
    (h : rcPlainStepScOrder G a b) :
    rcScFullOrder G a b := by
  induction h with
  | @base a b h =>
      rcases h with h | ⟨-, -, h⟩
      · exact .base (Or.inl h)
      · rcases h with h | h | h
        · exact rcScFullOrder_of_rf h
        · exact rcScFullOrder_of_mo h
        · exact rcScFullOrder_of_fr h
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The step form is acyclic with no location
    discipline at all: each plain-plain coherence
    step is already happens-before.  Together
    with the exhibited cycle this pins down where
    candidate cycles in mixed executions live —
    a cycle must use a coherence step touching a
    non-plain event, never only hb and
    plain-plain steps. -/
theorem rcMixed_plainStepScOrder_acyclic
    {G : RCExec} (hG : RCConsistent G)
    (hdrf : rcRaceFree G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    ∀ a, ¬ rcPlainStepScOrder G a a := by
  have key : ∀ x y, rcPlainStepScOrder G x y →
      rcHb G x y := by
    intro x y h
    induction h with
    | @base x y h =>
        rcases h with h | ⟨hx, hy, hstep⟩
        · exact h
        · exact rcMixed_plain_eco_step_hb hG hdrf
            hnormw hpo hx hy hstep
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  intro a h
  exact rcHb_irrefl hG a (key a a h)

/-- The guarded package, assembled: in a
    consistent, race-free mixed execution under
    the plain-location discipline (no RMW, po
    total within a thread), coherence order
    between plain events is happens-before, the
    plain candidate order is acyclic and sits
    inside the full candidate order, and
    conflicting plain accesses from different
    threads are happens-before comparable.  The
    full candidate order itself is not acyclic
    in this regime — that is the negative half
    above, and no part of this package claims
    it. -/
theorem rcMixed_guarded_package {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    (hdisc : rcPlainLocDiscipline G)
    (hnormw : ∀ e, (G.lab e).kind ≠ .rmw)
    (hpo : ∀ a b, a ≠ b →
      (G.lab a).tid = (G.lab b).tid →
      G.po a b ∨ G.po b a) :
    (∀ {a b : Nat},
      (G.lab a).mode = .plain →
      (G.lab b).mode = .plain →
      rcEco G a b → rcHb G a b) ∧
    (∀ a, ¬ rcPlainScOrder G a a) ∧
    (∀ {a b : Nat}, rcPlainScOrder G a b →
      rcScFullOrder G a b) ∧
    (∀ {a b : Nat}, rcConflict G a b →
      (G.lab a).tid ≠ (G.lab b).tid →
      (G.lab a).mode = .plain →
      (G.lab b).mode = .plain →
      rcHb G a b ∨ rcHb G b a) :=
  ⟨rcMixed_plain_eco_hb hG hdrf hdisc hnormw hpo,
   rcMixed_plainScOrder_acyclic hG hdrf hdisc
     hnormw hpo,
   fun h => rcMixed_plainScOrder_le_full h,
   fun hconf htid ha hb =>
     rcRaceFree_comparable hdrf hconf htid ha hb⟩


/- ── Surface-to-graph translation core ──
   Until now every execution graph above was written
   by hand: a labelling and `po`/`rf`/`mo` relations
   posited directly.  This section connects a surface
   concurrent program to those graphs, in the
   candidate-execution sense of Batty, Owens, Sarkar,
   Sewell & Weber, "Mathematizing C++ Concurrency"
   (POPL 2011): a program determines its events and
   program order; a candidate execution additionally
   chooses `rf` (which write each read reads from)
   and `mo` (modification order), and consistency
   (here `RCConsistent`, the RC11 axioms of Lahav,
   Vafeiadis, Kang, Hur & Dreyer, "Repairing
   Sequential Consistency in C/C++11", PLDI 2017)
   judges the choice.  The translation below is
   exactly that split: `surfExec prog rf mo` builds
   the graph, with `rf`/`mo` supplied as candidate
   choices, not generated by an operational
   semantics.

   Encoding, chosen for provability.  A program is a
   list of threads, each thread a list of surface
   accesses; events are indices into the flattened
   list, and each access carries its own thread id,
   so no (tid, position) pair encoding has to be
   inverted in proofs.  `po a b` is `a < b`, both in
   bounds, same thread id — index order within a
   thread is program order because flattening keeps
   each thread's accesses in list order (accesses of
   different threads interleave in the flat list, but
   `po` only relates same-thread pairs, so the
   interleaving is inert).  Initial writes are
   accesses of their own thread (`initWrite`), the
   usual "initial thread" device.

   What is proved: `po` of a translated program is
   irreflexive, transitive, thread-respecting and
   total within a thread; translation preserves
   tid/loc/val/kind/mode of every in-bounds event;
   surface modes are only plain/acquire/release/
   acqRel and no surface event is a fence, by
   construction of the access type; every access
   written in some thread occurs as some event; the
   guarded message-passing surface program (plain
   data write, release flag write ‖ acquire flag
   read, plain data read) has no consistent
   candidate execution in which the flag read sees
   the flag write and the data read still sees the
   initial write (reusing `rcMessagePassing`), and
   its data pair is race-free when the flag edge is
   present; and the surface race predicate, stated
   on accesses, holds exactly when `rcRace` holds
   on the translated graph.

   Honest scope.  `rf`/`mo` are candidate choices
   handed to the translation: nothing here shows a
   choice is reachable by running the program, and
   no operational semantics generates executions.
   Control flow is absent — accesses are a fixed
   list, so value-dependent branching (a read whose
   value decides which accesses exist), loops,
   spawn/join, locks and fences are not modelled;
   a read's `val` is the value the candidate
   execution says it observed, constrained only
   through `rf_shape` when consistency is assumed.
   An RMW carries one value (the graph labelling
   has one `val` field), so read-value and
   written-value of an RMW are not distinguished.
   `RCExec` has no finite event set — `lab` is
   total on `Nat` — so out-of-bounds indices get a
   default labelling and every theorem here
   quantifies over in-bounds events; assuming
   `RCConsistent` of a translated graph also
   constrains those default events (e.g.
   `rf_complete`), a pre-existing artefact of the
   graph type that this section inherits, not
   removes.  Likewise the initial thread is an
   ordinary thread for `po`/`rcRace`: RC11 instead
   orders initial writes before everything and
   excludes them from races, which `RCConsistent`'s
   `po_tid` cannot express, so a plain access
   conflicting with an initial write counts as a
   race here unless happens-before orders them —
   race-freedom claims over translated programs
   must exclude initial-write pairs until the graph
   type grows an initial-event notion.  No claim
   that the compiler emits this program shape, and
   no DRF-SC theorem, is made. -/

/-- One surface access.  The constructors are the
    whole surface fragment: plain read/write,
    acquire read, release write, acq-rel RMW, and
    initial write.  There is no constructor for a
    relaxed or SC access or a fence, so those modes
    cannot arise from translation.  `val` on a read
    is the value the candidate execution observes;
    on a write, the value written. -/
inductive SurfAccess where
  | plainRead (tid loc val : Nat)
  | plainWrite (tid loc val : Nat)
  | acquireRead (tid loc val : Nat)
  | releaseWrite (tid loc val : Nat)
  | acqRelRmw (tid loc val : Nat)
  | initWrite (tid loc : Nat)
  deriving DecidableEq, Repr

def surfTid : SurfAccess → Nat
  | .plainRead t _ _ => t
  | .plainWrite t _ _ => t
  | .acquireRead t _ _ => t
  | .releaseWrite t _ _ => t
  | .acqRelRmw t _ _ => t
  | .initWrite t _ => t

def surfLoc : SurfAccess → Nat
  | .plainRead _ l _ => l
  | .plainWrite _ l _ => l
  | .acquireRead _ l _ => l
  | .releaseWrite _ l _ => l
  | .acqRelRmw _ l _ => l
  | .initWrite _ l => l

/-- Observed/written value; initial writes write 0,
    matching the graph convention above. -/
def surfVal : SurfAccess → Nat
  | .plainRead _ _ v => v
  | .plainWrite _ _ v => v
  | .acquireRead _ _ v => v
  | .releaseWrite _ _ v => v
  | .acqRelRmw _ _ v => v
  | .initWrite _ _ => 0

def surfKind : SurfAccess → RCKind
  | .plainRead _ _ _ => .read
  | .plainWrite _ _ _ => .write
  | .acquireRead _ _ _ => .read
  | .releaseWrite _ _ _ => .write
  | .acqRelRmw _ _ _ => .rmw
  | .initWrite _ _ => .write

def surfMode : SurfAccess → RCMode
  | .plainRead _ _ _ => .plain
  | .plainWrite _ _ _ => .plain
  | .acquireRead _ _ _ => .acquire
  | .releaseWrite _ _ _ => .release
  | .acqRelRmw _ _ _ => .acqRel
  | .initWrite _ _ => .plain

/-- The graph event a surface access becomes. -/
def SurfAccess.toEv (a : SurfAccess) : RCEv where
  tid := surfTid a
  loc := surfLoc a
  val := surfVal a
  kind := surfKind a
  mode := surfMode a

/-- Surface modes only: plain, acquire, release or
    acq-rel — never relaxed, never SC. -/
theorem surfMode_surface (a : SurfAccess) :
    surfMode a = .plain ∨ surfMode a = .acquire ∨
    surfMode a = .release ∨
    surfMode a = .acqRel := by
  cases a <;> simp [surfMode]

theorem surfMode_not_relaxed_sc (a : SurfAccess) :
    surfMode a ≠ .relaxed ∧ surfMode a ≠ .sc := by
  cases a <;> simp [surfMode]

/-- No surface access is a fence. -/
theorem surfKind_not_fence (a : SurfAccess) :
    surfKind a ≠ .fence := by
  cases a <;> simp [surfKind]

def surfIsWrite (a : SurfAccess) : Prop :=
  surfKind a = .write ∨ surfKind a = .rmw

/-- A surface program: threads as lists of accesses. -/
abbrev SurfProg := List (List SurfAccess)

/-- Labelling of the default event at out-of-bounds
    indices (the graph type's `lab` is total).  No
    theorem below speaks about such indices. -/
def surfDefault : SurfAccess := .plainRead 0 0 0

/-- Program order of a translated program: earlier
    flat index, both in bounds, same thread. -/
def surfPo (prog : SurfProg) (a b : Nat) : Prop :=
  a < b ∧ a < prog.flatten.length ∧
  b < prog.flatten.length ∧
  surfTid (prog.flatten.getD a surfDefault) =
    surfTid (prog.flatten.getD b surfDefault)

/-- Candidate-execution generation: the program
    fixes events, labelling and `po`; `rf` and `mo`
    are the candidate choices consistency judges. -/
def surfExec (prog : SurfProg)
    (rf mo : Nat → Nat → Prop) : RCExec where
  lab := fun i =>
    (prog.flatten.getD i surfDefault).toEv
  po := surfPo prog
  rf := rf
  mo := mo

/-- In bounds, the labelling is exactly the access
    written at that flat index. -/
theorem surfExec_lab_of_lt {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {i : Nat}
    (hi : i < prog.flatten.length) :
    (surfExec prog rf mo).lab i =
      (prog.flatten[i]).toEv := by
  show (prog.flatten.getD i surfDefault).toEv = _
  rw [List.getD, List.getElem?_eq_getElem hi]
  rfl

/-- Translation preserves every field of an
    in-bounds event. -/
theorem surfExec_preserves {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {i : Nat}
    (hi : i < prog.flatten.length) :
    ((surfExec prog rf mo).lab i).tid =
      surfTid (prog.flatten[i]) ∧
    ((surfExec prog rf mo).lab i).loc =
      surfLoc (prog.flatten[i]) ∧
    ((surfExec prog rf mo).lab i).val =
      surfVal (prog.flatten[i]) ∧
    ((surfExec prog rf mo).lab i).kind =
      surfKind (prog.flatten[i]) ∧
    ((surfExec prog rf mo).lab i).mode =
      surfMode (prog.flatten[i]) := by
  rw [surfExec_lab_of_lt hi]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every in-bounds event of a translated program
    has a surface mode — no relaxed, no SC — and is
    not a fence. -/
theorem surfExec_mode_surface {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {i : Nat}
    (hi : i < prog.flatten.length) :
    ((surfExec prog rf mo).lab i).mode ≠ .relaxed ∧
    ((surfExec prog rf mo).lab i).mode ≠ .sc ∧
    ((surfExec prog rf mo).lab i).kind ≠ .fence := by
  have h := surfExec_preserves (rf := rf)
    (mo := mo) hi
  rw [h.2.2.2.2, h.2.2.2.1]
  exact ⟨(surfMode_not_relaxed_sc _).1,
    (surfMode_not_relaxed_sc _).2,
    surfKind_not_fence _⟩

/-- Every access written in some thread occurs as
    some event of the translated graph, with its
    own labelling. -/
theorem surfEvent_of_mem {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    {thread : List SurfAccess} {a : SurfAccess}
    (hthread : thread ∈ prog) (ha : a ∈ thread) :
    ∃ i, i < prog.flatten.length ∧
      (surfExec prog rf mo).lab i = a.toEv := by
  have hmem : a ∈ prog.flatten :=
    List.mem_flatten.mpr ⟨thread, hthread, ha⟩
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  exact ⟨i, hi, by rw [surfExec_lab_of_lt hi, hget]⟩

/-- Translated `po` is irreflexive. -/
theorem surfPo_irrefl (prog : SurfProg) (a : Nat) :
    ¬ surfPo prog a a :=
  fun h => Nat.lt_irrefl a h.1

/-- Translated `po` is transitive. -/
theorem surfPo_trans {prog : SurfProg} {a b c : Nat}
    (h1 : surfPo prog a b) (h2 : surfPo prog b c) :
    surfPo prog a c :=
  ⟨Nat.lt_trans h1.1 h2.1, h1.2.1, h2.2.2.1,
    h1.2.2.2.trans h2.2.2.2⟩

/-- Translated `po` only relates events of one
    thread, in the graph labelling. -/
theorem surfPo_tid {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {a b : Nat}
    (h : surfPo prog a b) :
    ((surfExec prog rf mo).lab a).tid =
      ((surfExec prog rf mo).lab b).tid := by
  have ha := (surfExec_preserves (rf := rf)
    (mo := mo) h.2.1).1
  have hb := (surfExec_preserves (rf := rf)
    (mo := mo) h.2.2.1).1
  rw [ha, hb]
  have hget : ∀ {i : Nat}
      (hi : i < prog.flatten.length),
      prog.flatten.getD i surfDefault =
        prog.flatten[i] := by
    intro i hi
    simp [List.getD, List.getElem?_eq_getElem hi]
  rw [← hget h.2.1, ← hget h.2.2.1]
  exact h.2.2.2

/-- The `po` well-formedness that `RCConsistent`
    demands holds of every translated program,
    whatever candidate `rf`/`mo` are chosen; only
    the `rf`/`mo` axioms and the four consistency
    axioms remain for a candidate to satisfy. -/
theorem surfExec_po_wellformed (prog : SurfProg)
    (rf mo : Nat → Nat → Prop) :
    (∀ a, ¬ (surfExec prog rf mo).po a a) ∧
    (∀ {a b c}, (surfExec prog rf mo).po a b →
      (surfExec prog rf mo).po b c →
      (surfExec prog rf mo).po a c) ∧
    (∀ {a b}, (surfExec prog rf mo).po a b →
      ((surfExec prog rf mo).lab a).tid =
        ((surfExec prog rf mo).lab b).tid) :=
  ⟨surfPo_irrefl prog,
    fun h1 h2 => surfPo_trans h1 h2,
    fun h => surfPo_tid h⟩

/-- `po` is total within a thread: two distinct
    in-bounds events of one thread are
    program-ordered one way or the other. -/
theorem surfPo_total_within_thread
    {prog : SurfProg} {a b : Nat}
    (ha : a < prog.flatten.length)
    (hb : b < prog.flatten.length)
    (htid : surfTid (prog.flatten[a]) =
      surfTid (prog.flatten[b]))
    (hne : a ≠ b) :
    surfPo prog a b ∨ surfPo prog b a := by
  have hget : ∀ {i : Nat}
      (hi : i < prog.flatten.length),
      prog.flatten.getD i surfDefault =
        prog.flatten[i] := by
    intro i hi
    simp [List.getD, List.getElem?_eq_getElem hi]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨h, ha, hb, by
      rw [hget ha, hget hb]; exact htid⟩
  · exact Or.inr ⟨h, hb, ha, by
      rw [hget hb, hget ha]; exact htid.symm⟩

/-- The guarded message-passing surface program.
    Thread 2 is the initial thread (data location 0
    starts at 0); thread 0 writes data 1 plainly,
    then release-writes flag location 1; thread 1
    acquire-reads the flag, then reads the data.
    Flat event indices: 0 initial write, 1 data
    write, 2 flag write, 3 flag read, 4 data read
    (its `val` 0 is the stale observation). -/
def surfMpProg : SurfProg :=
  [[.initWrite 2 0],
   [.plainWrite 0 0 1, .releaseWrite 0 1 1],
   [.acquireRead 1 1 1, .plainRead 1 0 0]]

theorem surfMp_events :
    surfMpProg.flatten.length = 5 ∧
    surfMpProg.flatten =
      [.initWrite 2 0, .plainWrite 0 0 1,
       .releaseWrite 0 1 1, .acquireRead 1 1 1,
       .plainRead 1 0 0] :=
  ⟨rfl, rfl⟩

/-- Program order of the message-passing program:
    data write before flag write, flag read before
    data read. -/
theorem surfMp_po :
    surfPo surfMpProg 1 2 ∧ surfPo surfMpProg 3 4 :=
  ⟨⟨by decide, by decide, by decide, rfl⟩,
   ⟨by decide, by decide, by decide, rfl⟩⟩

/-- Message passing at the surface: no candidate
    `rf`/`mo` makes the translated program
    consistent while the flag read reads from the
    flag write, the data read reads from the
    initial write, and modification order puts the
    initial write before the data write.  The stale
    outcome is forbidden for the surface program
    itself, by `rcMessagePassing` on its
    translation. -/
theorem surfMp_stale_inconsistent
    {rf mo : Nat → Nat → Prop}
    (hG : RCConsistent (surfExec surfMpProg rf mo))
    (hflag : rf 2 3) (hstale : rf 0 4)
    (hmo : mo 0 1) : False :=
  rcMessagePassing hG surfMp_po.1 surfMp_po.2 hflag
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    hstale hmo

/-- With the flag edge present, the plain data pair
    of the surface program does not race, in either
    direction: the release/acquire flag guards it. -/
theorem surfMp_data_no_race
    {rf mo : Nat → Nat → Prop} (hflag : rf 2 3) :
    ¬ rcRace (surfExec surfMpProg rf mo) 1 4 ∧
    ¬ rcRace (surfExec surfMpProg rf mo) 4 1 :=
  rcMp_data_no_race surfMp_po.1 surfMp_po.2 hflag
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

/-- A surface race, stated on the accesses of a
    program: in-bounds conflicting plain accesses
    of different threads, unordered by
    happens-before in the candidate execution
    either way. -/
def surfRace (prog : SurfProg)
    (rf mo : Nat → Nat → Prop) (a b : Nat) : Prop :=
  a < prog.flatten.length ∧
  b < prog.flatten.length ∧
  surfLoc (prog.flatten.getD a surfDefault) =
    surfLoc (prog.flatten.getD b surfDefault) ∧
  a ≠ b ∧
  (surfIsWrite (prog.flatten.getD a surfDefault) ∨
    surfIsWrite (prog.flatten.getD b surfDefault)) ∧
  surfTid (prog.flatten.getD a surfDefault) ≠
    surfTid (prog.flatten.getD b surfDefault) ∧
  surfMode (prog.flatten.getD a surfDefault) =
    .plain ∧
  surfMode (prog.flatten.getD b surfDefault) =
    .plain ∧
  ¬ rcHb (surfExec prog rf mo) a b ∧
  ¬ rcHb (surfExec prog rf mo) b a

/-- Surface race is exactly graph race: for
    in-bounds events, `surfRace` on the program
    holds iff `rcRace` holds on its translation.
    (Initial-write pairs included — see the scope
    note at the head of this section.) -/
theorem surfRace_iff_rcRace {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} {a b : Nat}
    (ha : a < prog.flatten.length)
    (hb : b < prog.flatten.length) :
    surfRace prog rf mo a b ↔
      rcRace (surfExec prog rf mo) a b := by
  have hpa := surfExec_preserves (rf := rf)
    (mo := mo) ha
  have hpb := surfExec_preserves (rf := rf)
    (mo := mo) hb
  have hga : prog.flatten.getD a surfDefault =
      prog.flatten[a] := by
    simp [List.getD, List.getElem?_eq_getElem ha]
  have hgb : prog.flatten.getD b surfDefault =
      prog.flatten[b] := by
    simp [List.getD, List.getElem?_eq_getElem hb]
  constructor
  · intro h
    obtain ⟨-, -, hloc, hne, hwrite, htid,
      hma, hmb, h1, h2⟩ := h
    rw [hga] at hloc hwrite htid hma
    rw [hgb] at hloc hwrite htid hmb
    refine ⟨⟨?_, hne, ?_⟩, ?_, ?_, ?_, h1, h2⟩
    · rw [hpa.2.1, hpb.2.1]; exact hloc
    · rcases hwrite with hw | hw
      · refine Or.inl ?_
        show ((surfExec prog rf mo).lab a).kind =
            .write ∨
          ((surfExec prog rf mo).lab a).kind = .rmw
        rw [hpa.2.2.2.1]; exact hw
      · refine Or.inr ?_
        show ((surfExec prog rf mo).lab b).kind =
            .write ∨
          ((surfExec prog rf mo).lab b).kind = .rmw
        rw [hpb.2.2.2.1]; exact hw
    · rw [hpa.1, hpb.1]; exact htid
    · rw [hpa.2.2.2.2]; exact hma
    · rw [hpb.2.2.2.2]; exact hmb
  · intro h
    obtain ⟨⟨hloc, hne, hwrite⟩, htid,
      hma, hmb, h1, h2⟩ := h
    rw [hpa.2.1, hpb.2.1] at hloc
    rw [hpa.1, hpb.1] at htid
    rw [hpa.2.2.2.2] at hma
    rw [hpb.2.2.2.2] at hmb
    refine ⟨ha, hb, ?_, hne, ?_, ?_, ?_, ?_, h1, h2⟩
    · rw [hga, hgb]; exact hloc
    · rw [hga, hgb]
      rcases hwrite with hw | hw
      · refine Or.inl ?_
        have hw' :
            ((surfExec prog rf mo).lab a).kind =
              .write ∨
            ((surfExec prog rf mo).lab a).kind =
              .rmw := hw
        rw [hpa.2.2.2.1] at hw'; exact hw'
      · refine Or.inr ?_
        have hw' :
            ((surfExec prog rf mo).lab b).kind =
              .write ∨
            ((surfExec prog rf mo).lab b).kind =
              .rmw := hw
        rw [hpb.2.2.2.1] at hw'; exact hw'
    · rw [hga, hgb]; exact htid
    · rw [hga]; exact hma
    · rw [hgb]; exact hmb


/- ── Compiler semantics composition core ──
   The backend cores above each prove preservation
   for one lowering of the `SExpr` arithmetic
   fragment in isolation: stack (`compile_preserves`),
   register (`compileR_preserves`), Lysogen x86_64
   emitter subset (`compileX_preserves`), LLVM
   emission subset (`compileL_preserves`) and, by
   instruction-for-instruction translation, the
   AArch64 subset (`compileA_translates`).  What a
   real compiler needs on top of per-pass results
   is the composition discipline that turns them
   into an end-to-end statement: passes are partial
   (compilation may fail), each pass preserves
   observable behaviour, and preservation of the
   parts is preservation of the pipeline.  That is
   the architecture of CompCert (Xavier Leroy,
   "Formal verification of a realistic compiler",
   Communications of the ACM 52(7), 2009): a
   compiler is a composition of passes between
   intermediate languages, each proved to preserve
   semantics, composed monadically so that failure
   of any pass is failure of the whole, and the
   composed theorem says a source program that does
   not go wrong compiles (when compilation
   succeeds) to a target with the same behaviour —
   in particular compilation introduces no new
   "wrong" behaviour.  This core mechanizes that
   composition layer in XPhage's own form and
   instantiates it with the real fragment passes
   above, plus a constant-folding optimization pass
   over `SExpr` and a resource-bounded (failing)
   pass, so the pipeline theorems are exercised on
   total, optimizing and partial passes alike.

   Honest scope: this is composition infrastructure
   plus backend agreement for the `SExpr`
   arithmetic fragment only.  The full compiler is
   NOT modelled: parsing, semantic analysis,
   lowering of the full surface language (control
   flow, aggregates, calls, effects), the real
   optimization pipeline, register allocation over
   the full instruction sets, assembling and
   linking are all outside this core, exactly as
   they are outside the per-backend cores it
   composes.  Behaviours here are deterministic and
   single-valued; the fragment's evaluations are
   total functions, so `wrong` and `diverges`
   behaviours are never produced by the fragment
   instances — they exist in the generic layer so
   that preservation is stated the way a future
   partial/diverging language will need it, and so
   "no new wrong behaviour" is a theorem with
   content rather than a vacuity. -/

/-- Observable behaviour of a program, CompCert
    style: it terminates with a value, it goes
    wrong (undefined behaviour: the semantics
    assigns it no meaning to preserve), or it
    diverges. -/
inductive Behavior where
  | terminates (v : Int)
  | wrong
  | diverges
  deriving DecidableEq, Repr

/-- Behaviour refinement, the preservation
    relation between a source and a target
    behaviour: if the source behaviour is defined
    (not `wrong`), the target behaviour is exactly
    it.  A `wrong` source refines to anything —
    the compiler owes no guarantee for a program
    whose semantics is already undefined. -/
def BehaviorRefines (src tgt : Behavior) : Prop :=
  src ≠ .wrong → tgt = src

theorem behaviorRefines_refl (b : Behavior) :
    BehaviorRefines b b :=
  fun _ => rfl

/-- Refinement is transitive: this is the one fact
    pass composition rests on. -/
theorem behaviorRefines_trans {a b c : Behavior}
    (h1 : BehaviorRefines a b)
    (h2 : BehaviorRefines b c) :
    BehaviorRefines a c := by
  intro ha
  have hb : b = a := h1 ha
  have hb' : b ≠ .wrong := by rw [hb]; exact ha
  rw [h2 hb', hb]

/-- A wrong source behaviour imposes no constraint
    on the target. -/
theorem behaviorRefines_wrong_source
    (tgt : Behavior) :
    BehaviorRefines .wrong tgt :=
  fun h => absurd rfl h

/-- Refinement of a terminating source pins the
    target value exactly. -/
theorem behaviorRefines_terminates {v : Int}
    {tgt : Behavior}
    (h : BehaviorRefines (.terminates v) tgt) :
    tgt = .terminates v :=
  h (by simp)

/-- Refinement of a diverging source keeps the
    target diverging: compilation may not turn
    divergence into termination. -/
theorem behaviorRefines_diverges {tgt : Behavior}
    (h : BehaviorRefines .diverges tgt) :
    tgt = .diverges :=
  h (by simp)

/-- No new wrong behaviour: a target that refines a
    defined source cannot go wrong. -/
theorem behaviorRefines_no_new_wrong
    {src tgt : Behavior}
    (h : BehaviorRefines src tgt)
    (hsrc : src ≠ .wrong) :
    tgt ≠ .wrong := by
  rw [h hsrc]; exact hsrc

/-- Contrapositive form: if the compiled program
    goes wrong, the source already did — wrongness
    is never introduced by a preserving pass. -/
theorem behaviorRefines_wrong_target
    {src tgt : Behavior}
    (h : BehaviorRefines src tgt)
    (htgt : tgt = .wrong) :
    src = .wrong := by
  by_cases hsrc : src = .wrong
  · exact hsrc
  · exact (behaviorRefines_no_new_wrong h hsrc
      htgt).elim

/-- Refinement cannot change a terminating value
    or turn termination into divergence. -/
theorem behaviorRefines_terminates_unique
    {v w : Int}
    (h : BehaviorRefines (.terminates v)
      (.terminates w)) :
    w = v := by
  simpa using behaviorRefines_terminates h

theorem behaviorRefines_terminates_not_diverges
    {v : Int}
    (h : BehaviorRefines (.terminates v)
      .diverges) : False := by
  have := behaviorRefines_terminates h
  simp at this

/-- A (partial) compilation pass preserves
    semantics when every program it successfully
    compiles has a target behaviour refining the
    source behaviour.  Failure (`none`) carries no
    obligation: a pass that always fails is
    trivially preserving, which is why the success
    theorems below matter as much as this one. -/
def PassPreserves {P Q : Type}
    (evalP : P → Behavior) (evalQ : Q → Behavior)
    (pass : P → Option Q) : Prop :=
  ∀ p q, pass p = some q →
    BehaviorRefines (evalP p) (evalQ q)

/-- A total pass preserves semantics when every
    output refines its input. -/
def TotalPassPreserves {P Q : Type}
    (evalP : P → Behavior) (evalQ : Q → Behavior)
    (pass : P → Q) : Prop :=
  ∀ p, BehaviorRefines (evalP p) (evalQ (pass p))

/-- Monadic pass composition, Leroy's pipeline
    shape: run the first pass; on failure the
    pipeline fails; on success feed the result to
    the second pass, whose failure is likewise the
    pipeline's. -/
def composePass {P Q R : Type}
    (f : P → Option Q) (g : Q → Option R) :
    P → Option R :=
  fun p => (f p).bind g

/-- The identity pass preserves semantics. -/
theorem passPreserves_id {P : Type}
    (evalP : P → Behavior) :
    PassPreserves evalP evalP (fun p => some p) := by
  intro p q h
  injection h with h
  subst h
  exact behaviorRefines_refl _

/-- The composition theorem: preserving passes
    compose.  This is the end-to-end step of a
    verified pipeline — each pass is proved alone,
    against its own two languages, and the pipeline
    inherits preservation. -/
theorem passPreserves_comp {P Q R : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {evalR : R → Behavior}
    {f : P → Option Q} {g : Q → Option R}
    (hf : PassPreserves evalP evalQ f)
    (hg : PassPreserves evalQ evalR g) :
    PassPreserves evalP evalR (composePass f g) := by
  intro p r h
  unfold composePass at h
  cases hfp : f p with
  | none => simp [hfp] at h
  | some q =>
      simp only [hfp, Option.bind_some] at h
      exact behaviorRefines_trans (hf p q hfp)
        (hg q r h)

/-- Three passes compose, by the two-pass theorem
    twice; a pipeline of any length is this
    iterated. -/
theorem passPreserves_comp3 {P Q R S : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {evalR : R → Behavior} {evalS : S → Behavior}
    {f : P → Option Q} {g : Q → Option R}
    {h : R → Option S}
    (hf : PassPreserves evalP evalQ f)
    (hg : PassPreserves evalQ evalR g)
    (hh : PassPreserves evalR evalS h) :
    PassPreserves evalP evalS
      (composePass (composePass f g) h) :=
  passPreserves_comp (passPreserves_comp hf hg) hh

/-- Pass composition is associative as a function:
    pipeline parenthesization is unobservable. -/
theorem composePass_assoc {P Q R S : Type}
    (f : P → Option Q) (g : Q → Option R)
    (h : R → Option S) :
    composePass (composePass f g) h =
      composePass f (composePass g h) := by
  funext p
  unfold composePass
  cases f p with
  | none => rfl
  | some q => cases g q <;> rfl

theorem composePass_id_left {P Q : Type}
    (f : P → Option Q) :
    composePass (fun p => some p) f = f := by
  funext p
  rfl

theorem composePass_id_right {P Q : Type}
    (f : P → Option Q) :
    composePass f (fun q => some q) = f := by
  funext p
  unfold composePass
  cases f p <;> rfl

/-- A composed pipeline succeeds exactly when both
    stages succeed, on the intermediate program the
    first stage produced. -/
theorem composePass_some_iff {P Q R : Type}
    {f : P → Option Q} {g : Q → Option R}
    {p : P} {r : R} :
    composePass f g p = some r ↔
      ∃ q, f p = some q ∧ g q = some r := by
  unfold composePass
  cases hfp : f p with
  | none => simp
  | some q =>
      simp only [Option.bind_some]
      constructor
      · intro h
        exact ⟨q, rfl, h⟩
      · rintro ⟨q', hq', h⟩
        injection hq' with hq'
        subst hq'
        exact h

/-- A composed pipeline fails exactly when the
    first stage fails, or the first succeeds and
    the second fails on its output.  Failure is
    explicit and total: there is no third outcome
    in which a half-compiled program escapes. -/
theorem composePass_none_iff {P Q R : Type}
    {f : P → Option Q} {g : Q → Option R}
    {p : P} :
    composePass f g p = none ↔
      f p = none ∨
        ∃ q, f p = some q ∧ g q = none := by
  unfold composePass
  cases hfp : f p with
  | none => simp
  | some q =>
      simp only [Option.bind_some]
      cases hgq : g q with
      | none =>
          simp only [true_iff]
          exact Or.inr ⟨q, rfl, hgq⟩
      | some r =>
          simp only [reduceCtorEq, false_iff,
            not_or]
          refine ⟨by simp, ?_⟩
          rintro ⟨q', hq', hnone⟩
          injection hq' with hq'
          subst hq'
          simp [hgq] at hnone

/-- Total passes compose as total passes. -/
theorem totalPassPreserves_comp {P Q R : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {evalR : R → Behavior}
    {f : P → Q} {g : Q → R}
    (hf : TotalPassPreserves evalP evalQ f)
    (hg : TotalPassPreserves evalQ evalR g) :
    TotalPassPreserves evalP evalR (g ∘ f) :=
  fun p => behaviorRefines_trans (hf p) (hg (f p))

/-- A total preserving pass is a partial
    preserving pass that happens never to fail. -/
theorem totalPassPreserves_to_option {P Q : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {f : P → Q}
    (hf : TotalPassPreserves evalP evalQ f) :
    PassPreserves evalP evalQ (fun p => some (f p)) := by
  intro p q h
  injection h with h
  subst h
  exact hf p

/-- A resource-bounded pass: run the total pass
    when the input is within the size bound, fail
    explicitly otherwise.  This is the shape of a
    real compiler's resource limits and unsupported-
    construct rejections — failure is an answer,
    not a wrong program. -/
def boundedPass {P Q : Type} (size : P → Nat)
    (bound : Nat) (f : P → Q) : P → Option Q :=
  fun p => if size p ≤ bound then some (f p)
    else none

/-- Bounding a preserving pass keeps it
    preserving: the bound only turns some successes
    into explicit failures. -/
theorem boundedPass_preserves {P Q : Type}
    {evalP : P → Behavior} {evalQ : Q → Behavior}
    {size : P → Nat} {bound : Nat} {f : P → Q}
    (hf : TotalPassPreserves evalP evalQ f) :
    PassPreserves evalP evalQ
      (boundedPass size bound f) := by
  intro p q h
  unfold boundedPass at h
  by_cases hle : size p ≤ bound
  · rw [ite_eq_left hle] at h
    injection h with h
    subst h
    exact hf p
  · rw [ite_eq_right hle] at h
    simp at h

theorem boundedPass_none_iff {P Q : Type}
    {size : P → Nat} {bound : Nat} {f : P → Q}
    {p : P} :
    boundedPass size bound f p = none ↔
      bound < size p := by
  unfold boundedPass
  by_cases hle : size p ≤ bound
  · rw [ite_eq_left hle]
    simp only [reduceCtorEq, false_iff]
    omega
  · rw [ite_eq_right hle]
    simp only [true_iff]
    omega

theorem boundedPass_some_of_le {P Q : Type}
    {size : P → Nat} {bound : Nat} {f : P → Q}
    {p : P} (hle : size p ≤ bound) :
    boundedPass size bound f p = some (f p) := by
  unfold boundedPass
  rw [ite_eq_left hle]

/-- The behaviour of a deterministic total
    evaluation: it terminates with the value. -/
def behaviorOf {P : Type} (eval : P → Int) :
    P → Behavior :=
  fun p => .terminates (eval p)

/-- Value preservation lifts to behaviour
    preservation: if a pass keeps the evaluated
    value, it keeps the behaviour.  This is the
    bridge from the fragment cores, which are
    stated as value equalities, into the pipeline
    layer. -/
theorem passPreserves_of_eval_eq {P Q : Type}
    {evalP : P → Int} {evalQ : Q → Int}
    {pass : P → Option Q}
    (h : ∀ p q, pass p = some q →
      evalQ q = evalP p) :
    PassPreserves (behaviorOf evalP)
      (behaviorOf evalQ) pass := by
  intro p q hpq _
  unfold behaviorOf
  rw [h p q hpq]

theorem totalPassPreserves_of_eval_eq {P Q : Type}
    {evalP : P → Int} {evalQ : Q → Int}
    {f : P → Q}
    (h : ∀ p, evalQ (f p) = evalP p) :
    TotalPassPreserves (behaviorOf evalP)
      (behaviorOf evalQ) f :=
  fun p _ => by
    unfold behaviorOf
    rw [h p]

/- ── A constant-folding optimization pass ──
   Smart constructors fold literal arithmetic and
   the identity/annihilator laws; `foldExpr`
   applies them bottom-up over the fragment.  This
   is a modelled optimization pass in the shape of
   the real pipeline's folding, proved the way a
   pipeline pass must be: value-preserving on
   every input, and never size-increasing, so a
   size bound checked after folding is implied by
   the same bound checked before. -/

/-- Smart negation: fold literals, cancel double
    negation. -/
def mkNeg : SExpr → SExpr
  | .lit n => .lit (-n)
  | .neg a => a
  | a => .neg a

theorem sEval_mkNeg (env : List Int) (a : SExpr) :
    sEval env (mkNeg a) = -sEval env a := by
  unfold mkNeg
  split <;> simp_all [sEval]

theorem sSize_mkNeg (a : SExpr) :
    sSize (mkNeg a) ≤ sSize a + 1 := by
  unfold mkNeg
  split <;> simp_all [sSize] <;> omega

/-- Smart addition: fold literals, drop `+ 0` on
    either side. -/
def mkAdd : SExpr → SExpr → SExpr
  | .lit m, .lit n => .lit (m + n)
  | a, .lit 0 => a
  | .lit 0, b => b
  | a, b => .add a b

theorem sEval_mkAdd (env : List Int)
    (a b : SExpr) :
    sEval env (mkAdd a b) =
      sEval env a + sEval env b := by
  unfold mkAdd
  split <;> simp_all [sEval]

theorem sSize_mkAdd (a b : SExpr) :
    sSize (mkAdd a b) ≤ sSize a + sSize b + 1 := by
  unfold mkAdd
  split <;> simp_all [sSize] <;> omega

/-- Smart subtraction: fold literals, drop `- 0`,
    turn `0 - b` into negation. -/
def mkSub : SExpr → SExpr → SExpr
  | .lit m, .lit n => .lit (m - n)
  | a, .lit 0 => a
  | .lit 0, b => mkNeg b
  | a, b => .sub a b

theorem sEval_mkSub (env : List Int)
    (a b : SExpr) :
    sEval env (mkSub a b) =
      sEval env a - sEval env b := by
  unfold mkSub
  split
  · simp_all [sEval]
  · simp_all [sEval]
  · simp_all [sEval, sEval_mkNeg]
  · simp_all [sEval]

theorem sSize_mkSub (a b : SExpr) :
    sSize (mkSub a b) ≤ sSize a + sSize b + 1 := by
  unfold mkSub
  split
  · simp_all [sSize] <;> omega
  · simp_all [sSize] <;> omega
  · have h := sSize_mkNeg b
    simp_all [sSize] <;> omega
  · simp_all [sSize] <;> omega

/-- Smart multiplication: fold literals, apply
    `* 0`, `0 *`, `* 1` and `1 *`.  Dropping the
    other operand at `* 0` is sound here because
    the fragment is pure and total; in the full
    language this law needs an effect check, which
    is exactly the kind of side condition a real
    pass proof must discharge. -/
def mkMul : SExpr → SExpr → SExpr
  | .lit m, .lit n => .lit (m * n)
  | _, .lit 0 => .lit 0
  | .lit 0, _ => .lit 0
  | a, .lit 1 => a
  | .lit 1, b => b
  | a, b => .mul a b

theorem sEval_mkMul (env : List Int)
    (a b : SExpr) :
    sEval env (mkMul a b) =
      sEval env a * sEval env b := by
  unfold mkMul
  split <;> simp_all [sEval]

theorem sSize_mkMul (a b : SExpr) :
    sSize (mkMul a b) ≤ sSize a + sSize b + 1 := by
  unfold mkMul
  split <;> simp_all [sSize] <;> omega

/-- Bottom-up constant folding over the fragment. -/
def foldExpr : SExpr → SExpr
  | .lit n => .lit n
  | .var i => .var i
  | .add a b => mkAdd (foldExpr a) (foldExpr b)
  | .sub a b => mkSub (foldExpr a) (foldExpr b)
  | .mul a b => mkMul (foldExpr a) (foldExpr b)
  | .neg a => mkNeg (foldExpr a)
  | .letIn a b => .letIn (foldExpr a) (foldExpr b)

/-- Folding preserves the value of every fragment
    expression in every environment: the
    optimization pass is semantics-preserving, not
    merely plausible. -/
theorem sEval_foldExpr (e : SExpr)
    (env : List Int) :
    sEval env (foldExpr e) = sEval env e := by
  induction e generalizing env with
  | lit n => rfl
  | var i => rfl
  | add a b iha ihb =>
      simp only [foldExpr, sEval_mkAdd, iha, ihb,
        sEval]
  | sub a b iha ihb =>
      simp only [foldExpr, sEval_mkSub, iha, ihb,
        sEval]
  | mul a b iha ihb =>
      simp only [foldExpr, sEval_mkMul, iha, ihb,
        sEval]
  | neg a ih =>
      simp only [foldExpr, sEval_mkNeg, ih, sEval]
  | letIn a b iha ihb =>
      simp only [foldExpr, sEval, iha, ihb]

/-- Folding never grows the expression, so it
    cannot push a program over a size bound the
    original program met. -/
theorem sSize_foldExpr_le (e : SExpr) :
    sSize (foldExpr e) ≤ sSize e := by
  induction e with
  | lit n => exact Nat.le_refl _
  | var i => exact Nat.le_refl _
  | add a b iha ihb =>
      have h := sSize_mkAdd (foldExpr a)
        (foldExpr b)
      simp only [foldExpr, sSize]
      omega
  | sub a b iha ihb =>
      have h := sSize_mkSub (foldExpr a)
        (foldExpr b)
      simp only [foldExpr, sSize]
      omega
  | mul a b iha ihb =>
      have h := sSize_mkMul (foldExpr a)
        (foldExpr b)
      simp only [foldExpr, sSize]
      omega
  | neg a ih =>
      have h := sSize_mkNeg (foldExpr a)
      simp only [foldExpr, sSize]
      omega
  | letIn a b iha ihb =>
      simp only [foldExpr, sSize]
      omega

/-- Folding actually folds: literal arithmetic and
    identity laws collapse, double negation
    cancels. -/
theorem foldExpr_examples :
    foldExpr (.add (.mul (.add (.lit 2) (.lit 3))
      (.lit 1)) (.lit 0)) = .lit 5 ∧
    foldExpr (.neg (.neg (.var 0))) = .var 0 ∧
    foldExpr (.mul (.var 0) (.lit 0)) = .lit 0 := by
  decide

/- ── Backend behaviours and pass instances ──
   Each fragment backend becomes a language with a
   behaviour function, and its existing preservation
   theorem becomes a `PassPreserves` instance.
   Closed programs (empty environment) are used
   where a backend's calling convention needs slot
   setup; stack and register keep a general
   environment. -/

/-- Source behaviour: the fragment evaluates
    totally to its `sEval` value. -/
def srcBehavior (env : List Int) (e : SExpr) :
    Behavior :=
  .terminates (sEval env e)

/-- Stack-backend behaviour: the compiled program
    must leave exactly one value; any other final
    stack shape is `wrong`.  This is the one
    backend here whose behaviour function can
    actually return `wrong` on arbitrary code, so
    "compiled code never goes wrong" has teeth. -/
def stackBehavior (env : List Int)
    (code : List Instr) : Behavior :=
  match (exec ⟨env, []⟩ code).stack with
  | [v] => .terminates v
  | _ => .wrong

/-- Register-backend behaviour: the destination
    register `0` at the end of execution. -/
def regBehavior (env : List Int)
    (regs : Nat → Int) (code : List RInstr) :
    Behavior :=
  .terminates ((execR ⟨env, regs⟩ code).regs 0)

/-- Lysogen x86_64 emitter-subset behaviour: `rax`
    at the end of execution. -/
def xBehavior (st : XState) (code : List XInstr) :
    Behavior :=
  .terminates (execX st code).rax

/-- LLVM emission-subset behaviour: destination
    register `0` at the end of execution. -/
def lBehavior (st : LState) (code : List LInstr) :
    Behavior :=
  .terminates ((execL st code).regs 0)

/-- The AArch64 subset executed directly, mirroring
    `execXInstr` instruction for instruction (`x0`
    accumulator, `x1` scratch, frame slots), so its
    agreement with the x86_64 subset is a simulation
    theorem rather than a definition. -/
def execAInstr (st : XState) : AInstr → XState
  | .movImm n => ⟨n, st.rcx, st.slots⟩
  | .ldrSlot i => ⟨st.slots i, st.rcx, st.slots⟩
  | .strSlot i =>
      ⟨st.rax, st.rcx, xUpdate st.slots i st.rax⟩
  | .movX1X0 => ⟨st.rax, st.rax, st.slots⟩
  | .addX0X1 => ⟨st.rax + st.rcx, st.rcx, st.slots⟩
  | .subX0X1 => ⟨st.rax - st.rcx, st.rcx, st.slots⟩
  | .mulX0X1 => ⟨st.rax * st.rcx, st.rcx, st.slots⟩
  | .addImm v => ⟨st.rax + v, st.rcx, st.slots⟩
  | .subImm v => ⟨st.rax - v, st.rcx, st.slots⟩
  | .mulImm v => ⟨st.rax * v, st.rcx, st.slots⟩
  | .negX0 => ⟨-st.rax, st.rcx, st.slots⟩

def execA (st : XState) : List AInstr → XState
  | [] => st
  | i :: rest => execA (execAInstr st i) rest

/-- AArch64 behaviour: `x0` (the accumulator slot
    of the shared state shape) at the end of
    execution. -/
def aBehavior (st : XState) (code : List AInstr) :
    Behavior :=
  .terminates (execA st code).rax

/-- Simulation: executing AArch64 code directly is
    executing its instruction-for-instruction x86_64
    translation, state for state. -/
theorem execA_eq_execX_map (code : List AInstr)
    (st : XState) :
    execA st code = execX st (code.map aToX) := by
  induction code generalizing st with
  | nil => rfl
  | cons i rest ih =>
      cases i <;> exact ih _

/-- The folding pass preserves source behaviour,
    as a total pass and as a pipeline stage. -/
theorem foldExpr_totalPreserves (env : List Int) :
    TotalPassPreserves (srcBehavior env)
      (srcBehavior env) foldExpr := by
  intro e _
  unfold srcBehavior
  rw [sEval_foldExpr]

theorem foldExpr_passPreserves (env : List Int) :
    PassPreserves (srcBehavior env)
      (srcBehavior env)
      (fun e => some (foldExpr e)) :=
  totalPassPreserves_to_option
    (foldExpr_totalPreserves env)

/-- The stack lowering is a preserving pass, in
    any environment: compiled code leaves exactly
    the source value, never a wrong stack shape. -/
theorem stackPass_preserves (env : List Int) :
    PassPreserves (srcBehavior env)
      (stackBehavior env)
      (fun e => some (compile e)) := by
  intro e code h _
  injection h with h
  subst h
  unfold stackBehavior srcBehavior
  rw [compile_program_preserves]

/-- The register lowering is a preserving pass, in
    any environment and initial register file. -/
theorem regPass_preserves (env : List Int)
    (regs : Nat → Int) :
    PassPreserves (srcBehavior env)
      (regBehavior env regs)
      (fun e => some (compileR e 0 1)) := by
  intro e code h _
  injection h with h
  subst h
  obtain ⟨-, hdst, -⟩ :=
    compileR_preserves e env regs 0 1 (by decide)
  unfold regBehavior srcBehavior
  rw [hdst]

/-- The Lysogen x86_64 emitter subset is a
    preserving pass on closed programs. -/
theorem xPass_preserves :
    PassPreserves (srcBehavior [])
      (xBehavior ⟨0, 0, fun _ => 0⟩)
      (fun e => some (compileX e [] 0)) := by
  intro e code h _
  injection h with h
  subst h
  obtain ⟨hrax, -⟩ := compileX_preserves e [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  unfold xBehavior srcBehavior
  rw [hrax]

/-- The LLVM emission subset is a preserving pass
    on closed programs. -/
theorem lPass_preserves :
    PassPreserves (srcBehavior [])
      (lBehavior ⟨fun _ => 0, fun _ => 0⟩)
      (fun e => some (compileL e [] 0 1 0)) := by
  intro e code h _
  injection h with h
  subst h
  obtain ⟨hdst, -, -⟩ := compileL_preserves e []
    [] 0 1 0 ⟨fun _ => 0, fun _ => 0⟩ rfl (by simp)
    (by decide) (by simp)
  unfold lBehavior srcBehavior
  rw [hdst]

/-- The AArch64 subset is a preserving pass on
    closed programs, through its simulation of the
    x86_64 subset. -/
theorem aPass_preserves :
    PassPreserves (srcBehavior [])
      (aBehavior ⟨0, 0, fun _ => 0⟩)
      (fun e => some (compileA e [] 0)) := by
  intro e code h _
  injection h with h
  subst h
  obtain ⟨hrax, -⟩ := compileX_preserves e [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  unfold aBehavior srcBehavior
  rw [execA_eq_execX_map, compileA_translates,
    hrax]

/-- The AArch64-to-x86_64 instruction translation
    is itself a preserving pass between the two
    machine languages, for arbitrary code and
    initial state — a backend-to-backend stage of
    the kind a retargeting pipeline composes. -/
theorem aToXPass_preserves (st : XState) :
    PassPreserves (aBehavior st) (xBehavior st)
      (fun code => some (code.map aToX)) := by
  intro code code' h _
  injection h with h
  subst h
  unfold aBehavior xBehavior
  rw [execA_eq_execX_map]

/-- End-to-end through two real stages: source to
    AArch64 selection to x86_64 code preserves
    behaviour, by the composition theorem applied
    to the two pass instances — neither stage's
    proof is reopened. -/
theorem compileA_then_aToX_preserves :
    PassPreserves (srcBehavior [])
      (xBehavior ⟨0, 0, fun _ => 0⟩)
      (composePass (fun e => some (compileA e [] 0))
        (fun code => some (code.map aToX))) :=
  passPreserves_comp aPass_preserves
    (aToXPass_preserves _)

/-- Optimization before any backend: folding
    composed with a preserving backend pass is a
    preserving pipeline, for every backend shape at
    once. -/
theorem fold_then_backend_preserves {Q : Type}
    {env : List Int} {evalQ : Q → Behavior}
    {backend : SExpr → Option Q}
    (hbackend : PassPreserves (srcBehavior env)
      evalQ backend) :
    PassPreserves (srcBehavior env) evalQ
      (composePass (fun e => some (foldExpr e))
        backend) :=
  passPreserves_comp (foldExpr_passPreserves env)
    hbackend

theorem fold_then_stack_preserves (env : List Int) :
    PassPreserves (srcBehavior env)
      (stackBehavior env)
      (composePass (fun e => some (foldExpr e))
        (fun e => some (compile e))) :=
  fold_then_backend_preserves
    (stackPass_preserves env)

theorem fold_then_x_preserves :
    PassPreserves (srcBehavior [])
      (xBehavior ⟨0, 0, fun _ => 0⟩)
      (composePass (fun e => some (foldExpr e))
        (fun e => some (compileX e [] 0))) :=
  fold_then_backend_preserves xPass_preserves

/- ── A checked three-stage pipeline ──
   Fold, then a resource bound check that may
   fail, then stack lowering.  Preservation comes
   from the composition theorem; success is
   guaranteed for every program within the bound
   before folding, because folding never grows the
   program; failure, when it happens, produces no
   code at all rather than wrong code. -/

/-- The checked pipeline: optimize, bound-check,
    lower. -/
def checkedStackPipeline (bound : Nat) :
    SExpr → Option (List Instr) :=
  composePass (fun e => some (foldExpr e))
    (composePass (boundedPass sSize bound id)
      (fun e => some (compile e)))

theorem checkedStackPipeline_preserves
    (env : List Int) (bound : Nat) :
    PassPreserves (srcBehavior env)
      (stackBehavior env)
      (checkedStackPipeline bound) := by
  unfold checkedStackPipeline
  apply passPreserves_comp
    (foldExpr_passPreserves env)
  apply passPreserves_comp _ (stackPass_preserves env)
  exact boundedPass_preserves
    (fun e => behaviorRefines_refl _)

/-- The pipeline succeeds on every program within
    the bound, and the code it produces has
    exactly the source behaviour.  The bound is
    checked after folding, yet the pre-folding
    bound suffices, by `sSize_foldExpr_le`. -/
theorem checkedStackPipeline_succeeds
    (env : List Int) (bound : Nat) (e : SExpr)
    (hle : sSize e ≤ bound) :
    ∃ code, checkedStackPipeline bound e =
        some code ∧
      stackBehavior env code = srcBehavior env e := by
  have hfold : sSize (foldExpr e) ≤ bound :=
    Nat.le_trans (sSize_foldExpr_le e) hle
  refine ⟨compile (foldExpr e), ?_, ?_⟩
  · unfold checkedStackPipeline composePass
    simp only [Option.bind_some]
    rw [boundedPass_some_of_le hfold]
    rfl
  · have h := checkedStackPipeline_preserves env
      bound e (compile (foldExpr e)) ?_
    · exact h (by
        unfold srcBehavior
        simp)
    · unfold checkedStackPipeline composePass
      simp only [Option.bind_some]
      rw [boundedPass_some_of_le hfold]
      rfl

/-- Pipeline failure is explicit and produces no
    code: when the folded program exceeds the
    bound, the pipeline answer is `none`, and no
    target program exists whose behaviour could go
    wrong. -/
theorem checkedStackPipeline_fails_of_gt
    (bound : Nat) (e : SExpr)
    (hgt : bound < sSize (foldExpr e)) :
    checkedStackPipeline bound e = none := by
  unfold checkedStackPipeline composePass
  simp only [Option.bind_some]
  rw [boundedPass_none_iff.mpr hgt]
  rfl

/-- Whatever code the pipeline does produce, in
    any environment, never goes wrong and never
    diverges: failure is the only alternative to
    correct code. -/
theorem checkedStackPipeline_never_wrong
    (env : List Int) (bound : Nat) (e : SExpr)
    (code : List Instr)
    (h : checkedStackPipeline bound e =
      some code) :
    stackBehavior env code ≠ .wrong ∧
    stackBehavior env code ≠ .diverges := by
  have hbeh := checkedStackPipeline_preserves env
    bound e code h (by
      unfold srcBehavior
      simp)
  unfold srcBehavior at hbeh
  rw [hbeh]
  simp

/- ── Backend agreement, end to end ──
   The pairwise agreements proved in the backend
   cores (`backends_agree`,
   `lysogen_agrees_register`, `llvm_lysogen_agree`)
   are instances of one fact: every modelled
   backend, optimized or not, computes the source
   value.  Stated once, for all five backends
   together. -/

/-- All five modelled backends agree on every
    closed fragment program: stack, register,
    Lysogen x86_64, LLVM emission and AArch64 all
    produce the source value, so no two backends
    can disagree with each other on this fragment. -/
theorem all_backends_agree_closed (e : SExpr)
    (regs : Nat → Int) :
    (exec ⟨[], []⟩ (compile e)).stack =
        [sEval [] e] ∧
      (execR ⟨[], regs⟩ (compileR e 0 1)).regs 0 =
        sEval [] e ∧
      (execX ⟨0, 0, fun _ => 0⟩
        (compileX e [] 0)).rax = sEval [] e ∧
      (execL ⟨fun _ => 0, fun _ => 0⟩
        (compileL e [] 0 1 0)).regs 0 =
        sEval [] e ∧
      (execA ⟨0, 0, fun _ => 0⟩
        (compileA e [] 0)).rax = sEval [] e := by
  obtain ⟨-, hreg, -⟩ :=
    compileR_preserves e [] regs 0 1 (by decide)
  obtain ⟨hx, -⟩ := compileX_preserves e [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  obtain ⟨hl, -, -⟩ := compileL_preserves e [] []
    0 1 0 ⟨fun _ => 0, fun _ => 0⟩ rfl (by simp)
    (by decide) (by simp)
  refine ⟨by rw [compile_program_preserves],
    hreg,
    hx, hl, ?_⟩
  rw [execA_eq_execX_map, compileA_translates]
  exact hx

/-- The same agreement after optimization: folding
    first changes none of the five results. -/
theorem optimized_all_backends_agree_closed
    (e : SExpr) (regs : Nat → Int) :
    (exec ⟨[], []⟩ (compile (foldExpr e))).stack =
        [sEval [] e] ∧
      (execR ⟨[], regs⟩
        (compileR (foldExpr e) 0 1)).regs 0 =
        sEval [] e ∧
      (execX ⟨0, 0, fun _ => 0⟩
        (compileX (foldExpr e) [] 0)).rax =
        sEval [] e ∧
      (execL ⟨fun _ => 0, fun _ => 0⟩
        (compileL (foldExpr e) [] 0 1 0)).regs 0 =
        sEval [] e ∧
      (execA ⟨0, 0, fun _ => 0⟩
        (compileA (foldExpr e) [] 0)).rax =
        sEval [] e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    all_backends_agree_closed (foldExpr e) regs
  rw [sEval_foldExpr] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- No modelled backend goes wrong or diverges on
    a compiled fragment program: each behaviour is
    termination with the source value.  (The
    fragment is total; this records that the
    backends introduce neither failure mode the
    generic layer allows.) -/
theorem fragment_backends_never_wrong_or_diverge
    (e : SExpr) (regs : Nat → Int) :
    stackBehavior [] (compile e) =
        .terminates (sEval [] e) ∧
      regBehavior [] regs (compileR e 0 1) =
        .terminates (sEval [] e) ∧
      xBehavior ⟨0, 0, fun _ => 0⟩
          (compileX e [] 0) =
        .terminates (sEval [] e) ∧
      lBehavior ⟨fun _ => 0, fun _ => 0⟩
          (compileL e [] 0 1 0) =
        .terminates (sEval [] e) ∧
      aBehavior ⟨0, 0, fun _ => 0⟩
          (compileA e [] 0) =
        .terminates (sEval [] e) := by
  obtain ⟨hstack, hreg, hx, hl, ha⟩ :=
    all_backends_agree_closed e regs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [stackBehavior, regBehavior,
      xBehavior, lBehavior, aBehavior, hstack,
      hreg, hx, hl, ha]

/-- The running example through the whole
    composition layer: `let x = 6 in x * 7 - 2`
    folds, passes a size bound, lowers to the
    stack backend and behaves as termination with
    40 — and the AArch64-to-x86_64 pipeline agrees. -/
theorem composition_pipeline_example :
    (∃ code, checkedStackPipeline 16
        (.letIn (.lit 6)
          (.sub (.mul (.var 0) (.lit 7))
            (.lit 2))) = some code ∧
      stackBehavior [] code = .terminates 40) ∧
    xBehavior ⟨0, 0, fun _ => 0⟩
        ((compileA (.letIn (.lit 6)
          (.sub (.mul (.var 0) (.lit 7))
            (.lit 2))) [] 0).map aToX) =
      .terminates 40 := by
  constructor
  · obtain ⟨code, hcode, hbeh⟩ :=
      checkedStackPipeline_succeeds [] 16
        (.letIn (.lit 6)
          (.sub (.mul (.var 0) (.lit 7))
            (.lit 2))) (by decide)
    refine ⟨code, hcode, ?_⟩
    rw [hbeh]
    rfl
  · have h := compileA_then_aToX_preserves
      (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))
      ((compileA (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7))
          (.lit 2))) [] 0).map aToX) ?_ ?_
    · rw [h]
      rfl
    · unfold composePass
      rfl
    · unfold srcBehavior
      simp

/- ── Operational generation + control flow core ──
   The surface-to-graph section above posits a
   thread's accesses as a fixed list: which events
   exist is given, not derived.  This section adds
   the missing generation step for one thread: a
   big-step operational semantics whose runs emit
   the trace of surface accesses, so value-
   dependent control flow decides which accesses
   exist at all.  Primary sources for the shape:
   Plotkin, "A Structural Approach to Operational
   Semantics", DAIMI FN-19, Aarhus University,
   1981, for operational semantics as inductively
   defined transition/run relations over program
   syntax; Kahn, "Natural Semantics", STACS 1987,
   for the big-step (natural semantics) form used
   here — a judgement relating a statement, an
   initial state and a final state, defined by
   inference rules per construct; Batty, Owens,
   Sarkar, Sewell & Weber, "Mathematizing C++
   Concurrency", POPL 2011, for candidate
   executions, where a program generates candidate
   event sets and consistency judges them; and
   Lahav, Vafeiadis, Kang, Hur & Dreyer,
   "Repairing Sequential Consistency in C/C++11",
   PLDI 2017 (RC11), for the execution-graph
   consistency side the generated trace feeds
   into via `surfExec` above.  The rules below are
   written in this file's own style; no code is
   taken from those works.

   Model.  Expressions are literals, registers,
   addition and an equality test yielding 0/1,
   evaluated over a register file `Nat → Nat`.
   Statements are skip, register assignment, plain
   write, plain read, acquire read, release
   write, sequencing, value-dependent if/else and
   a bounded `repeatN n s` loop.  A run
   `OpRun tid s regs mem trace regs' mem'` is the
   big-step judgement: starting from registers
   `regs` and memory `mem` (both `Nat → Nat`),
   statement `s` on thread `tid` can emit exactly
   the surface accesses `trace`, in order, ending
   in `regs'`/`mem'`.  Writes update `mem` and
   record the written value; reads record an
   observed value and load it into a register.
   A read may observe *any* value — that
   nondeterminism is candidate generation in the
   POPL 2011 sense: the operational semantics
   generates every trace some candidate execution
   could justify, and graph consistency (RC11,
   above) is what rules candidates out.  Because
   the observed value lands in a register, a later
   branch tests it, so which accesses exist
   depends on what a read observed — the control
   flow the fixed-list translation could not
   express.

   What is proved: every access in a generated
   trace carries the running thread's id and is
   never a fence, relaxed or SC access; sequencing
   concatenates traces; if/else runs exactly the
   branch the condition value selects; `repeatN`
   unrolls one iteration at a time and
   `repeatN 0` emits nothing; any generated trace,
   handed to `surfExec [trace] rf mo`, yields a
   graph whose `po` is well-formed (reusing
   `surfExec_po_wellformed`), in which every trace
   access occurs as an event and `po` orders
   earlier trace positions before later ones; the
   guarded flag program (acquire-read the flag,
   plain-read the data only if the flag observed
   is 1) has both a trace containing the data
   read (flag observed 1) and a trace without it
   (flag observed 0), and every run of it is one
   of those two shapes — the observed value
   decides which accesses exist; and single-thread
   coherence sanity: a plain write followed by a
   plain read of the same location has a run in
   which the read observes the written value, the
   value memory holds after the write.

   Honest scope.  This is a single-thread
   generation and control-flow fragment only.
   There is no interleaving or multi-thread
   scheduling, and `rf`/`mo` are still candidate
   choices supplied to `surfExec`, not generated
   from an interleaving — nothing here shows a
   candidate `rf`/`mo` pair is reachable, nor that
   every consistent candidate execution arises
   from some interleaving of runs.  Spawn/join,
   fences, locks and RMW statements are absent
   (the surface type has an acq-rel RMW access,
   but no statement here emits one); the loop is
   bounded `repeatN`, so unbounded `while` and
   divergence/non-termination are not modelled —
   every statement here has runs, and there is no
   notion of a stuck or diverging program.
   Expressions are literals/registers/add/eq over
   `Nat` only.  No parser, semantic analysis or
   full-surface lowering is modelled, and no claim
   is made that the compiler emits this statement
   shape. -/

/-- Operational expressions: literal, register,
    addition, and an equality test yielding 1
    when its operands agree and 0 otherwise. -/
inductive OpExpr where
  | lit (n : Nat)
  | reg (r : Nat)
  | add (a b : OpExpr)
  | eq (a b : OpExpr)
  deriving DecidableEq, Repr

/-- Register file and memory are both total
    maps on `Nat`; locations and registers share
    the index type but are separate maps. -/
abbrev OpRegs := Nat → Nat
abbrev OpMem := Nat → Nat

/-- Point update of a register file or memory. -/
def opUpdate (f : Nat → Nat) (k v : Nat) :
    Nat → Nat :=
  fun x => if x = k then v else f x

theorem opUpdate_self (f : Nat → Nat) (k v : Nat) :
    opUpdate f k v k = v := by
  simp [opUpdate]

theorem opUpdate_ne {f : Nat → Nat} {k v x : Nat}
    (h : x ≠ k) :
    opUpdate f k v x = f x := by
  simp [opUpdate, h]

/-- Expression evaluation over a register file.
    The equality test yields 1 or 0, so it can
    feed both arithmetic and branching. -/
def opEval (regs : OpRegs) : OpExpr → Nat
  | .lit n => n
  | .reg r => regs r
  | .add a b => opEval regs a + opEval regs b
  | .eq a b =>
      if opEval regs a = opEval regs b then 1 else 0

theorem opEval_lit (regs : OpRegs) (n : Nat) :
    opEval regs (.lit n) = n :=
  rfl

theorem opEval_reg (regs : OpRegs) (r : Nat) :
    opEval regs (.reg r) = regs r :=
  rfl

theorem opEval_add (regs : OpRegs) (a b : OpExpr) :
    opEval regs (.add a b) =
      opEval regs a + opEval regs b :=
  rfl

theorem opEval_eq_of_eq {regs : OpRegs}
    {a b : OpExpr}
    (h : opEval regs a = opEval regs b) :
    opEval regs (.eq a b) = 1 := by
  simp [opEval, h]

theorem opEval_eq_of_ne {regs : OpRegs}
    {a b : OpExpr}
    (h : opEval regs a ≠ opEval regs b) :
    opEval regs (.eq a b) = 0 := by
  simp [opEval, h]

/-- Operational statements: the control-flow
    fragment whose runs generate surface traces.
    Reads name the register the observed value is
    loaded into; writes evaluate an expression. -/
inductive OpStmt where
  | skip
  | assign (r : Nat) (e : OpExpr)
  | plainWrite (loc : Nat) (e : OpExpr)
  | plainRead (loc r : Nat)
  | acquireRead (loc r : Nat)
  | releaseWrite (loc : Nat) (e : OpExpr)
  | seq (s1 s2 : OpStmt)
  | ifElse (e : OpExpr) (s1 s2 : OpStmt)
  | repeatN (n : Nat) (s : OpStmt)
  deriving DecidableEq, Repr

/-- Big-step operational semantics (Kahn 1987
    form): `OpRun tid s regs mem trace regs' mem'`
    holds when statement `s`, run on thread `tid`
    from registers `regs` and memory `mem`, can
    emit exactly the surface accesses `trace`, in
    order, and finish in `regs'`/`mem'`.  A read
    observes an arbitrary value `v` — candidate
    generation; consistency of the resulting
    graph is judged separately, above.  A write
    updates memory at its location. -/
inductive OpRun (tid : Nat) :
    OpStmt → OpRegs → OpMem → List SurfAccess →
      OpRegs → OpMem → Prop where
  | skip {regs : OpRegs} {mem : OpMem} :
      OpRun tid .skip regs mem [] regs mem
  | assign {r : Nat} {e : OpExpr}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.assign r e) regs mem []
        (opUpdate regs r (opEval regs e)) mem
  | plainWrite {loc : Nat} {e : OpExpr}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.plainWrite loc e) regs mem
        [.plainWrite tid loc (opEval regs e)] regs
        (opUpdate mem loc (opEval regs e))
  | plainRead {loc r v : Nat}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.plainRead loc r) regs mem
        [.plainRead tid loc v]
        (opUpdate regs r v) mem
  | acquireRead {loc r v : Nat}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.acquireRead loc r) regs mem
        [.acquireRead tid loc v]
        (opUpdate regs r v) mem
  | releaseWrite {loc : Nat} {e : OpExpr}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.releaseWrite loc e) regs mem
        [.releaseWrite tid loc (opEval regs e)] regs
        (opUpdate mem loc (opEval regs e))
  | seq {s1 s2 : OpStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List SurfAccess} :
      OpRun tid s1 regs mem t1 regs1 mem1 →
      OpRun tid s2 regs1 mem1 t2 regs2 mem2 →
      OpRun tid (.seq s1 s2) regs mem (t1 ++ t2)
        regs2 mem2
  | ifThen {e : OpExpr} {s1 s2 : OpStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List SurfAccess} :
      opEval regs e ≠ 0 →
      OpRun tid s1 regs mem trace regs' mem' →
      OpRun tid (.ifElse e s1 s2) regs mem trace
        regs' mem'
  | ifElseBranch {e : OpExpr} {s1 s2 : OpStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List SurfAccess} :
      opEval regs e = 0 →
      OpRun tid s2 regs mem trace regs' mem' →
      OpRun tid (.ifElse e s1 s2) regs mem trace
        regs' mem'
  | repeatZero {s : OpStmt}
      {regs : OpRegs} {mem : OpMem} :
      OpRun tid (.repeatN 0 s) regs mem [] regs mem
  | repeatSucc {n : Nat} {s : OpStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List SurfAccess} :
      OpRun tid s regs mem t1 regs1 mem1 →
      OpRun tid (.repeatN n s) regs1 mem1 t2
        regs2 mem2 →
      OpRun tid (.repeatN (n + 1) s) regs mem
        (t1 ++ t2) regs2 mem2

/-- Every access a run emits belongs to the
    running thread and is a surface access: never
    a fence, never relaxed, never SC. -/
theorem opRun_trace_tid {tid : Nat} {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem') :
    ∀ a ∈ trace,
      surfTid a = tid ∧ surfKind a ≠ .fence ∧
      surfMode a ≠ .relaxed ∧ surfMode a ≠ .sc := by
  induction h with
  | skip => intro a ha; simp at ha
  | assign => intro a ha; simp at ha
  | plainWrite =>
      intro a ha
      simp at ha
      subst ha
      simp [surfTid, surfKind, surfMode]
  | plainRead =>
      intro a ha
      simp at ha
      subst ha
      simp [surfTid, surfKind, surfMode]
  | acquireRead =>
      intro a ha
      simp at ha
      subst ha
      simp [surfTid, surfKind, surfMode]
  | releaseWrite =>
      intro a ha
      simp at ha
      subst ha
      simp [surfTid, surfKind, surfMode]
  | seq _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha
  | ifThen _ _ ih => exact ih
  | ifElseBranch _ _ ih => exact ih
  | repeatZero => intro a ha; simp at ha
  | repeatSucc _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha

/-- Inversion for skip: empty trace, state
    unchanged. -/
theorem opRun_skip_inv {tid : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid .skip regs mem trace regs' mem') :
    trace = [] ∧ regs' = regs ∧ mem' = mem := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Inversion for a plain read: the trace is the
    single access recording the observed value,
    which is loaded into the target register. -/
theorem opRun_plainRead_inv {tid loc r : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.plainRead loc r) regs mem trace
      regs' mem') :
    ∃ v, trace = [.plainRead tid loc v] ∧
      regs' = opUpdate regs r v ∧ mem' = mem := by
  cases h with
  | plainRead => exact ⟨_, rfl, rfl, rfl⟩

/-- Inversion for an acquire read, as for a plain
    read but with the acquire access recorded. -/
theorem opRun_acquireRead_inv {tid loc r : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.acquireRead loc r) regs mem
      trace regs' mem') :
    ∃ v, trace = [.acquireRead tid loc v] ∧
      regs' = opUpdate regs r v ∧ mem' = mem := by
  cases h with
  | acquireRead => exact ⟨_, rfl, rfl, rfl⟩

/-- Inversion for a plain write: the trace records
    the evaluated value and memory holds it at the
    written location afterwards. -/
theorem opRun_plainWrite_inv {tid loc : Nat}
    {e : OpExpr}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.plainWrite loc e) regs mem
      trace regs' mem') :
    trace = [.plainWrite tid loc (opEval regs e)] ∧
    regs' = regs ∧
    mem' = opUpdate mem loc (opEval regs e) ∧
    mem' loc = opEval regs e := by
  cases h with
  | plainWrite =>
      exact ⟨rfl, rfl, rfl, opUpdate_self _ _ _⟩

/-- Sequencing concatenates traces: a run of
    `seq s1 s2` is a run of `s1` followed by a run
    of `s2` from the intermediate state, and the
    trace is the append of the two traces. -/
theorem opRun_seq_inv {tid : Nat} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.seq s1 s2) regs mem trace
      regs' mem') :
    ∃ t1 regs1 mem1 t2,
      trace = t1 ++ t2 ∧
      OpRun tid s1 regs mem t1 regs1 mem1 ∧
      OpRun tid s2 regs1 mem1 t2 regs' mem' := by
  cases h with
  | seq h1 h2 => exact ⟨_, _, _, _, rfl, h1, h2⟩

/-- Construction direction of sequencing, stated
    as a trace-append lemma. -/
theorem opRun_seq_trace_append {tid : Nat}
    {s1 s2 : OpStmt}
    {regs regs1 regs' : OpRegs}
    {mem mem1 mem' : OpMem}
    {t1 t2 : List SurfAccess}
    (h1 : OpRun tid s1 regs mem t1 regs1 mem1)
    (h2 : OpRun tid s2 regs1 mem1 t2 regs' mem') :
    OpRun tid (.seq s1 s2) regs mem (t1 ++ t2)
      regs' mem' :=
  OpRun.seq h1 h2

/-- If/else runs exactly one branch, selected by
    the condition value: nonzero selects the
    then-branch, zero the else-branch, with the
    same trace and final state as that branch. -/
theorem opRun_ifElse_cases {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem') :
    (opEval regs e ≠ 0 ∧
      OpRun tid s1 regs mem trace regs' mem') ∨
    (opEval regs e = 0 ∧
      OpRun tid s2 regs mem trace regs' mem') := by
  cases h with
  | ifThen hcond hr => exact Or.inl ⟨hcond, hr⟩
  | ifElseBranch hcond hr =>
      exact Or.inr ⟨hcond, hr⟩

/-- A nonzero condition means the trace is a
    then-branch trace. -/
theorem opRun_ifElse_then_trace {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hcond : opEval regs e ≠ 0)
    (h : OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem') :
    OpRun tid s1 regs mem trace regs' mem' := by
  rcases opRun_ifElse_cases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd h0 hcond

/-- A zero condition means the trace is an
    else-branch trace. -/
theorem opRun_ifElse_else_trace {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hcond : opEval regs e = 0)
    (h : OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem') :
    OpRun tid s2 regs mem trace regs' mem' := by
  rcases opRun_ifElse_cases h with ⟨hne, _⟩ | ⟨_, hr⟩
  · exact absurd hcond hne
  · exact hr

/-- Construction: a nonzero condition lifts a
    then-branch run, trace unchanged. -/
theorem opRun_ifThen_trace {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hcond : opEval regs e ≠ 0)
    (h : OpRun tid s1 regs mem trace regs' mem') :
    OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem' :=
  OpRun.ifThen hcond h

/-- Construction: a zero condition lifts an
    else-branch run, trace unchanged. -/
theorem opRun_ifElse_trace {tid : Nat}
    {e : OpExpr} {s1 s2 : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hcond : opEval regs e = 0)
    (h : OpRun tid s2 regs mem trace regs' mem') :
    OpRun tid (.ifElse e s1 s2) regs mem trace
      regs' mem' :=
  OpRun.ifElseBranch hcond h

/-- `repeatN 0` emits nothing and leaves the
    state unchanged. -/
theorem opRun_repeatN_zero_inv {tid : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.repeatN 0 s) regs mem trace
      regs' mem') :
    trace = [] ∧ regs' = regs ∧ mem' = mem := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Unrolling: a run of `repeatN (n + 1) s` is one
    run of `s` followed by a run of `repeatN n s`,
    traces appended. -/
theorem opRun_repeatN_succ_inv {tid n : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (.repeatN (n + 1) s) regs mem
      trace regs' mem') :
    ∃ t1 regs1 mem1 t2,
      trace = t1 ++ t2 ∧
      OpRun tid s regs mem t1 regs1 mem1 ∧
      OpRun tid (.repeatN n s) regs1 mem1 t2
        regs' mem' := by
  cases h with
  | repeatSucc h1 h2 =>
      exact ⟨_, _, _, _, rfl, h1, h2⟩

/-- Construction direction of unrolling. -/
theorem opRun_repeatN_succ_trace {tid n : Nat}
    {s : OpStmt}
    {regs regs1 regs' : OpRegs}
    {mem mem1 mem' : OpMem}
    {t1 t2 : List SurfAccess}
    (h1 : OpRun tid s regs mem t1 regs1 mem1)
    (h2 : OpRun tid (.repeatN n s) regs1 mem1 t2
      regs' mem') :
    OpRun tid (.repeatN (n + 1) s) regs mem
      (t1 ++ t2) regs' mem' :=
  OpRun.repeatSucc h1 h2

/-- Generation connection, well-formedness: the
    trace of any run, handed to the surface-to-
    graph translation as a one-thread program,
    yields a graph whose `po` is irreflexive,
    transitive and thread-respecting, whatever
    candidate `rf`/`mo` are chosen.  This is the
    earlier `surfExec_po_wellformed`, now fed by a
    generated trace instead of a hand-written
    list. -/
theorem opRun_surfExec_po_wellformed {tid : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (_h : OpRun tid s regs mem trace regs' mem')
    (rf mo : Nat → Nat → Prop) :
    (∀ a, ¬ (surfExec [trace] rf mo).po a a) ∧
    (∀ {a b c}, (surfExec [trace] rf mo).po a b →
      (surfExec [trace] rf mo).po b c →
      (surfExec [trace] rf mo).po a c) ∧
    (∀ {a b}, (surfExec [trace] rf mo).po a b →
      ((surfExec [trace] rf mo).lab a).tid =
        ((surfExec [trace] rf mo).lab b).tid) :=
  surfExec_po_wellformed [trace] rf mo

/-- Generation connection, events: every access
    in a generated trace occurs as an event of
    the translated graph, with its own labelling,
    at an in-bounds index. -/
theorem opRun_trace_event {tid : Nat} {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (_h : OpRun tid s regs mem trace regs' mem')
    (rf mo : Nat → Nat → Prop)
    {a : SurfAccess} (ha : a ∈ trace) :
    ∃ i, i < trace.length ∧
      (surfExec [trace] rf mo).lab i = a.toEv := by
  obtain ⟨i, hi, hlab⟩ :=
    surfEvent_of_mem (prog := [trace]) (rf := rf)
      (mo := mo) (thread := trace) (a := a)
      (by simp) ha
  have hflat : [trace].flatten = trace := by simp
  exact ⟨i, by rwa [hflat] at hi, hlab⟩

/-- Generation connection, order: `po` of the
    translated generated trace orders earlier
    trace positions before later ones — trace
    order is program order.  This uses that every
    generated access carries the same thread id
    (`opRun_trace_tid`), so the same-thread
    condition of `surfPo` always holds. -/
theorem opRun_surfExec_po_of_lt {tid : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem')
    (rf mo : Nat → Nat → Prop)
    {i j : Nat} (hij : i < j)
    (hj : j < trace.length) :
    (surfExec [trace] rf mo).po i j := by
  have hi : i < trace.length :=
    Nat.lt_trans hij hj
  have hflat : [trace].flatten = trace := by simp
  have hget : ∀ {k : Nat} (hk : k < trace.length),
      [trace].flatten.getD k surfDefault =
        trace[k] := by
    intro k hk
    rw [hflat]
    simp [List.getD, List.getElem?_eq_getElem hk]
  have htid_i :
      surfTid trace[i] = tid :=
    (opRun_trace_tid h trace[i]
      (List.getElem_mem hi)).1
  have htid_j :
      surfTid trace[j] = tid :=
    (opRun_trace_tid h trace[j]
      (List.getElem_mem hj)).1
  show surfPo [trace] i j
  refine ⟨hij, ?_, ?_, ?_⟩
  · rwa [hflat]
  · rwa [hflat]
  · rw [hget hi, hget hj, htid_i, htid_j]

/-- The guarded flag program: acquire-read the
    flag at location 1 into register 0; if the
    observed flag equals 1, plain-read the data
    at location 0 into register 1, else skip.
    Which accesses exist depends on the value the
    acquire read observes. -/
def opFlagProg : OpStmt :=
  .seq (.acquireRead 1 0)
    (.ifElse (.eq (.reg 0) (.lit 1))
      (.plainRead 0 1) .skip)

/-- Flag observed as 1: the data read exists.
    For any value `w` the data read may observe,
    there is a run whose trace is the acquire
    flag read followed by the plain data read. -/
theorem opFlagProg_trace_of_one (tid : Nat)
    (regs : OpRegs) (mem : OpMem) (w : Nat) :
    ∃ regs' mem',
      OpRun tid opFlagProg regs mem
        [.acquireRead tid 1 1, .plainRead tid 0 w]
        regs' mem' ∧
      SurfAccess.plainRead tid 0 w ∈
        [SurfAccess.acquireRead tid 1 1,
          SurfAccess.plainRead tid 0 w] := by
  refine ⟨opUpdate (opUpdate regs 0 1) 1 w, mem,
    ?_, by simp⟩
  apply OpRun.seq
    (OpRun.acquireRead (tid := tid) (loc := 1)
      (r := 0) (v := 1) (regs := regs) (mem := mem))
  apply OpRun.ifThen _ OpRun.plainRead
  simp [opEval, opUpdate]

/-- Flag observed as 0: the data read does not
    exist.  There is a run whose trace is the
    acquire flag read alone, containing no plain
    data read of location 0 with any value. -/
theorem opFlagProg_trace_of_zero (tid : Nat)
    (regs : OpRegs) (mem : OpMem) :
    ∃ regs' mem',
      OpRun tid opFlagProg regs mem
        [.acquireRead tid 1 0] regs' mem' ∧
      ∀ w, SurfAccess.plainRead tid 0 w ∉
        [SurfAccess.acquireRead tid 1 0] := by
  refine ⟨opUpdate regs 0 0, mem, ?_, fun w hw => ?_⟩
  · apply OpRun.seq
      (OpRun.acquireRead (tid := tid) (loc := 1)
        (r := 0) (v := 0) (regs := regs) (mem := mem))
    apply OpRun.ifElseBranch _ OpRun.skip
    simp [opEval, opUpdate]
  · simp at hw

/-- Every run of the guarded flag program is one
    of the two shapes: either the flag observed
    is 1 and the data read exists in the trace,
    or the flag observed is not 1 and the trace
    is the flag read alone.  The observed value
    decides which accesses exist. -/
theorem opFlagProg_cases {tid : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid opFlagProg regs mem trace
      regs' mem') :
    (∃ w, trace =
        [.acquireRead tid 1 1,
          .plainRead tid 0 w]) ∨
    (∃ v, v ≠ 1 ∧
        trace = [.acquireRead tid 1 v]) := by
  unfold opFlagProg at h
  obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
    opRun_seq_inv h
  obtain ⟨v, ht1, hregs1, hmem1⟩ :=
    opRun_acquireRead_inv h1
  subst ht1
  subst hregs1
  subst hmem1
  rcases opRun_ifElse_cases h2 with
    ⟨hcond, hthen⟩ | ⟨hcond, helse⟩
  · have hv : v = 1 := by
      by_cases hv : v = 1
      · exact hv
      · simp [opEval, opUpdate, hv] at hcond
    subst hv
    obtain ⟨w, ht2, -, -⟩ :=
      opRun_plainRead_inv hthen
    exact Or.inl ⟨w, by simp [htrace, ht2]⟩
  · have hv : v ≠ 1 := by
      intro hv
      subst hv
      simp [opEval, opUpdate] at hcond
    obtain ⟨ht2, -, -⟩ := opRun_skip_inv helse
    exact Or.inr ⟨v, hv, by rw [htrace, ht2]; simp⟩

/-- A plain read can always observe the value
    memory currently holds at its location: the
    memory-coherent observation is among the
    generated candidates. -/
theorem opPlainRead_mem_run (tid loc r : Nat)
    (regs : OpRegs) (mem : OpMem) :
    ∃ regs',
      OpRun tid (.plainRead loc r) regs mem
        [.plainRead tid loc (mem loc)] regs' mem :=
  ⟨opUpdate regs r (mem loc), OpRun.plainRead⟩

/-- Single-thread coherence sanity: a plain write
    of `v` to `loc` followed by a plain read of
    `loc` has a run in which the read observes
    `v` — the value memory holds at `loc` after
    the write (`mem' loc = v`, and the read loads
    `v` into its register). -/
theorem opWrite_then_read_coherent
    (tid loc r v : Nat)
    (regs : OpRegs) (mem : OpMem) :
    ∃ regs' mem',
      OpRun tid
        (.seq (.plainWrite loc (.lit v))
          (.plainRead loc r))
        regs mem
        [.plainWrite tid loc v,
          .plainRead tid loc v]
        regs' mem' ∧
      mem' loc = v ∧ regs' r = v := by
  refine ⟨opUpdate regs r v, opUpdate mem loc v,
    ?_, opUpdate_self _ _ _, opUpdate_self _ _ _⟩
  exact OpRun.seq OpRun.plainWrite OpRun.plainRead


/- ── Spawn/join + fences core ──
   The operational section above generates one
   thread's trace; fences and thread creation are
   absent, and the surface access type has no
   fence constructor.  This section adds a
   concurrent statement layer over it: acquire /
   release / acq-rel fence statements, and a
   structured `spawnJoin child s` statement that
   spawns a child thread running `s` and joins it
   before the parent continues.  Primary sources
   for the shape: Lahav, Vafeiadis, Kang, Hur &
   Dreyer, "Repairing Sequential Consistency in
   C/C++11", PLDI 2017 (RC11), for fences as
   graph events whose release/acquire modes take
   part in synchronizes-with exactly as
   release/acquire accesses do (the `rcSw` fence
   clauses above, and `rcMessagePassingFence`);
   the C++ standard's thread rules
   ([thread.thread.member] in the C++17 draft
   N4659): completion of thread creation
   synchronizes-with the beginning of the new
   thread, and completion of a thread
   synchronizes-with the corresponding successful
   `join()` return — the two edges `concHbEdge`
   records for spawn and join markers; and
   Blumofe & Leiserson, "Scheduling
   Multithreaded Computations by Work Stealing",
   JACM 46(5), 1999, for the structured fork-join
   (spawn/sync) computation shape: a spawn node
   enables the child and the parent continuation,
   and the join (sync) node is enabled only when
   the children complete.  The rules below are
   written in this file's own style; no code is
   taken from those works.

   Model.  A concurrent trace mixes surface
   accesses (lifted unchanged), fence markers
   carrying their mode, and spawn/join markers
   naming parent and child thread ids.
   `ConcStmt` wraps a single-thread `OpStmt` as
   `base`, adds the three fence statements,
   sequencing, if/else and bounded repeat as
   before, and `spawnJoin child s`.  A run of
   `spawnJoin child s` on thread `tid` emits the
   spawn marker, then exactly the child's trace
   (the child starts from a copy of the parent's
   registers and the current memory), then the
   join marker; the parent's registers are
   unchanged (the child's register file is
   discarded) and memory is whatever the child
   left — the join makes the child's writes the
   memory the parent continues with.  Fence
   statements emit one fence marker and change
   neither registers nor memory: their ordering
   force lives in the graph layer (`rcSw`), not
   in the generation step.  `concExec` translates
   a concurrent trace to a graph: surface and
   fence markers become events (spawn/join
   markers get a default labelling and are never
   spoken about as events), `po` is trace order
   within one thread.  `concHbEdge`/`concHb`
   record the happens-before shape generation
   guarantees: program order, the spawn edge
   from a spawn marker to later child accesses,
   and the join edge from earlier child accesses
   to the join marker, transitively closed.

   What is proved: fence statements invert to a
   single marker with state unchanged, and their
   graph events are fences that release/acquire
   as their mode says; `spawnJoin` inverts to
   spawn marker, child trace, join marker, with
   a child run and parent registers preserved;
   sequencing appends traces; no generated event
   is relaxed or SC, and every generated fence
   event has an acquire, release or acq-rel mode;
   a child plain write is visible after the join
   — the parent plain-reading the location after
   `spawnJoin` has a run observing the child's
   written value, with the trace showing spawn,
   child write, join, parent read in order; the
   fence message-passing program (plain data
   write, release fence, plain flag write ‖ plain
   flag read, acquire fence, plain data read)
   generates its two traces, and its combined
   trace translated by `concExec` admits no
   consistent candidate in which the flag read
   reads the flag write and the data read still
   reads an initial write the data write
   overwrites (reusing `rcMessagePassingFence`);
   and the spawn/join happens-before edges hold
   by construction and compose transitively, so
   in the concrete parent-write / spawn /
   child-write / join / parent-read trace the
   parent write happens-before the child write
   and the child write happens-before the parent
   read.

   Honest scope.  This is structured fork-join
   generation only: the child runs to completion
   inside the `spawnJoin` statement, so there is
   still no interleaving or scheduling of parent
   continuation against child, no detached
   threads, no thread handles or joining a
   thread spawned elsewhere, and no proof that
   every consistent candidate execution arises
   from some interleaving.  `rf`/`mo` remain
   candidate choices handed to `concExec`.
   Spawn/join markers are not graph events, so
   the spawn/join synchronizes-with edges live
   in `concHb`, not yet inside `rcHb` of the
   translated graph; merging the two relations
   is future work.  There is no SC fence (the
   surface has no SC mode), no locks, no RMW
   statement, and the loop is still bounded
   `repeatN`.  No parser, semantic analysis or
   full-surface lowering is modelled, and no
   claim is made that the compiler emits this
   statement shape. -/

/-- One entry of a concurrent trace: a surface
    access, a fence marker with its mode, or a
    spawn/join marker naming parent and child. -/
inductive ConcAccess where
  | surf (a : SurfAccess)
  | fenceAcquire (tid : Nat)
  | fenceRelease (tid : Nat)
  | fenceAcqRel (tid : Nat)
  | spawn (parent child : Nat)
  | join (parent child : Nat)
  deriving DecidableEq, Repr

/-- Thread an entry belongs to: for spawn/join
    markers, the parent thread executing them. -/
def concTid : ConcAccess → Nat
  | .surf a => surfTid a
  | .fenceAcquire t => t
  | .fenceRelease t => t
  | .fenceAcqRel t => t
  | .spawn p _ => p
  | .join p _ => p

/-- Graph event of an entry, when it is one:
    surface accesses and fences are events;
    spawn/join markers are not. -/
def concEv : ConcAccess → Option RCEv
  | .surf a => some a.toEv
  | .fenceAcquire t =>
      some ⟨t, 0, 0, .fence, .acquire⟩
  | .fenceRelease t =>
      some ⟨t, 0, 0, .fence, .release⟩
  | .fenceAcqRel t =>
      some ⟨t, 0, 0, .fence, .acqRel⟩
  | .spawn _ _ => none
  | .join _ _ => none

theorem concEv_fenceAcquire (t : Nat) :
    concEv (.fenceAcquire t) =
      some ⟨t, 0, 0, .fence, .acquire⟩ :=
  rfl

theorem concEv_fenceRelease (t : Nat) :
    concEv (.fenceRelease t) =
      some ⟨t, 0, 0, .fence, .release⟩ :=
  rfl

theorem concEv_spawn_join (p c : Nat) :
    concEv (.spawn p c) = none ∧
    concEv (.join p c) = none :=
  ⟨rfl, rfl⟩

/-- Concurrent statements over the single-thread
    fragment: base statements, fences, sequencing,
    branching, bounded repeat, and structured
    spawn/join of a child statement. -/
inductive ConcStmt where
  | base (s : OpStmt)
  | fenceAcquire
  | fenceRelease
  | fenceAcqRel
  | seq (s1 s2 : ConcStmt)
  | ifElse (e : OpExpr) (s1 s2 : ConcStmt)
  | repeatN (n : Nat) (s : ConcStmt)
  | spawnJoin (child : Nat) (s : ConcStmt)
  deriving DecidableEq, Repr

/-- Big-step generation for concurrent statements.
    A fence emits its marker and changes nothing.
    `spawnJoin child s` emits the spawn marker,
    the child's trace (child starting from a copy
    of the parent's registers), and the join
    marker; parent registers are preserved and
    memory is the child's final memory. -/
inductive ConcRun :
    Nat → ConcStmt → OpRegs → OpMem →
      List ConcAccess → OpRegs → OpMem → Prop where
  | base {tid : Nat} {s : OpStmt} {regs regs' : OpRegs}
      {mem mem' : OpMem} {t : List SurfAccess} :
      OpRun tid s regs mem t regs' mem' →
      ConcRun tid (.base s) regs mem
        (t.map .surf) regs' mem'
  | fenceAcquire {tid : Nat} {regs : OpRegs} {mem : OpMem} :
      ConcRun tid .fenceAcquire regs mem
        [.fenceAcquire tid] regs mem
  | fenceRelease {tid : Nat} {regs : OpRegs} {mem : OpMem} :
      ConcRun tid .fenceRelease regs mem
        [.fenceRelease tid] regs mem
  | fenceAcqRel {tid : Nat} {regs : OpRegs} {mem : OpMem} :
      ConcRun tid .fenceAcqRel regs mem
        [.fenceAcqRel tid] regs mem
  | seq {tid : Nat} {s1 s2 : ConcStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List ConcAccess} :
      ConcRun tid s1 regs mem t1 regs1 mem1 →
      ConcRun tid s2 regs1 mem1 t2 regs2 mem2 →
      ConcRun tid (.seq s1 s2) regs mem
        (t1 ++ t2) regs2 mem2
  | ifThen {tid : Nat} {e : OpExpr} {s1 s2 : ConcStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List ConcAccess} :
      opEval regs e ≠ 0 →
      ConcRun tid s1 regs mem trace regs' mem' →
      ConcRun tid (.ifElse e s1 s2) regs mem trace
        regs' mem'
  | ifElseBranch {tid : Nat} {e : OpExpr} {s1 s2 : ConcStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List ConcAccess} :
      opEval regs e = 0 →
      ConcRun tid s2 regs mem trace regs' mem' →
      ConcRun tid (.ifElse e s1 s2) regs mem trace
        regs' mem'
  | repeatZero {tid : Nat} {s : ConcStmt}
      {regs : OpRegs} {mem : OpMem} :
      ConcRun tid (.repeatN 0 s) regs mem []
        regs mem
  | repeatSucc {tid : Nat} {n : Nat} {s : ConcStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List ConcAccess} :
      ConcRun tid s regs mem t1 regs1 mem1 →
      ConcRun tid (.repeatN n s) regs1 mem1 t2
        regs2 mem2 →
      ConcRun tid (.repeatN (n + 1) s) regs mem
        (t1 ++ t2) regs2 mem2
  | spawnJoin {tid child : Nat} {s : ConcStmt}
      {regs regsChild : OpRegs}
      {mem mem' : OpMem} {t : List ConcAccess} :
      ConcRun child s regs mem t regsChild mem' →
      ConcRun tid (.spawnJoin child s) regs mem
        (.spawn tid child :: t ++ [.join tid child])
        regs mem'

/-- Inversion for an acquire fence: one marker,
    state unchanged. -/
theorem concRun_fenceAcquire_inv {tid : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid .fenceAcquire regs mem trace
      regs' mem') :
    trace = [.fenceAcquire tid] ∧ regs' = regs ∧
    mem' = mem := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Inversion for a release fence, as for acquire. -/
theorem concRun_fenceRelease_inv {tid : Nat}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid .fenceRelease regs mem trace
      regs' mem') :
    trace = [.fenceRelease tid] ∧ regs' = regs ∧
    mem' = mem := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Inversion for spawn/join: the trace is the
    spawn marker, then a child trace generated by
    a run of the child statement on the child
    thread from the parent's registers, then the
    join marker; parent registers are preserved
    and final memory is the child's. -/
theorem concRun_spawnJoin_inv {tid child : Nat}
    {s : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess}
    (h : ConcRun tid (.spawnJoin child s) regs mem
      trace regs' mem') :
    ∃ t regsChild,
      trace =
        .spawn tid child :: t ++ [.join tid child] ∧
      ConcRun child s regs mem t regsChild mem' ∧
      regs' = regs := by
  cases h with
  | spawnJoin hchild =>
      exact ⟨_, _, rfl, hchild, rfl⟩

/-- Inversion for sequencing: trace append of two
    runs through an intermediate state. -/
theorem concRun_seq_inv {tid : Nat}
    {s1 s2 : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess}
    (h : ConcRun tid (.seq s1 s2) regs mem trace
      regs' mem') :
    ∃ t1 regs1 mem1 t2,
      trace = t1 ++ t2 ∧
      ConcRun tid s1 regs mem t1 regs1 mem1 ∧
      ConcRun tid s2 regs1 mem1 t2 regs' mem' := by
  cases h with
  | seq h1 h2 => exact ⟨_, _, _, _, rfl, h1, h2⟩

/-- No generated event is relaxed or SC, and every
    generated fence event has an acquire, release
    or acq-rel mode: generation introduces no mode
    outside the surface discipline. -/
theorem concRun_trace_modes {tid : Nat}
    {s : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem') :
    ∀ a ∈ trace, ∀ e, concEv a = some e →
      e.mode ≠ .relaxed ∧ e.mode ≠ .sc ∧
      (e.kind = .fence →
        e.mode = .acquire ∨ e.mode = .release ∨
        e.mode = .acqRel) := by
  induction h with
  | base hbase =>
      intro a ha e he
      rcases List.mem_map.mp ha with ⟨x, _hx, rfl⟩
      simp only [concEv, Option.some.injEq] at he
      subst he
      have hmode := surfMode_not_relaxed_sc x
      refine ⟨hmode.1, hmode.2, fun hk => ?_⟩
      exact absurd hk (surfKind_not_fence x)
  | fenceAcquire =>
      intro a ha e he
      simp at ha
      subst ha
      simp only [concEv, Option.some.injEq] at he
      subst he
      exact ⟨by simp, by simp,
        fun _ => Or.inl rfl⟩
  | fenceRelease =>
      intro a ha e he
      simp at ha
      subst ha
      simp only [concEv, Option.some.injEq] at he
      subst he
      exact ⟨by simp, by simp,
        fun _ => Or.inr (Or.inl rfl)⟩
  | fenceAcqRel =>
      intro a ha e he
      simp at ha
      subst ha
      simp only [concEv, Option.some.injEq] at he
      subst he
      exact ⟨by simp, by simp,
        fun _ => Or.inr (Or.inr rfl)⟩
  | seq _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha
  | ifThen _ _ ih => exact ih
  | ifElseBranch _ _ ih => exact ih
  | repeatZero =>
      intro a ha
      simp at ha
  | repeatSucc _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 a ha
      · exact ih2 a ha
  | spawnJoin _ ih =>
      intro a ha e he
      simp only [List.mem_cons, List.mem_append,
        List.mem_singleton] at ha
      rcases ha with (rfl | ha) | (rfl | ha)
      · simp [concEv] at he
      · exact ih a ha e he
      · simp [concEv] at he
      · simp at ha

/-- Child-write visibility across the join: a
    child plain-writing `v` to `loc`, joined, then
    the parent plain-reading `loc`, has a run in
    which the read observes `v` — the join makes
    the child's write the memory the parent
    continues with.  The trace is spawn, child
    write, join, parent read, in that order. -/
theorem concSpawnJoin_child_write_visible
    (tid child loc r v : Nat)
    (regs : OpRegs) (mem : OpMem) :
    ∃ regs' mem',
      ConcRun tid
        (.seq
          (.spawnJoin child
            (.base (.plainWrite loc (.lit v))))
          (.base (.plainRead loc r)))
        regs mem
        [.spawn tid child,
         .surf (.plainWrite child loc v),
         .join tid child,
         .surf (.plainRead tid loc v)]
        regs' mem' ∧
      mem' loc = v ∧ regs' r = v := by
  refine ⟨opUpdate regs r v, opUpdate mem loc v,
    ?_, opUpdate_self _ _ _, opUpdate_self _ _ _⟩
  have hchild :
      ConcRun child (.base (.plainWrite loc (.lit v)))
        regs mem [.surf (.plainWrite child loc v)]
        regs (opUpdate mem loc v) :=
    ConcRun.base OpRun.plainWrite
  have hspawn := ConcRun.spawnJoin (tid := tid) hchild
  have hread :
      ConcRun tid (.base (.plainRead loc r)) regs
        (opUpdate mem loc v)
        [.surf (.plainRead tid loc v)]
        (opUpdate regs r v) (opUpdate mem loc v) :=
    ConcRun.base OpRun.plainRead
  have h := ConcRun.seq hspawn hread
  simpa using h

/-- Default entry for out-of-bounds trace indices;
    no theorem speaks about such indices. -/
def concDefault : ConcAccess := .fenceAcquire 0

/-- Labelling of a concurrent trace index: the
    entry's graph event, or a default fence event
    for markers and out-of-bounds indices. -/
def concLab (trace : List ConcAccess) (i : Nat) :
    RCEv :=
  (concEv (trace.getD i concDefault)).getD
    ⟨0, 0, 0, .fence, .acquire⟩

/-- Program order of a concurrent trace: earlier
    index, both in bounds, same thread. -/
def concPo (trace : List ConcAccess)
    (a b : Nat) : Prop :=
  a < b ∧ a < trace.length ∧ b < trace.length ∧
  concTid (trace.getD a concDefault) =
    concTid (trace.getD b concDefault)

/-- Candidate graph of a concurrent trace: events
    and `po` from the trace, `rf`/`mo` the
    candidate choices consistency judges. -/
def concExec (trace : List ConcAccess)
    (rf mo : Nat → Nat → Prop) : RCExec where
  lab := concLab trace
  po := concPo trace
  rf := rf
  mo := mo

/-- Translated `po` is irreflexive and transitive
    and stays within one thread. -/
theorem concPo_wellformed (trace : List ConcAccess) :
    (∀ a, ¬ concPo trace a a) ∧
    (∀ {a b c}, concPo trace a b →
      concPo trace b c → concPo trace a c) := by
  refine ⟨fun a h => Nat.lt_irrefl a h.1, ?_⟩
  intro a b c h1 h2
  exact ⟨Nat.lt_trans h1.1 h2.1, h1.2.1, h2.2.2.1,
    h1.2.2.2.trans h2.2.2.2⟩

/-- Happens-before edges generation guarantees:
    program order, the spawn edge (spawn marker
    to a later access of the child thread — thread
    creation synchronizes-with the child's start),
    and the join edge (an earlier access of the
    child thread to the join marker — the child's
    completion synchronizes-with the join return). -/
def concHbEdge (trace : List ConcAccess)
    (i j : Nat) : Prop :=
  concPo trace i j ∨
  (∃ p c, trace.getD i concDefault = .spawn p c ∧
    concTid (trace.getD j concDefault) = c ∧ i < j) ∨
  (∃ p c, trace.getD j concDefault = .join p c ∧
    concTid (trace.getD i concDefault) = c ∧ i < j)

/-- Happens-before of a generated trace: the
    transitive closure of its guaranteed edges. -/
def concHb (trace : List ConcAccess) :
    Nat → Nat → Prop :=
  RCClos (concHbEdge trace)

theorem concHb_of_po {trace : List ConcAccess}
    {i j : Nat} (h : concPo trace i j) :
    concHb trace i j :=
  .base (Or.inl h)

theorem concHb_spawn_child {trace : List ConcAccess}
    {i j p c : Nat}
    (hi : trace.getD i concDefault = .spawn p c)
    (hj : concTid (trace.getD j concDefault) = c)
    (hij : i < j) :
    concHb trace i j :=
  .base (Or.inr (Or.inl ⟨p, c, hi, hj, hij⟩))

theorem concHb_child_join {trace : List ConcAccess}
    {i j p c : Nat}
    (hj : trace.getD j concDefault = .join p c)
    (hi : concTid (trace.getD i concDefault) = c)
    (hij : i < j) :
    concHb trace i j :=
  .base (Or.inr (Or.inr ⟨p, c, hj, hi, hij⟩))

theorem concHb_trans {trace : List ConcAccess}
    {i j k : Nat} (h1 : concHb trace i j)
    (h2 : concHb trace j k) :
    concHb trace i k :=
  .trans h1 h2

/-- Concrete spawn/join happens-before: parent
    plain write, spawn, child plain write, join,
    parent plain read — the parent write
    happens-before the child write (spawn edge)
    and the child write happens-before the parent
    read (join edge, then program order), hence
    parent write happens-before parent read
    through the child. -/
theorem concSpawnJoin_hb_example :
    let trace : List ConcAccess :=
      [.surf (.plainWrite 0 0 1), .spawn 0 1,
       .surf (.plainWrite 1 1 1), .join 0 1,
       .surf (.plainRead 0 1 1)]
    concHb trace 0 2 ∧ concHb trace 2 4 ∧
    concHb trace 0 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact concHb_trans
      (concHb_of_po (i := 0) (j := 1) ⟨by decide, by decide,
        by decide, rfl⟩)
      (concHb_spawn_child (i := 1) (j := 2) (p := 0) (c := 1) rfl rfl (by decide))
  · exact concHb_trans
      (concHb_child_join (i := 2) (j := 3) (p := 0) (c := 1) rfl rfl (by decide))
      (concHb_of_po (i := 3) (j := 4) ⟨by decide, by decide,
        by decide, rfl⟩)
  · exact concHb_trans
      (concHb_trans
        (concHb_of_po (i := 0) (j := 1) ⟨by decide, by decide,
          by decide, rfl⟩)
        (concHb_spawn_child (i := 1) (j := 2) (p := 0) (c := 1) rfl rfl (by decide)))
      (concHb_trans
        (concHb_child_join (i := 2) (j := 3) (p := 0) (c := 1) rfl rfl (by decide))
        (concHb_of_po (i := 3) (j := 4) ⟨by decide, by decide,
          by decide, rfl⟩))

/-- Fence message-passing writer: plain data
    write, release fence, plain flag write. -/
def concFenceMpWriter : ConcStmt :=
  .seq (.base (.plainWrite 0 (.lit 1)))
    (.seq .fenceRelease
      (.base (.plainWrite 1 (.lit 1))))

/-- Fence message-passing reader: plain flag read,
    acquire fence, plain data read. -/
def concFenceMpReader : ConcStmt :=
  .seq (.base (.plainRead 1 0))
    (.seq .fenceAcquire (.base (.plainRead 0 1)))

/-- The writer generates its fence trace. -/
theorem concFenceMpWriter_run (regs : OpRegs)
    (mem : OpMem) :
    ∃ regs' mem',
      ConcRun 0 concFenceMpWriter regs mem
        [.surf (.plainWrite 0 0 1), .fenceRelease 0,
         .surf (.plainWrite 0 1 1)] regs' mem' := by
  refine ⟨regs, opUpdate (opUpdate mem 0 1) 1 1, ?_⟩
  unfold concFenceMpWriter
  refine ConcRun.seq (regs1 := regs)
    (mem1 := opUpdate mem 0 1)
    (t1 := [.surf (.plainWrite 0 0 1)])
    (t2 := [.fenceRelease 0, .surf (.plainWrite 0 1 1)]) ?_
    (ConcRun.seq (regs := regs) (mem := opUpdate mem 0 1)
      (regs1 := regs) (mem1 := opUpdate mem 0 1)
      (t1 := [.fenceRelease 0])
      (t2 := [.surf (.plainWrite 0 1 1)]) ?_ ?_)
  · exact ConcRun.base OpRun.plainWrite
  · exact ConcRun.fenceRelease
  · exact ConcRun.base OpRun.plainWrite

/-- The reader generates its fence trace, flag
    read observing 1 and data read observing 0 —
    the stale candidate shape. -/
theorem concFenceMpReader_run (regs : OpRegs)
    (mem : OpMem) :
    ∃ regs' mem',
      ConcRun 1 concFenceMpReader regs mem
        [.surf (.plainRead 1 1 1), .fenceAcquire 1,
         .surf (.plainRead 1 0 0)] regs' mem' := by
  refine ⟨opUpdate (opUpdate regs 0 1) 1 0, mem, ?_⟩
  unfold concFenceMpReader
  refine ConcRun.seq (regs1 := opUpdate regs 0 1)
    (mem1 := mem)
    (t1 := [.surf (.plainRead 1 1 1)])
    (t2 := [.fenceAcquire 1, .surf (.plainRead 1 0 0)]) ?_
    (ConcRun.seq (regs := opUpdate regs 0 1) (mem := mem)
      (regs1 := opUpdate regs 0 1) (mem1 := mem)
      (t1 := [.fenceAcquire 1])
      (t2 := [.surf (.plainRead 1 0 0)]) ?_ ?_)
  · exact ConcRun.base OpRun.plainRead
  · exact ConcRun.fenceAcquire
  · exact ConcRun.base OpRun.plainRead

/-- Fence message passing, generated form: the
    combined writer/reader trace, translated by
    `concExec`, admits no consistent candidate in
    which the flag read reads from the flag write
    and the data read reads from an initial write
    the data write overwrites in modification
    order.  The fences synchronize exactly where
    release/acquire accesses would
    (`rcMessagePassingFence`). -/
theorem concFenceMp_stale_forbidden
    {rf mo : Nat → Nat → Prop} {init : Nat}
    (hG : RCConsistent
      (concExec
        [.surf (.plainWrite 0 0 1), .fenceRelease 0,
         .surf (.plainWrite 0 1 1),
         .surf (.plainRead 1 1 1), .fenceAcquire 1,
         .surf (.plainRead 1 0 0)] rf mo))
    (hrf : rf 2 3) (hstale : rf init 5)
    (hmo : mo init 0) : False := by
  apply rcMessagePassingFence hG
    (dw := 0) (frel := 1) (fw := 2) (fr := 3)
    (facq := 4) (dr := 5) (init := init)
  · exact ⟨by simp, by simp, by decide, rfl⟩
  · exact ⟨by simp, by simp, by decide, rfl⟩
  · exact hrf
  · exact ⟨by simp, by simp, by decide, rfl⟩
  · exact ⟨by simp, by simp, by decide, rfl⟩
  · simp [concExec, concLab, concEv, concDefault]
  · exact Or.inl (by simp [concExec, concLab, concEv, concDefault])
  · simp [concExec, concLab, concEv, concDefault]
  · exact Or.inl (by simp [concExec, concLab, concEv, concDefault])
  · exact Or.inl (by simp [concExec, concLab, concEv, concDefault, SurfAccess.toEv, surfKind])
  · exact hstale
  · exact hmo

/- ── Plain-location discipline derivation core ──
   The mixed DRF-SC section above proved the
   guarded plain package under a hypothesis,
   `rcPlainLocDiscipline`: a location accessed
   plainly is accessed only plainly.  That
   hypothesis was stated on execution graphs,
   not derived from surface programs.  This
   section derives it from a surface typing
   discipline, in the shape the literature
   gives the plain/atomic split.  Boehm &
   Adve, "Foundations of the C++ Concurrency
   Memory Model", PLDI 2008: memory actions
   split into synchronization actions (atomic
   load/store/RMW, lock/unlock) and ordinary
   data operations, and a data race needs at
   least one data operation.  Lahav,
   Vafeiadis, Kang, Hur & Dreyer, "Repairing
   Sequential Consistency in C/C++11", PLDI
   2017 (RC11), §1: non-atomic accesses are
   for normal data, races on them are
   programming errors, and atomic accesses
   are the ones intended for communication
   between threads.  Kaiser, Dang, Dreyer,
   Lahav & Vafeiadis, "Strong Logic for Weak
   Memory", ECOOP 2017, make the same split
   a fragment boundary: RA+NA is release/
   acquire accesses plus "nonatomic" normal-
   data accesses.  In all three the split is
   a property of the location's declared
   kind, not of an individual access chosen
   at run time: a normal-data location is
   accessed non-atomically, a communication
   location atomically.  XPhage's surface
   version of that declaration is modelled
   here as a location classification
   `cls : Nat → LocClass`; an access is
   well-formed when its mode agrees with the
   classification of its location (plain
   mode exactly at plain locations, acquire/
   release/acq-rel exactly at atomic ones).
   Initial writes are plain, so a location
   with an initial write is a plain location
   under this discipline — flag locations
   get their initial value some other way,
   which the graph model does not yet say.

   What is proved: no well-formed program
   mixes a plain and a non-plain access at
   one location; the translated graph of a
   well-formed surface program satisfies
   `rcPlainLocDiscipline` (the out-of-bounds
   default event is a plain read of location
   0, so the full-graph form needs location
   0 classified plain — an artefact of the
   total labelling, stated, not hidden; the
   in-bounds form needs no such hypothesis);
   well-formedness of operational and
   concurrent statements is preserved into
   every generated trace, so generated
   traces inherit the discipline; a boolean
   checker decides access/program
   well-formedness soundly and completely;
   the guarded message-passing program is
   well-formed under data-plain/flag-atomic
   classification; a mixed program (plain
   write and release write at one location)
   is well-formed under no classification
   and its graph really does violate the
   discipline, so the discipline is a real
   restriction, not a tautology; and the
   guarded package of the mixed section now
   applies to well-formed surface programs
   with the discipline derived rather than
   assumed (consistency, race-freedom, no
   RMW and po totality remain hypotheses —
   po totality over all indices still fails
   for translated graphs because of the
   out-of-bounds default events, a
   pre-existing artefact of the graph type).

   Honest scope.  The classification is a
   model of the surface declaration, not yet
   derived from real XPhage source: no
   parser or semantic analysis is modelled,
   so nothing here shows the compiler
   assigns or enforces this classification
   on actual programs, and aliasing (two
   names for one location, or one name
   reaching two locations) is absent —
   locations are bare numbers.  Fence events
   in the concurrent trace carry location 0
   in `concEv`, so the discipline is stated
   for surface accesses of a concurrent
   trace, not for the fence-labelled graph;
   merging fences/spawn/join edges into the
   graph happens-before is still future
   work, as are interleaving/scheduling,
   locks, unbounded loops, full-surface
   lowering, the real optimization pipeline
   and assembling/linking.  No whole-
   language or Rust-level claim is made. -/

/-- The declared kind of a location: plain
    normal data, or atomic communication. -/
inductive LocClass where
  | plain
  | atomic
  deriving DecidableEq, Repr

/-- A surface access respects a location
    classification when its mode is plain
    exactly at plain locations.  Acquire,
    release and acq-rel accesses therefore
    live exactly at atomic locations. -/
def AccessWf (cls : Nat → LocClass)
    (a : SurfAccess) : Prop :=
  surfMode a = .plain ↔
    cls (surfLoc a) = .plain

/-- A plain well-formed access sits at a
    plain location. -/
theorem accessWf_plain_loc {cls : Nat → LocClass}
    {a : SurfAccess} (h : AccessWf cls a)
    (hm : surfMode a = .plain) :
    cls (surfLoc a) = .plain :=
  h.mp hm

/-- A non-plain well-formed access sits at
    an atomic location. -/
theorem accessWf_atomic_loc {cls : Nat → LocClass}
    {a : SurfAccess} (h : AccessWf cls a)
    (hm : surfMode a ≠ .plain) :
    cls (surfLoc a) = .atomic := by
  cases hc : cls (surfLoc a) with
  | plain => exact absurd (h.mpr hc) hm
  | atomic => rfl

/-- At an atomic location, a well-formed
    access is non-plain. -/
theorem accessWf_mode_of_atomic
    {cls : Nat → LocClass} {a : SurfAccess}
    (h : AccessWf cls a)
    (hc : cls (surfLoc a) = .atomic) :
    surfMode a ≠ .plain := by
  intro hm
  rw [h.mp hm] at hc
  cases hc

/-- At a plain location, a well-formed
    access is plain. -/
theorem accessWf_mode_of_plain
    {cls : Nat → LocClass} {a : SurfAccess}
    (h : AccessWf cls a)
    (hc : cls (surfLoc a) = .plain) :
    surfMode a = .plain :=
  h.mpr hc

/-- The heart of the derivation: two
    well-formed accesses at one location
    cannot split plain/non-plain.  The
    classification of the shared location
    decides both modes. -/
theorem accessWf_no_mixed_pair
    {cls : Nat → LocClass} {a b : SurfAccess}
    (ha : AccessWf cls a) (hb : AccessWf cls b)
    (hloc : surfLoc a = surfLoc b)
    (hma : surfMode a = .plain) :
    surfMode b = .plain := by
  apply hb.mpr
  rw [← hloc]
  exact ha.mp hma

/-- Symmetric form: a non-plain well-formed
    access forces every well-formed access
    at its location non-plain. -/
theorem accessWf_no_mixed_pair'
    {cls : Nat → LocClass} {a b : SurfAccess}
    (ha : AccessWf cls a) (hb : AccessWf cls b)
    (hloc : surfLoc a = surfLoc b)
    (hma : surfMode a ≠ .plain) :
    surfMode b ≠ .plain := by
  intro hmb
  exact hma
    (accessWf_no_mixed_pair hb ha hloc.symm hmb)

/-- A surface program is well-formed under a
    classification when every access in
    every thread is. -/
def ProgWf (cls : Nat → LocClass)
    (prog : SurfProg) : Prop :=
  ∀ a ∈ prog.flatten, AccessWf cls a

/-- In-bounds plain-location discipline of a
    translated well-formed program: two
    in-bounds events at one location, the
    first plain, make the second plain.
    This is `rcPlainLocDiscipline` restricted
    to real events, with no hypothesis on
    location 0. -/
theorem surfExec_plainLocDiscipline_inbounds
    {cls : Nat → LocClass} {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    (hwf : ProgWf cls prog)
    {a b : Nat}
    (ha : a < prog.flatten.length)
    (hb : b < prog.flatten.length)
    (hloc : ((surfExec prog rf mo).lab a).loc =
      ((surfExec prog rf mo).lab b).loc)
    (hma : ((surfExec prog rf mo).lab a).mode =
      .plain) :
    ((surfExec prog rf mo).lab b).mode =
      .plain := by
  have hpa := surfExec_preserves (rf := rf)
    (mo := mo) ha
  have hpb := surfExec_preserves (rf := rf)
    (mo := mo) hb
  rw [hpa.2.1, hpb.2.1] at hloc
  rw [hpa.2.2.2.2] at hma
  rw [hpb.2.2.2.2]
  exact accessWf_no_mixed_pair
    (hwf _ (List.getElem_mem ha))
    (hwf _ (List.getElem_mem hb)) hloc hma

/-- Every event of a translated program,
    in bounds or not, is the translation of
    an access in the program or of the
    out-of-bounds default access. -/
theorem surfExec_lab_cases {prog : SurfProg}
    {rf mo : Nat → Nat → Prop} (i : Nat) :
    ∃ a, (surfExec prog rf mo).lab i = a.toEv ∧
      (a ∈ prog.flatten ∨ a = surfDefault) := by
  by_cases hi : i < prog.flatten.length
  · exact ⟨prog.flatten[i],
      surfExec_lab_of_lt hi,
      Or.inl (List.getElem_mem hi)⟩
  · refine ⟨surfDefault, ?_, Or.inr rfl⟩
    show (prog.flatten.getD i surfDefault).toEv =
      surfDefault.toEv
    rw [List.getD, List.getElem?_eq_none_iff.mpr
      (Nat.le_of_not_lt hi)]
    rfl

/-- The derivation itself: the translated
    graph of a well-formed surface program
    satisfies the graph-level plain-location
    discipline the guarded package assumed.
    Location 0 must be classified plain
    because out-of-bounds indices carry a
    default plain read of location 0 (the
    total-labelling artefact); every real
    event is covered by well-formedness. -/
theorem surfExec_plainLocDiscipline
    {cls : Nat → LocClass} {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    (hwf : ProgWf cls prog)
    (h0 : cls 0 = .plain) :
    rcPlainLocDiscipline (surfExec prog rf mo) := by
  intro a b hloc hma
  obtain ⟨x, hxa, hx⟩ :=
    surfExec_lab_cases (prog := prog) (rf := rf)
      (mo := mo) a
  obtain ⟨y, hyb, hy⟩ :=
    surfExec_lab_cases (prog := prog) (rf := rf)
      (mo := mo) b
  rw [hxa] at hloc hma
  rw [hyb] at hloc
  rw [hyb]
  have hloc' : surfLoc x = surfLoc y := hloc
  have hma' : surfMode x = .plain := hma
  have hxwf : AccessWf cls x := by
    rcases hx with hx | rfl
    · exact hwf x hx
    · show AccessWf cls surfDefault
      simp [AccessWf, surfDefault, surfMode,
        surfLoc, h0]
  have hywf : AccessWf cls y := by
    rcases hy with hy | rfl
    · exact hwf y hy
    · show AccessWf cls surfDefault
      simp [AccessWf, surfDefault, surfMode,
        surfLoc, h0]
  exact accessWf_no_mixed_pair hxwf hywf
    hloc' hma'

/-- No RMW event anywhere in a translated
    program whose accesses are RMW-free,
    default events included. -/
theorem surfExec_no_rmw {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    (h : ∀ a ∈ prog.flatten,
      surfKind a ≠ .rmw) :
    ∀ e, ((surfExec prog rf mo).lab e).kind ≠
      .rmw := by
  intro e
  obtain ⟨x, hx, hmem⟩ :=
    surfExec_lab_cases (prog := prog) (rf := rf)
      (mo := mo) e
  rw [hx]
  show surfKind x ≠ .rmw
  rcases hmem with hmem | rfl
  · exact h x hmem
  · simp [surfDefault, surfKind]

/-- The guarded package for a well-formed
    surface program, with the plain-location
    discipline derived from the surface
    classification instead of assumed on the
    graph.  Consistency, race-freedom and po
    totality remain hypotheses (see the
    section note on po totality and default
    events); no-RMW is derived from the
    program's accesses. -/
theorem surfProg_guarded_package
    {cls : Nat → LocClass} {prog : SurfProg}
    {rf mo : Nat → Nat → Prop}
    (hwf : ProgWf cls prog)
    (h0 : cls 0 = .plain)
    (hnormw : ∀ a ∈ prog.flatten,
      surfKind a ≠ .rmw)
    (hG : RCConsistent (surfExec prog rf mo))
    (hdrf : rcRaceFree (surfExec prog rf mo))
    (hpo : ∀ a b, a ≠ b →
      ((surfExec prog rf mo).lab a).tid =
        ((surfExec prog rf mo).lab b).tid →
      (surfExec prog rf mo).po a b ∨
        (surfExec prog rf mo).po b a) :
    (∀ {a b : Nat},
      ((surfExec prog rf mo).lab a).mode =
        .plain →
      ((surfExec prog rf mo).lab b).mode =
        .plain →
      rcEco (surfExec prog rf mo) a b →
      rcHb (surfExec prog rf mo) a b) ∧
    (∀ a, ¬ rcPlainScOrder (surfExec prog rf mo)
      a a) ∧
    (∀ {a b : Nat},
      rcPlainScOrder (surfExec prog rf mo) a b →
      rcScFullOrder (surfExec prog rf mo) a b) ∧
    (∀ {a b : Nat},
      rcConflict (surfExec prog rf mo) a b →
      ((surfExec prog rf mo).lab a).tid ≠
        ((surfExec prog rf mo).lab b).tid →
      ((surfExec prog rf mo).lab a).mode =
        .plain →
      ((surfExec prog rf mo).lab b).mode =
        .plain →
      rcHb (surfExec prog rf mo) a b ∨
        rcHb (surfExec prog rf mo) b a) :=
  rcMixed_guarded_package hG hdrf
    (surfExec_plainLocDiscipline hwf h0)
    (surfExec_no_rmw hnormw) hpo

/-- Statement well-formedness for the
    operational fragment: plain statements
    only at plain locations, acquire/release
    statements only at atomic locations,
    both branches and the repeated body
    well-formed.  This is the static shape
    semantic analysis would check. -/
def OpStmtWf (cls : Nat → LocClass) :
    OpStmt → Prop
  | .skip => True
  | .assign _ _ => True
  | .plainWrite loc _ => cls loc = .plain
  | .plainRead loc _ => cls loc = .plain
  | .acquireRead loc _ => cls loc = .atomic
  | .releaseWrite loc _ => cls loc = .atomic
  | .seq s1 s2 =>
      OpStmtWf cls s1 ∧ OpStmtWf cls s2
  | .ifElse _ s1 s2 =>
      OpStmtWf cls s1 ∧ OpStmtWf cls s2
  | .repeatN _ s => OpStmtWf cls s

/-- Every access a run of a well-formed
    statement emits is a well-formed access:
    generation cannot invent a mixed-mode
    access the statement did not declare. -/
theorem opRun_trace_wf {cls : Nat → LocClass}
    {tid : Nat} {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem')
    (hwf : OpStmtWf cls s) :
    ∀ a ∈ trace, AccessWf cls a := by
  induction h with
  | skip => intro a ha; simp at ha
  | assign => intro a ha; simp at ha
  | plainWrite =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [AccessWf, surfMode, surfLoc,
        iff_self]
      exact ⟨fun _ => hwf, fun _ => trivial⟩
  | plainRead =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [AccessWf, surfMode, surfLoc,
        iff_self]
      exact ⟨fun _ => hwf, fun _ => trivial⟩
  | acquireRead =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [AccessWf, surfMode, surfLoc]
      constructor
      · intro h; cases h
      · intro hc; rw [hwf] at hc; cases hc
  | releaseWrite =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [AccessWf, surfMode, surfLoc]
      constructor
      · intro h; cases h
      · intro hc; rw [hwf] at hc; cases hc
  | seq _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 hwf.1 a ha
      · exact ih2 hwf.2 a ha
  | ifThen _ _ ih => exact ih hwf.1
  | ifElseBranch _ _ ih => exact ih hwf.2
  | repeatZero => intro a ha; simp at ha
  | repeatSucc _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 hwf a ha
      · exact ih2 hwf a ha

/-- A generated trace, as a one-thread
    program, is well-formed, so its graph
    satisfies the plain-location discipline
    (with location 0 plain, for the default
    events).  The discipline is now derived
    for executions the operational semantics
    actually generates, not only for
    hand-written access lists. -/
theorem opRun_plainLocDiscipline
    {cls : Nat → LocClass} {tid : Nat}
    {s : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem')
    (hwf : OpStmtWf cls s)
    (h0 : cls 0 = .plain)
    (rf mo : Nat → Nat → Prop) :
    rcPlainLocDiscipline (surfExec [trace] rf mo) :=
  surfExec_plainLocDiscipline
    (prog := [trace]) (rf := rf) (mo := mo)
    (by
      intro a ha
      simp only [List.flatten_singleton] at ha
      exact opRun_trace_wf h hwf a ha) h0

/-- Concurrent statement well-formedness:
    base statements well-formed, fences and
    spawn/join impose no location condition
    (fences name no location), structure
    recursive. -/
def ConcStmtWf (cls : Nat → LocClass) :
    ConcStmt → Prop
  | .base s => OpStmtWf cls s
  | .fenceAcquire => True
  | .fenceRelease => True
  | .fenceAcqRel => True
  | .seq s1 s2 =>
      ConcStmtWf cls s1 ∧ ConcStmtWf cls s2
  | .ifElse _ s1 s2 =>
      ConcStmtWf cls s1 ∧ ConcStmtWf cls s2
  | .repeatN _ s => ConcStmtWf cls s
  | .spawnJoin _ s => ConcStmtWf cls s

/-- A concurrent trace entry respects the
    classification when it is a surface
    access that does; fence and spawn/join
    markers name no location and are
    vacuous here. -/
def ConcAccessWf (cls : Nat → LocClass) :
    ConcAccess → Prop
  | .surf a => AccessWf cls a
  | .fenceAcquire _ => True
  | .fenceRelease _ => True
  | .fenceAcqRel _ => True
  | .spawn _ _ => True
  | .join _ _ => True

/-- Every entry of a generated concurrent
    trace respects the classification,
    spawn/join children included: structured
    concurrency cannot smuggle a mixed-mode
    access past the discipline. -/
theorem concRun_trace_wf {cls : Nat → LocClass}
    {tid : Nat} {s : ConcStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem')
    (hwf : ConcStmtWf cls s) :
    ∀ a ∈ trace, ConcAccessWf cls a := by
  induction h with
  | base hbase =>
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      exact opRun_trace_wf hbase hwf x hx
  | fenceAcquire =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      trivial
  | fenceRelease =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      trivial
  | fenceAcqRel =>
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      trivial
  | seq _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 hwf.1 a ha
      · exact ih2 hwf.2 a ha
  | ifThen _ _ ih => exact ih hwf.1
  | ifElseBranch _ _ ih => exact ih hwf.2
  | repeatZero => intro a ha; simp at ha
  | repeatSucc _ _ ih1 ih2 =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih1 hwf a ha
      · exact ih2 hwf a ha
  | spawnJoin _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · trivial
      · rcases List.mem_append.mp ha with ha | ha
        · exact ih hwf a ha
        · simp only [List.mem_singleton] at ha
          subst ha
          trivial

/-- Surface accesses of a generated
    concurrent trace obey the no-mixed-pair
    law directly: a plain access and any
    other surface access at its location
    force the other plain. -/
theorem concRun_no_mixed_pair
    {cls : Nat → LocClass} {tid : Nat}
    {s : ConcStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem')
    (hwf : ConcStmtWf cls s)
    {a b : SurfAccess}
    (ha : ConcAccess.surf a ∈ trace)
    (hb : ConcAccess.surf b ∈ trace)
    (hloc : surfLoc a = surfLoc b)
    (hma : surfMode a = .plain) :
    surfMode b = .plain :=
  accessWf_no_mixed_pair
    (concRun_trace_wf h hwf _ ha)
    (concRun_trace_wf h hwf _ hb) hloc hma

/-- Boolean checker for access
    well-formedness, the shape a semantic
    analysis pass would run. -/
def accessWfB (cls : Nat → LocClass)
    (a : SurfAccess) : Bool :=
  decide (surfMode a = .plain) ==
    decide (cls (surfLoc a) = .plain)

/-- The checker is exact: it accepts
    precisely the well-formed accesses. -/
theorem accessWfB_iff {cls : Nat → LocClass}
    {a : SurfAccess} :
    accessWfB cls a = true ↔ AccessWf cls a := by
  by_cases hm : surfMode a = .plain <;>
    by_cases hc : cls (surfLoc a) = .plain <;>
    simp [accessWfB, AccessWf, hm, hc]

/-- Boolean checker for a whole program:
    every access in every thread accepted. -/
def progWfB (cls : Nat → LocClass)
    (prog : SurfProg) : Bool :=
  prog.flatten.all (accessWfB cls)

/-- The program checker is exact. -/
theorem progWfB_iff {cls : Nat → LocClass}
    {prog : SurfProg} :
    progWfB cls prog = true ↔ ProgWf cls prog := by
  constructor
  · intro h a ha
    have hall : ∀ x ∈ prog.flatten,
        accessWfB cls x = true :=
      List.all_eq_true.mp h
    exact accessWfB_iff.mp (hall a ha)
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    exact accessWfB_iff.mpr (h a ha)

/-- The data/flag classification of the
    guarded message-passing program:
    location 0 plain data, every other
    location atomic. -/
def mpCls : Nat → LocClass :=
  fun l => if l = 0 then .plain else .atomic

/-- The guarded message-passing surface
    program is well-formed under the
    data/flag classification, and location 0
    is plain, so its translated graph
    satisfies the plain-location discipline
    outright — the example the guarded
    package was built for now meets the
    package's discipline hypothesis by
    derivation. -/
theorem surfMpProg_wf :
    ProgWf mpCls surfMpProg ∧
    mpCls 0 = .plain ∧
    ∀ rf mo : Nat → Nat → Prop,
      rcPlainLocDiscipline
        (surfExec surfMpProg rf mo) := by
  have hwf : ProgWf mpCls surfMpProg := by
    intro a ha
    simp [surfMpProg] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [AccessWf, surfMode, surfLoc, mpCls]
  exact ⟨hwf, rfl,
    fun rf mo =>
      surfExec_plainLocDiscipline hwf rfl⟩

/-- A mixed program: plain write and
    release write at the same location. -/
def surfMixedProg : SurfProg :=
  [[.plainWrite 0 0 1, .releaseWrite 0 0 1]]

/-- The mixed program is well-formed under
    no classification at all: location 0
    would have to be both plain and atomic.
    The discipline excludes real programs. -/
theorem surfMixedProg_not_wf
    (cls : Nat → LocClass) :
    ¬ ProgWf cls surfMixedProg := by
  intro hwf
  have h1 := hwf (.plainWrite 0 0 1) (by
    simp [surfMixedProg])
  have h2 := hwf (.releaseWrite 0 0 1) (by
    simp [surfMixedProg])
  have hplain : cls 0 = .plain := h1.mp rfl
  have hatomic : cls 0 = .atomic :=
    accessWf_atomic_loc h2 (by
      simp [surfMode])
  rw [hplain] at hatomic
  cases hatomic

/-- And its translated graph really
    violates the plain-location discipline,
    at events 0 and 1, whatever candidate
    `rf`/`mo` are chosen: the hypothesis the
    guarded package needed was not vacuous. -/
theorem surfMixedProg_violates
    {rf mo : Nat → Nat → Prop} :
    ¬ rcPlainLocDiscipline
      (surfExec surfMixedProg rf mo) := by
  intro hdisc
  have h := hdisc 0 1 rfl rfl
  cases h

/-- Classification is determined by any
    well-formed access at a location: two
    classifications both accepting one
    access agree at its location.  A
    location's kind cannot be declared two
    ways once an access pins it. -/
theorem accessWf_cls_unique
    {cls1 cls2 : Nat → LocClass}
    {a : SurfAccess}
    (h1 : AccessWf cls1 a)
    (h2 : AccessWf cls2 a) :
    cls1 (surfLoc a) = cls2 (surfLoc a) := by
  by_cases hm : surfMode a = .plain
  · rw [h1.mp hm, h2.mp hm]
  · rw [accessWf_atomic_loc h1 hm,
      accessWf_atomic_loc h2 hm]

/- ── Full-surface lowering core ──
   The compiler-composition section above composes
   passes over the `SExpr` arithmetic fragment
   only: its behaviours are single integer values,
   and no pass there lowers a statement, an access
   or a control-flow construct.  This section
   widens the composition story to the surface
   statement layer the operational and concurrent
   sections built — `OpStmt` (assign, plain and
   acquire reads, plain and release writes,
   sequencing, value-dependent if/else, bounded
   `repeatN`) and `ConcStmt` over it (acquire,
   release and acq-rel fences, structured
   spawn/join) — by defining a lowering of that
   whole surface fragment into a lowered core
   form and proving the lowering preserves
   semantics in both directions.

   Primary sources for the shape.  Xavier Leroy,
   "Formal verification of a realistic compiler",
   Communications of the ACM 52(7), 2009 (and
   "CompCert — A Formally Verified Optimizing
   Compiler", ERTS 2016): a compiler is a
   composition of passes between intermediate
   languages, each pass proved to preserve
   semantics by a simulation between source and
   target states, and the composed theorem is
   behaviour refinement — every observable
   behaviour of the target is a behaviour of the
   source.  The two simulation directions below
   (forward: every surface run is a core run with
   the same observable trace and final memory;
   backward: every core run of a lowered program
   is a surface run, so lowering introduces no
   new behaviour) are that discipline at the
   statement layer, in the big-step form the
   operational section already uses.  Amir
   Pnueli, Michael Siegel & Eli Singerman,
   "Translation validation", TACAS 1998, LNCS
   1384: correctness of a translation is a
   refinement relation between source and target
   models, established by a simulation relation
   between their states — here the relation is
   register agreement outside one reserved
   scratch register.  Cormac Flanagan, Amr
   Sabry, Bruce F. Duba & Matthias Felleisen,
   "The essence of compiling with continuations",
   PLDI 1993, for A-normal form: non-trivial
   computation is named into a variable before
   use, so consumers only ever see atoms.  The
   core form below is that idea at statement
   level: a store or a branch never evaluates an
   expression — lowering first moves the
   expression's value into the scratch register,
   and the store/branch reads only that register.
   The rules and proofs are written in this
   file's own style; no code is taken from those
   works.

   Model.  `lowerOp tmp` / `lowerConc tmp` lower
   a surface statement to `CoreStmt`: `nop`,
   `mov` (register assignment from an
   expression), `load`/`store` with the access
   mode as a typed field (a load mode is plain
   or acquire, a store mode plain or release, a
   fence mode acquire, release or acq-rel — the
   surface discipline is in the core syntax, so
   no relaxed or SC access can even be written),
   `fence`, `block` (a flat list of core
   statements: sequencing lowers to a block, and
   bounded `repeatN n s` lowers by unrolling to
   a block of `n` copies of the lowered body),
   `branch` on a register, and `spawnJoin`.
   Writes and branches evaluate their expression
   into the reserved scratch register `tmp`
   first (the A-normal step); the simulation
   therefore relates surface and core register
   files by agreement at every register except
   `tmp`, and is stated for surface programs
   that never read `tmp` (`OpNoTmp`/`ConcNoTmp`:
   no expression mentions register `tmp`;
   writing it is allowed).  That is the usual
   reserved-register discipline: `tmp` is the
   compiler's, not the program's.  `CoreRun` is
   the big-step semantics of the core form,
   emitting `CoreAccess` entries; `coreToConc`
   maps each core access back to the concurrent
   trace entry it stands for, preserving thread,
   location, value, kind and mode.

   What is proved: forward and backward
   simulation for both layers — every surface
   run lowers to a core run whose mapped trace
   is exactly the surface trace, with the same
   final memory and final registers agreeing
   outside `tmp`, and every core run of a
   lowered program comes from a surface run
   with the same trace and final memory, so
   lowering adds no observable behaviour and
   removes none (`lowerConc_trace_iff` is the
   behaviour-preservation statement: same
   traces, same final memory).  Control-flow
   shape is preserved by construction and
   stated: sequencing becomes a block, if/else
   becomes a scratch move plus a register
   branch on the same two lowered branches,
   `repeatN n` becomes a block of exactly `n`
   copies, fences keep their mode, spawn/join
   keeps parent/child structure.  Mode,
   location, value and thread of every load,
   store and fence survive `coreToConc`, and no
   core access is relaxed or SC.  The mapped
   lowered trace feeds `concExec` to the very
   same candidate graph as the surface trace.

   Honest scope.  This is lowering of the
   modelled surface fragment, not of the whole
   language: there is still no parser and no
   semantic analysis, so nothing here shows the
   real compiler's front end produces this
   statement shape, assigns the reserved
   register, or enforces `ConcNoTmp` on real
   programs; aggregates, calls, locks, RMW
   statements and unbounded loops are absent
   from the surface fragment itself.  The core
   form is a statement-level IR, not machine
   code: the real optimization pipeline,
   register allocation beyond the one reserved
   scratch, assembling and linking are not
   modelled, and the arithmetic-fragment
   backends above are not yet composed with
   this lowering into one pipeline theorem.
   Interleaving is still absent — spawn/join is
   the structured form of the concurrent
   section, with the child run to completion
   before the join, so no scheduling or
   data-race behaviour is added or removed by
   lowering beyond what that model already
   says.  No whole-language or Rust-level claim
   is made; the limitations section stays. -/

/-- Load modes of the core form: plain or
    acquire.  The surface discipline is in the
    syntax — a release or SC load cannot be
    written. -/
inductive LoadMode where
  | plain | acquire
  deriving DecidableEq, Repr

/-- Store modes of the core form: plain or
    release. -/
inductive StoreMode where
  | plain | release
  deriving DecidableEq, Repr

/-- Fence modes of the core form: acquire,
    release or acq-rel.  There is no plain or
    SC fence. -/
inductive FenceMode where
  | acquire | release | acqRel
  deriving DecidableEq, Repr

def LoadMode.toRC : LoadMode → RCMode
  | .plain => .plain
  | .acquire => .acquire

def StoreMode.toRC : StoreMode → RCMode
  | .plain => .plain
  | .release => .release

def FenceMode.toRC : FenceMode → RCMode
  | .acquire => .acquire
  | .release => .release
  | .acqRel => .acqRel

/-- No core mode is relaxed or SC, in any of
    the three mode types. -/
theorem coreMode_not_relaxed_sc :
    (∀ m : LoadMode, m.toRC ≠ .relaxed ∧
      m.toRC ≠ .sc) ∧
    (∀ m : StoreMode, m.toRC ≠ .relaxed ∧
      m.toRC ≠ .sc) ∧
    (∀ m : FenceMode, m.toRC ≠ .relaxed ∧
      m.toRC ≠ .sc) := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩ <;>
    cases m <;> simp [LoadMode.toRC, StoreMode.toRC,
      FenceMode.toRC]

/-- One entry of a core trace: a load, store or
    fence with its mode explicit, or a
    spawn/join marker. -/
inductive CoreAccess where
  | load (m : LoadMode) (tid loc val : Nat)
  | store (m : StoreMode) (tid loc val : Nat)
  | fence (m : FenceMode) (tid : Nat)
  | spawn (parent child : Nat)
  | join (parent child : Nat)
  deriving DecidableEq, Repr

/-- The concurrent trace entry a core access
    stands for.  Total and exact: every core
    access is a surface access, a fence marker
    or a spawn/join marker, with thread,
    location, value and mode carried across. -/
def coreToConc : CoreAccess → ConcAccess
  | .load .plain t l v => .surf (.plainRead t l v)
  | .load .acquire t l v =>
      .surf (.acquireRead t l v)
  | .store .plain t l v =>
      .surf (.plainWrite t l v)
  | .store .release t l v =>
      .surf (.releaseWrite t l v)
  | .fence .acquire t => .fenceAcquire t
  | .fence .release t => .fenceRelease t
  | .fence .acqRel t => .fenceAcqRel t
  | .spawn p c => .spawn p c
  | .join p c => .join p c

/-- A core load maps to a surface read with the
    same thread, location, value and mode. -/
theorem coreToConc_load_fields (m : LoadMode)
    (t l v : Nat) :
    ∃ a, coreToConc (.load m t l v) = .surf a ∧
      surfTid a = t ∧ surfLoc a = l ∧
      surfVal a = v ∧ surfMode a = m.toRC ∧
      surfKind a = .read := by
  cases m <;>
    simp [coreToConc, surfTid, surfLoc, surfVal,
      surfMode, surfKind, LoadMode.toRC]

/-- A core store maps to a surface write with
    the same thread, location, value and
    mode. -/
theorem coreToConc_store_fields (m : StoreMode)
    (t l v : Nat) :
    ∃ a, coreToConc (.store m t l v) = .surf a ∧
      surfTid a = t ∧ surfLoc a = l ∧
      surfVal a = v ∧ surfMode a = m.toRC ∧
      surfKind a = .write := by
  cases m <;>
    simp [coreToConc, surfTid, surfLoc, surfVal,
      surfMode, surfKind, StoreMode.toRC]

/-- A core fence maps to a fence marker whose
    graph event is a fence with the same mode
    on the same thread. -/
theorem coreToConc_fence_fields (m : FenceMode)
    (t : Nat) :
    ∃ e, concEv (coreToConc (.fence m t)) =
        some e ∧
      e.tid = t ∧ e.kind = .fence ∧
      e.mode = m.toRC := by
  cases m <;>
    simp [coreToConc, concEv, FenceMode.toRC]

/-- Lowered core statements.  A store's value
    and a branch's condition come from a
    register, never from an expression — the
    A-normal step of lowering names the value
    into the scratch register first.  Sequencing
    and unrolled repetition are flat blocks. -/
inductive CoreStmt where
  | nop
  | mov (r : Nat) (e : OpExpr)
  | load (m : LoadMode) (loc r : Nat)
  | store (m : StoreMode) (loc r : Nat)
  | fence (m : FenceMode)
  | block (ss : List CoreStmt)
  | branch (r : Nat) (s1 s2 : CoreStmt)
  | spawnJoin (child : Nat) (s : CoreStmt)
  deriving Repr

/-- Big-step semantics of the core form, in
    the same form as `OpRun`/`ConcRun`: a run
    emits exactly its core trace, in order.
    A load observes an arbitrary value
    (candidate generation, as above) and loads
    it into its register; a store writes its
    register's value; a branch tests its
    register; `spawnJoin` runs the child from
    a copy of the parent's registers, preserves
    the parent's registers, and ends in the
    child's memory. -/
inductive CoreRun :
    Nat → CoreStmt → OpRegs → OpMem →
      List CoreAccess → OpRegs → OpMem → Prop where
  | nop {tid : Nat} {regs : OpRegs} {mem : OpMem} :
      CoreRun tid .nop regs mem [] regs mem
  | mov {tid r : Nat} {e : OpExpr}
      {regs : OpRegs} {mem : OpMem} :
      CoreRun tid (.mov r e) regs mem []
        (opUpdate regs r (opEval regs e)) mem
  | load {tid loc r v : Nat} {m : LoadMode}
      {regs : OpRegs} {mem : OpMem} :
      CoreRun tid (.load m loc r) regs mem
        [.load m tid loc v] (opUpdate regs r v) mem
  | store {tid loc r : Nat} {m : StoreMode}
      {regs : OpRegs} {mem : OpMem} :
      CoreRun tid (.store m loc r) regs mem
        [.store m tid loc (regs r)] regs
        (opUpdate mem loc (regs r))
  | fence {tid : Nat} {m : FenceMode}
      {regs : OpRegs} {mem : OpMem} :
      CoreRun tid (.fence m) regs mem
        [.fence m tid] regs mem
  | blockNil {tid : Nat} {regs : OpRegs}
      {mem : OpMem} :
      CoreRun tid (.block []) regs mem [] regs mem
  | blockCons {tid : Nat} {s : CoreStmt}
      {ss : List CoreStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List CoreAccess} :
      CoreRun tid s regs mem t1 regs1 mem1 →
      CoreRun tid (.block ss) regs1 mem1 t2
        regs2 mem2 →
      CoreRun tid (.block (s :: ss)) regs mem
        (t1 ++ t2) regs2 mem2
  | branchThen {tid r : Nat} {s1 s2 : CoreStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List CoreAccess} :
      regs r ≠ 0 →
      CoreRun tid s1 regs mem trace regs' mem' →
      CoreRun tid (.branch r s1 s2) regs mem
        trace regs' mem'
  | branchElse {tid r : Nat} {s1 s2 : CoreStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List CoreAccess} :
      regs r = 0 →
      CoreRun tid s2 regs mem trace regs' mem' →
      CoreRun tid (.branch r s1 s2) regs mem
        trace regs' mem'
  | spawnJoin {tid child : Nat} {s : CoreStmt}
      {regs regsChild : OpRegs}
      {mem mem' : OpMem} {t : List CoreAccess} :
      CoreRun child s regs mem t regsChild mem' →
      CoreRun tid (.spawnJoin child s) regs mem
        (.spawn tid child :: t ++ [.join tid child])
        regs mem'

/-- Lowering of the single-thread surface
    fragment.  Writes and branches move their
    expression into the scratch register `tmp`
    first; sequencing becomes a block;
    `repeatN` unrolls to a block of copies. -/
def lowerOp (tmp : Nat) : OpStmt → CoreStmt
  | .skip => .nop
  | .assign r e => .mov r e
  | .plainWrite loc e =>
      .block [.mov tmp e, .store .plain loc tmp]
  | .plainRead loc r => .load .plain loc r
  | .acquireRead loc r => .load .acquire loc r
  | .releaseWrite loc e =>
      .block [.mov tmp e, .store .release loc tmp]
  | .seq s1 s2 =>
      .block [lowerOp tmp s1, lowerOp tmp s2]
  | .ifElse e s1 s2 =>
      .block [.mov tmp e,
        .branch tmp (lowerOp tmp s1)
          (lowerOp tmp s2)]
  | .repeatN n s =>
      .block (List.replicate n (lowerOp tmp s))

/-- Lowering of the full concurrent surface
    fragment: base statements as above, fences
    keep their mode, spawn/join keeps its
    parent/child structure with the child
    lowered. -/
def lowerConc (tmp : Nat) : ConcStmt → CoreStmt
  | .base s => lowerOp tmp s
  | .fenceAcquire => .fence .acquire
  | .fenceRelease => .fence .release
  | .fenceAcqRel => .fence .acqRel
  | .seq s1 s2 =>
      .block [lowerConc tmp s1, lowerConc tmp s2]
  | .ifElse e s1 s2 =>
      .block [.mov tmp e,
        .branch tmp (lowerConc tmp s1)
          (lowerConc tmp s2)]
  | .repeatN n s =>
      .block (List.replicate n (lowerConc tmp s))
  | .spawnJoin child s =>
      .spawnJoin child (lowerConc tmp s)

/-- Control-flow shape of lowering, stated:
    sequencing is a two-statement block, if/else
    is a scratch move plus a branch on the
    scratch register over the lowered branches,
    and `repeatN n` is a block of exactly `n`
    copies of the lowered body. -/
theorem lowerOp_shape (tmp : Nat) :
    (∀ s1 s2, lowerOp tmp (.seq s1 s2) =
      .block [lowerOp tmp s1, lowerOp tmp s2]) ∧
    (∀ e s1 s2, lowerOp tmp (.ifElse e s1 s2) =
      .block [.mov tmp e,
        .branch tmp (lowerOp tmp s1)
          (lowerOp tmp s2)]) ∧
    (∀ n s, lowerOp tmp (.repeatN n s) =
      .block (List.replicate n (lowerOp tmp s)) ∧
      (List.replicate n (lowerOp tmp s)).length =
        n) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl,
    fun n s => ⟨rfl, ?_⟩⟩
  simp

/-- Control-flow shape at the concurrent layer:
    fences keep their mode and spawn/join keeps
    its child, lowered. -/
theorem lowerConc_shape (tmp : Nat) :
    lowerConc tmp .fenceAcquire =
      .fence .acquire ∧
    lowerConc tmp .fenceRelease =
      .fence .release ∧
    lowerConc tmp .fenceAcqRel =
      .fence .acqRel ∧
    (∀ child s, lowerConc tmp (.spawnJoin child s) =
      .spawnJoin child (lowerConc tmp s)) ∧
    (∀ n s, lowerConc tmp (.repeatN n s) =
      .block (List.replicate n
        (lowerConc tmp s))) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- An expression does not read the reserved
    scratch register. -/
def ExprNoTmp (tmp : Nat) : OpExpr → Prop
  | .lit _ => True
  | .reg r => r ≠ tmp
  | .add a b => ExprNoTmp tmp a ∧ ExprNoTmp tmp b
  | .eq a b => ExprNoTmp tmp a ∧ ExprNoTmp tmp b

/-- A single-thread surface statement never
    reads the scratch register in any
    expression.  Writing it (assignment or read
    target) is allowed: only reads would observe
    the compiler's scratch values. -/
def OpNoTmp (tmp : Nat) : OpStmt → Prop
  | .skip => True
  | .assign _ e => ExprNoTmp tmp e
  | .plainWrite _ e => ExprNoTmp tmp e
  | .plainRead _ _ => True
  | .acquireRead _ _ => True
  | .releaseWrite _ e => ExprNoTmp tmp e
  | .seq s1 s2 => OpNoTmp tmp s1 ∧ OpNoTmp tmp s2
  | .ifElse e s1 s2 =>
      ExprNoTmp tmp e ∧ OpNoTmp tmp s1 ∧
        OpNoTmp tmp s2
  | .repeatN _ s => OpNoTmp tmp s

/-- A concurrent surface statement never reads
    the scratch register, in base statements,
    branch conditions or spawn/join children. -/
def ConcNoTmp (tmp : Nat) : ConcStmt → Prop
  | .base s => OpNoTmp tmp s
  | .fenceAcquire => True
  | .fenceRelease => True
  | .fenceAcqRel => True
  | .seq s1 s2 =>
      ConcNoTmp tmp s1 ∧ ConcNoTmp tmp s2
  | .ifElse e s1 s2 =>
      ExprNoTmp tmp e ∧ ConcNoTmp tmp s1 ∧
        ConcNoTmp tmp s2
  | .repeatN _ s => ConcNoTmp tmp s
  | .spawnJoin _ s => ConcNoTmp tmp s

/-- The simulation relation between surface and
    core register files: agreement at every
    register except the reserved scratch. -/
def RegsAgreeExcept (tmp : Nat)
    (a b : OpRegs) : Prop :=
  ∀ x, x ≠ tmp → a x = b x

theorem regsAgreeExcept_refl (tmp : Nat)
    (a : OpRegs) : RegsAgreeExcept tmp a a :=
  fun _ _ => rfl

theorem regsAgreeExcept_trans {tmp : Nat}
    {a b c : OpRegs}
    (h1 : RegsAgreeExcept tmp a b)
    (h2 : RegsAgreeExcept tmp b c) :
    RegsAgreeExcept tmp a c :=
  fun x hx => (h1 x hx).trans (h2 x hx)

/-- Writing the scratch register preserves
    agreement outside it: the A-normal move is
    invisible to the surface program. -/
theorem regsAgreeExcept_update_tmp
    (tmp : Nat) (a : OpRegs) (v : Nat) :
    RegsAgreeExcept tmp a (opUpdate a tmp v) := by
  intro x hx
  simp [opUpdate, hx]

/-- The same update on both sides preserves
    agreement outside the scratch. -/
theorem regsAgreeExcept_update {tmp r v : Nat}
    {a b : OpRegs}
    (h : RegsAgreeExcept tmp a b) :
    RegsAgreeExcept tmp (opUpdate a r v)
      (opUpdate b r v) := by
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    simp [opUpdate]
  · simp [opUpdate, hxr, h x hx]

/-- An expression that does not read the
    scratch evaluates the same on register
    files agreeing outside it. -/
theorem opEval_eq_of_agree {tmp : Nat}
    {a b : OpRegs} {e : OpExpr}
    (hno : ExprNoTmp tmp e)
    (h : RegsAgreeExcept tmp a b) :
    opEval a e = opEval b e := by
  induction e with
  | lit n => rfl
  | reg r => exact h r hno
  | add x y ihx ihy =>
      simp [opEval, ihx hno.1, ihy hno.2]
  | eq x y ihx ihy =>
      simp [opEval, ihx hno.1, ihy hno.2]

/-- Inversion for a two-statement block: a run
    of the first, then a run of the second from
    the intermediate state, traces appended. -/
theorem coreRun_block_pair_inv {tid : Nat}
    {s1 s2 : CoreStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List CoreAccess}
    (h : CoreRun tid (.block [s1, s2]) regs mem
      trace regs' mem') :
    ∃ t1 regs1 mem1 t2,
      trace = t1 ++ t2 ∧
      CoreRun tid s1 regs mem t1 regs1 mem1 ∧
      CoreRun tid s2 regs1 mem1 t2 regs' mem' := by
  cases h with
  | blockCons h1 h2 =>
      cases h2 with
      | blockCons h2 h3 =>
          cases h3
          exact ⟨_, _, _, _, by simp, h1, h2⟩

/-- Construction direction for a two-statement
    block, traces appended. -/
theorem coreRun_block_pair {tid : Nat}
    {s1 s2 : CoreStmt}
    {regs regs1 regs' : OpRegs}
    {mem mem1 mem' : OpMem}
    {t1 t2 : List CoreAccess}
    (h1 : CoreRun tid s1 regs mem t1 regs1 mem1)
    (h2 : CoreRun tid s2 regs1 mem1 t2 regs'
      mem') :
    CoreRun tid (.block [s1, s2]) regs mem
      (t1 ++ t2) regs' mem' :=
  CoreRun.blockCons h1 (by
    simpa using CoreRun.blockCons h2
      (CoreRun.blockNil (tid := tid)
        (regs := regs') (mem := mem')))

/-- Forward simulation, single-thread layer:
    every surface run lowers to a core run with
    the same final memory, mapped trace exactly
    the surface trace, and final registers
    agreeing outside the scratch. -/
theorem lowerOp_forward {tmp tid : Nat}
    {s : OpStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem') :
    OpNoTmp tmp s → ∀ {regsC : OpRegs},
      RegsAgreeExcept tmp regs regsC →
      ∃ regsC' traceC,
        CoreRun tid (lowerOp tmp s) regsC mem
          traceC regsC' mem' ∧
        traceC.map coreToConc =
          trace.map ConcAccess.surf ∧
        RegsAgreeExcept tmp regs' regsC' := by
  induction h with
  | skip =>
      intro _ regsC hagree
      exact ⟨regsC, [], CoreRun.nop, rfl, hagree⟩
  | assign =>
      intro hno regsC hagree
      refine ⟨opUpdate regsC _ (opEval regsC _),
        [], CoreRun.mov, rfl, ?_⟩
      rw [← opEval_eq_of_agree hno hagree]
      exact regsAgreeExcept_update hagree
  | plainWrite =>
      rename_i loc e regs mem
      intro hno regsC hagree
      have hev : opEval regsC e = opEval regs e :=
        (opEval_eq_of_agree hno hagree).symm
      refine ⟨opUpdate regsC tmp (opEval regsC e),
        [.store .plain tid loc (opEval regsC e)],
        ?_, ?_, ?_⟩
      · apply coreRun_block_pair CoreRun.mov
        simpa [opUpdate, hev] using
          (CoreRun.store (tid := tid) (loc := loc)
            (r := tmp) (m := StoreMode.plain)
            (regs := opUpdate regsC tmp
              (opEval regsC e)) (mem := mem))
      · simp [coreToConc, hev]
      · exact regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
  | plainRead =>
      intro _ regsC hagree
      exact ⟨opUpdate regsC _ _, [_],
        CoreRun.load, rfl,
        regsAgreeExcept_update hagree⟩
  | acquireRead =>
      intro _ regsC hagree
      exact ⟨opUpdate regsC _ _, [_],
        CoreRun.load, rfl,
        regsAgreeExcept_update hagree⟩
  | releaseWrite =>
      rename_i loc e regs mem
      intro hno regsC hagree
      have hev : opEval regsC e = opEval regs e :=
        (opEval_eq_of_agree hno hagree).symm
      refine ⟨opUpdate regsC tmp (opEval regsC e),
        [.store .release tid loc (opEval regsC e)],
        ?_, ?_, ?_⟩
      · apply coreRun_block_pair CoreRun.mov
        simpa [opUpdate, hev] using
          (CoreRun.store (tid := tid) (loc := loc)
            (r := tmp) (m := StoreMode.release)
            (regs := opUpdate regsC tmp
              (opEval regsC e)) (mem := mem))
      · simp [coreToConc, hev]
      · exact regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
  | seq _ _ ih1 ih2 =>
      intro hno regsC hagree
      obtain ⟨regsC1, tC1, hr1, ht1, ha1⟩ :=
        ih1 hno.1 hagree
      obtain ⟨regsC2, tC2, hr2, ht2, ha2⟩ :=
        ih2 hno.2 ha1
      exact ⟨regsC2, tC1 ++ tC2,
        coreRun_block_pair hr1 hr2,
        by simp [List.map_append, ht1, ht2], ha2⟩
  | @ifThen e s1 s2 regs regs' mem mem' trace hcond _ ih =>
      intro hno regsC hagree
      have hev := opEval_eq_of_agree hno.1 hagree
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      obtain ⟨regsC', tC, hr, ht, ha⟩ :=
        ih hno.2.1 hagree1
      refine ⟨regsC', tC, ?_, ht, ha⟩
      apply coreRun_block_pair CoreRun.mov
      apply CoreRun.branchThen _ hr
      simp [opUpdate, ← hev]
      exact hcond
  | @ifElseBranch e s1 s2 regs regs' mem mem' trace hcond _ ih =>
      intro hno regsC hagree
      have hev := opEval_eq_of_agree hno.1 hagree
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      obtain ⟨regsC', tC, hr, ht, ha⟩ :=
        ih hno.2.2 hagree1
      refine ⟨regsC', tC, ?_, ht, ha⟩
      apply coreRun_block_pair CoreRun.mov
      apply CoreRun.branchElse _ hr
      simp [opUpdate, ← hev]
      exact hcond
  | repeatZero =>
      intro _ regsC hagree
      exact ⟨regsC, [], CoreRun.blockNil, rfl,
        hagree⟩
  | repeatSucc _ _ ih1 ih2 =>
      intro hno regsC hagree
      obtain ⟨regsC1, tC1, hr1, ht1, ha1⟩ :=
        ih1 hno hagree
      obtain ⟨regsC2, tC2, hr2, ht2, ha2⟩ :=
        ih2 hno ha1
      refine ⟨regsC2, tC1 ++ tC2, ?_,
        by simp [List.map_append, ht1, ht2], ha2⟩
      show CoreRun _ (.block (List.replicate (_ + 1)
        (lowerOp tmp _))) _ _ _ _ _
      rw [List.replicate_succ]
      exact CoreRun.blockCons hr1 hr2

/-- Backward simulation, single-thread layer:
    every core run of a lowered statement comes
    from a surface run with the same final
    memory and trace — lowering introduces no
    new observable behaviour. -/
theorem lowerOp_backward {tmp tid : Nat}
    (s : OpStmt) :
    OpNoTmp tmp s → ∀ {regs regsC regsC' : OpRegs}
      {mem mem' : OpMem} {traceC : List CoreAccess},
      RegsAgreeExcept tmp regs regsC →
      CoreRun tid (lowerOp tmp s) regsC mem
        traceC regsC' mem' →
      ∃ regs' trace,
        OpRun tid s regs mem trace regs' mem' ∧
        traceC.map coreToConc =
          trace.map ConcAccess.surf ∧
        RegsAgreeExcept tmp regs' regsC' := by
  induction s with
  | skip =>
      intro _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      exact ⟨regs, [], OpRun.skip, rfl, hagree⟩
  | assign r e =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      refine ⟨opUpdate regs r (opEval regs e), [],
        OpRun.assign, rfl, ?_⟩
      rw [opEval_eq_of_agree hno hagree]
      exact regsAgreeExcept_update hagree
  | plainWrite loc e =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      cases h1
      cases h2
      have hev : opEval regsC e = opEval regs e :=
        (opEval_eq_of_agree hno hagree).symm
      simp only [opUpdate, ↓reduceIte, hev]
      refine ⟨regs, [.plainWrite tid loc
        (opEval regs e)], OpRun.plainWrite, ?_,
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)⟩
      simp [htrace, coreToConc, opUpdate, hev]
  | plainRead loc r =>
      intro _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h with
      | load =>
          exact ⟨opUpdate regs r _,
            [.plainRead tid loc _], OpRun.plainRead,
            rfl, regsAgreeExcept_update hagree⟩
  | acquireRead loc r =>
      intro _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h with
      | load =>
          exact ⟨opUpdate regs r _,
            [.acquireRead tid loc _],
            OpRun.acquireRead, rfl,
            regsAgreeExcept_update hagree⟩
  | releaseWrite loc e =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      cases h1
      cases h2
      have hev : opEval regsC e = opEval regs e :=
        (opEval_eq_of_agree hno hagree).symm
      simp only [opUpdate, ↓reduceIte, hev]
      refine ⟨regs, [.releaseWrite tid loc
        (opEval regs e)], OpRun.releaseWrite, ?_,
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)⟩
      simp [htrace, coreToConc, opUpdate, hev]
  | seq s1 s2 ih1 ih2 =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      obtain ⟨regs1', trace1, hr1, ht1, ha1⟩ :=
        ih1 hno.1 hagree h1
      obtain ⟨regs2', trace2, hr2, ht2, ha2⟩ :=
        ih2 hno.2 ha1 h2
      exact ⟨regs2', trace1 ++ trace2,
        OpRun.seq hr1 hr2,
        by simp [htrace, List.map_append, ht1, ht2],
        ha2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      intro hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      cases h1
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      have htmp : opUpdate regsC tmp
          (opEval regsC e) tmp = opEval regs e := by
        simp [opUpdate,
          (opEval_eq_of_agree hno.1 hagree).symm]
      cases h2 with
      | branchThen hcond hr =>
          rw [htmp] at hcond
          obtain ⟨regs', trace, hrun, ht, ha⟩ :=
            ih1 hno.2.1 hagree1 hr
          exact ⟨regs', trace,
            OpRun.ifThen hcond hrun,
            by simp [htrace, ht], ha⟩
      | branchElse hcond hr =>
          rw [htmp] at hcond
          obtain ⟨regs', trace, hrun, ht, ha⟩ :=
            ih2 hno.2.2 hagree1 hr
          exact ⟨regs', trace,
            OpRun.ifElseBranch hcond hrun,
            by simp [htrace, ht], ha⟩
  | repeatN n s ih =>
      induction n with
      | zero =>
          intro _ regs regsC regsC' mem mem' traceC
            hagree h
          cases h
          exact ⟨regs, [], OpRun.repeatZero, rfl,
            hagree⟩
      | succ n ihn =>
          intro hno regs regsC regsC' mem mem'
            traceC hagree h
          have h' : CoreRun tid
              (.block (lowerOp tmp s ::
                List.replicate n (lowerOp tmp s)))
              regsC mem traceC regsC' mem' := by
            simpa [lowerOp, List.replicate_succ]
              using h
          cases h' with
          | blockCons h1 h2 =>
              obtain ⟨regs1, trace1, hr1, ht1, ha1⟩ :=
                ih hno hagree h1
              obtain ⟨regs2, trace2, hr2, ht2, ha2⟩ :=
                ihn hno ha1 h2
              exact ⟨regs2, trace1 ++ trace2,
                OpRun.repeatSucc hr1 hr2,
                by simp [List.map_append, ht1, ht2],
                ha2⟩

/-- Forward simulation, concurrent layer:
    fences and spawn/join included.  Every
    surface run lowers to a core run with the
    same final memory and mapped trace exactly
    the surface trace. -/
theorem lowerConc_forward {tmp tid : Nat}
    {s : ConcStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem') :
    ConcNoTmp tmp s → ∀ {regsC : OpRegs},
      RegsAgreeExcept tmp regs regsC →
      ∃ regsC' traceC,
        CoreRun tid (lowerConc tmp s) regsC mem
          traceC regsC' mem' ∧
        traceC.map coreToConc = trace ∧
        RegsAgreeExcept tmp regs' regsC' := by
  induction h with
  | base hrun =>
      intro hno regsC hagree
      obtain ⟨regsC', traceC, hr, ht, ha⟩ :=
        lowerOp_forward hrun hno hagree
      exact ⟨regsC', traceC, hr, ht, ha⟩
  | fenceAcquire =>
      intro _ regsC hagree
      exact ⟨regsC, [_], CoreRun.fence, rfl,
        hagree⟩
  | fenceRelease =>
      intro _ regsC hagree
      exact ⟨regsC, [_], CoreRun.fence, rfl,
        hagree⟩
  | fenceAcqRel =>
      intro _ regsC hagree
      exact ⟨regsC, [_], CoreRun.fence, rfl,
        hagree⟩
  | seq _ _ ih1 ih2 =>
      intro hno regsC hagree
      obtain ⟨regsC1, tC1, hr1, ht1, ha1⟩ :=
        ih1 hno.1 hagree
      obtain ⟨regsC2, tC2, hr2, ht2, ha2⟩ :=
        ih2 hno.2 ha1
      exact ⟨regsC2, tC1 ++ tC2,
        coreRun_block_pair hr1 hr2,
        by simp [List.map_append, ht1, ht2], ha2⟩
  | @ifThen tid e s1 s2 regs regs' mem mem' trace
      hcond _ ih =>
      intro hno regsC hagree
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      obtain ⟨regsC', tC, hr, ht, ha⟩ :=
        ih hno.2.1 hagree1
      refine ⟨regsC', tC, ?_, ht, ha⟩
      apply coreRun_block_pair CoreRun.mov
      apply CoreRun.branchThen _ hr
      simp [opUpdate,
        ← opEval_eq_of_agree hno.1 hagree]
      exact hcond
  | @ifElseBranch tid e s1 s2 regs regs' mem mem'
      trace hcond _ ih =>
      intro hno regsC hagree
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      obtain ⟨regsC', tC, hr, ht, ha⟩ :=
        ih hno.2.2 hagree1
      refine ⟨regsC', tC, ?_, ht, ha⟩
      apply coreRun_block_pair CoreRun.mov
      apply CoreRun.branchElse _ hr
      simp [opUpdate,
        ← opEval_eq_of_agree hno.1 hagree]
      exact hcond
  | repeatZero =>
      intro _ regsC hagree
      exact ⟨regsC, [], CoreRun.blockNil, rfl,
        hagree⟩
  | repeatSucc _ _ ih1 ih2 =>
      intro hno regsC hagree
      obtain ⟨regsC1, tC1, hr1, ht1, ha1⟩ :=
        ih1 hno hagree
      obtain ⟨regsC2, tC2, hr2, ht2, ha2⟩ :=
        ih2 hno ha1
      refine ⟨regsC2, tC1 ++ tC2, ?_,
        by simp [List.map_append, ht1, ht2], ha2⟩
      show CoreRun _ (.block (List.replicate (_ + 1)
        (lowerConc tmp _))) _ _ _ _ _
      rw [List.replicate_succ]
      exact CoreRun.blockCons hr1 hr2
  | spawnJoin _ ih =>
      intro hno regsC hagree
      obtain ⟨regsChildC, tC, hr, ht, _⟩ :=
        ih hno hagree
      refine ⟨regsC,
        .spawn _ _ :: tC ++ [.join _ _],
        CoreRun.spawnJoin hr, ?_, hagree⟩
      simp [List.map_append, coreToConc, ht]

/-- Backward simulation, concurrent layer:
    every core run of a lowered concurrent
    program comes from a surface run with the
    same final memory and trace. -/
theorem lowerConc_backward {tmp : Nat}
    (s : ConcStmt) :
    ∀ {tid : Nat}, ConcNoTmp tmp s →
      ∀ {regs regsC regsC' : OpRegs}
      {mem mem' : OpMem} {traceC : List CoreAccess},
      RegsAgreeExcept tmp regs regsC →
      CoreRun tid (lowerConc tmp s) regsC mem
        traceC regsC' mem' →
      ∃ regs' trace,
        ConcRun tid s regs mem trace regs' mem' ∧
        traceC.map coreToConc = trace ∧
        RegsAgreeExcept tmp regs' regsC' := by
  induction s with
  | base s =>
      intro tid hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨regs', trace, hrun, ht, ha⟩ :=
        lowerOp_backward s hno hagree h
      exact ⟨regs', trace.map ConcAccess.surf,
        ConcRun.base hrun, ht, ha⟩
  | fenceAcquire =>
      intro tid _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      exact ⟨regs, [.fenceAcquire tid],
        ConcRun.fenceAcquire, rfl, hagree⟩
  | fenceRelease =>
      intro tid _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      exact ⟨regs, [.fenceRelease tid],
        ConcRun.fenceRelease, rfl, hagree⟩
  | fenceAcqRel =>
      intro tid _ regs regsC regsC' mem mem' traceC
        hagree h
      cases h
      exact ⟨regs, [.fenceAcqRel tid],
        ConcRun.fenceAcqRel, rfl, hagree⟩
  | seq s1 s2 ih1 ih2 =>
      intro tid hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      obtain ⟨regs1', trace1, hr1, ht1, ha1⟩ :=
        ih1 hno.1 hagree h1
      obtain ⟨regs2', trace2, hr2, ht2, ha2⟩ :=
        ih2 hno.2 ha1 h2
      exact ⟨regs2', trace1 ++ trace2,
        ConcRun.seq hr1 hr2,
        by simp [htrace, List.map_append, ht1, ht2],
        ha2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      intro tid hno regs regsC regsC' mem mem' traceC
        hagree h
      obtain ⟨t1, regs1, mem1, t2, htrace, h1, h2⟩ :=
        coreRun_block_pair_inv h
      cases h1
      have hagree1 : RegsAgreeExcept tmp regs
          (opUpdate regsC tmp (opEval regsC e)) :=
        regsAgreeExcept_trans hagree
          (regsAgreeExcept_update_tmp tmp regsC _)
      have htmp : opUpdate regsC tmp
          (opEval regsC e) tmp = opEval regs e := by
        simp [opUpdate,
          (opEval_eq_of_agree hno.1 hagree).symm]
      cases h2 with
      | branchThen hcond hr =>
          rw [htmp] at hcond
          obtain ⟨regs', trace, hrun, ht, ha⟩ :=
            ih1 hno.2.1 hagree1 hr
          exact ⟨regs', trace,
            ConcRun.ifThen hcond hrun,
            by simp [htrace, ht], ha⟩
      | branchElse hcond hr =>
          rw [htmp] at hcond
          obtain ⟨regs', trace, hrun, ht, ha⟩ :=
            ih2 hno.2.2 hagree1 hr
          exact ⟨regs', trace,
            ConcRun.ifElseBranch hcond hrun,
            by simp [htrace, ht], ha⟩
  | repeatN n s ih =>
      induction n with
      | zero =>
          intro tid _ regs regsC regsC' mem mem' traceC
            hagree h
          cases h
          exact ⟨regs, [], ConcRun.repeatZero, rfl,
            hagree⟩
      | succ n ihn =>
          intro tid hno regs regsC regsC' mem mem'
            traceC hagree h
          have h' : CoreRun tid
              (.block (lowerConc tmp s ::
                List.replicate n (lowerConc tmp s)))
              regsC mem traceC regsC' mem' := by
            simpa [lowerConc, List.replicate_succ]
              using h
          cases h' with
          | blockCons h1 h2 =>
              obtain ⟨regs1, trace1, hr1, ht1, ha1⟩ :=
                ih hno hagree h1
              obtain ⟨regs2, trace2, hr2, ht2, ha2⟩ :=
                ihn hno ha1 h2
              exact ⟨regs2, trace1 ++ trace2,
                ConcRun.repeatSucc hr1 hr2,
                by simp [List.map_append, ht1, ht2],
                ha2⟩
  | spawnJoin child s ih =>
      intro tid hno regs regsC regsC' mem mem' traceC
        hagree h
      cases h with
      | spawnJoin hr =>
          obtain ⟨regsChild, trace, hrun, ht, _⟩ :=
            ih hno hagree hr
          refine ⟨regs,
            .spawn tid child :: trace ++
              [.join tid child],
            ConcRun.spawnJoin hrun, ?_, hagree⟩
          simp [List.map_append, coreToConc, ht]

/-- Behaviour preservation of lowering, the
    CompCert-style statement for this fragment:
    from the same initial registers and memory,
    a surface program has a run with a given
    trace and final memory exactly when its
    lowering has a core run whose mapped trace
    is that trace and whose final memory is the
    same.  Lowering adds no observable
    behaviour and removes none. -/
theorem lowerConc_trace_iff {tmp tid : Nat}
    {s : ConcStmt} (hno : ConcNoTmp tmp s)
    {regs : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess} :
    (∃ regs', ConcRun tid s regs mem trace
      regs' mem') ↔
    (∃ regsC' traceC,
      CoreRun tid (lowerConc tmp s) regs mem
        traceC regsC' mem' ∧
      traceC.map coreToConc = trace) := by
  constructor
  · rintro ⟨regs', hrun⟩
    obtain ⟨regsC', traceC, hr, ht, _⟩ :=
      lowerConc_forward hrun hno
        (regsAgreeExcept_refl tmp regs)
    exact ⟨regsC', traceC, hr, ht⟩
  · rintro ⟨regsC', traceC, hr, ht⟩
    obtain ⟨regs', trace', hrun, ht', _⟩ :=
      lowerConc_backward s hno
        (regsAgreeExcept_refl tmp regs) hr
    rw [ht] at ht'
    exact ⟨regs', ht' ▸ hrun⟩

/-- Every access of a lowered run maps to a
    surface entry of the same thread: thread
    identity is preserved access by access, not
    just trace by trace.  (Spawn/join markers
    map to markers of the parent thread.) -/
theorem coreToConc_tid (a : CoreAccess) :
    concTid (coreToConc a) =
      match a with
      | .load _ t _ _ => t
      | .store _ t _ _ => t
      | .fence _ t => t
      | .spawn p _ => p
      | .join p _ => p := by
  cases a with
  | load m t l v =>
      cases m <;> simp [coreToConc, concTid, surfTid]
  | store m t l v =>
      cases m <;> simp [coreToConc, concTid, surfTid]
  | fence m t =>
      cases m <;> simp [coreToConc, concTid]
  | spawn p c => rfl
  | join p c => rfl

/-- A concrete lowered program: plain write,
    release fence, then spawn a child that
    acquire-reads the location, joined before
    continuing.  Its lowering (scratch register
    9, which the program never reads) has a core
    run whose mapped trace is exactly the
    surface trace — write, fence, spawn, child
    acquire read, join, modes and threads
    intact. -/
theorem lowerConc_example :
    ∃ regsC' traceC mem',
      CoreRun 0
        (lowerConc 9
          (.seq (.base (.plainWrite 0 (.lit 1)))
            (.seq .fenceRelease
              (.spawnJoin 1
                (.base (.acquireRead 0 0))))))
        (fun _ => 0) (fun _ => 0) traceC regsC'
        mem' ∧
      traceC.map coreToConc =
        [.surf (.plainWrite 0 0 1), .fenceRelease 0,
          .spawn 0 1, .surf (.acquireRead 1 0 1),
          .join 0 1] ∧
      mem' 0 = 1 := by
  have hrun : ConcRun 0
      (.seq (.base (.plainWrite 0 (.lit 1)))
        (.seq .fenceRelease
          (.spawnJoin 1
            (.base (.acquireRead 0 0)))))
      (fun _ => 0) (fun _ => 0)
      [.surf (.plainWrite 0 0 1), .fenceRelease 0,
        .spawn 0 1, .surf (.acquireRead 1 0 1),
        .join 0 1]
      (fun _ => 0) (opUpdate (fun _ => 0) 0 1) := by
    apply ConcRun.seq
      (t1 := [.surf (.plainWrite 0 0 1)])
      (t2 := [.fenceRelease 0, .spawn 0 1,
        .surf (.acquireRead 1 0 1), .join 0 1])
    · simpa [opEval] using
        (ConcRun.base (OpRun.plainWrite
          (tid := 0) (loc := 0) (e := .lit 1)
          (regs := fun _ => 0) (mem := fun _ => 0)))
    · apply ConcRun.seq
        (t1 := [.fenceRelease 0])
        (t2 := [.spawn 0 1,
          .surf (.acquireRead 1 0 1), .join 0 1])
        ConcRun.fenceRelease
      apply ConcRun.spawnJoin
        (t := [.surf (.acquireRead 1 0 1)])
      simpa [opEval] using
        (ConcRun.base (OpRun.acquireRead
          (tid := 1) (loc := 0) (r := 0) (v := 1)
          (regs := fun _ => 0)
          (mem := opUpdate (fun _ => 0) 0 1)))
  have hno : ConcNoTmp 9
      (.seq (.base (.plainWrite 0 (.lit 1)))
        (.seq .fenceRelease
          (.spawnJoin 1
            (.base (.acquireRead 0 0))))) := by
    simp [ConcNoTmp, OpNoTmp, ExprNoTmp]
  obtain ⟨regsC', traceC, hr, ht, _⟩ :=
    lowerConc_forward hrun hno
      (regsAgreeExcept_refl 9 _)
  exact ⟨regsC', traceC, _, hr, ht,
    opUpdate_self _ _ _⟩

/-- The mapped trace of a lowered run feeds the
    candidate-graph translation to exactly the
    graph of the surface trace: lowering does
    not change the execution graph consistency
    judges, for any candidate `rf`/`mo`. -/
theorem lowerConc_concExec {tmp tid : Nat}
    {s : ConcStmt} (hno : ConcNoTmp tmp s)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List ConcAccess}
    (h : ConcRun tid s regs mem trace regs' mem')
    (rf mo : Nat → Nat → Prop) :
    ∃ regsC' traceC,
      CoreRun tid (lowerConc tmp s) regs mem
        traceC regsC' mem' ∧
      concExec (traceC.map coreToConc) rf mo =
        concExec trace rf mo := by
  obtain ⟨regsC', traceC, hr, ht, _⟩ :=
    lowerConc_forward h hno
      (regsAgreeExcept_refl tmp regs)
  exact ⟨regsC', traceC, hr, by rw [ht]⟩


end XPhageCore
