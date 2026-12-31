/- XPhage formal core — AnalyserSendSync: the
   Send/Sync capture judgement (XP3015/XP3016/
   XP3019) and the `thread_share` class.
   New layer module; imports the analyser lambda
   layer (capture regions) above it. -/

import XPhageCore.AnalyserLambda

namespace XPhageCore

/- ── Analyser Send/Sync: capture judgement ──────────

   Research grounding (ideas in XPhage's own form, no
   code copied): the Rust Reference, "Concurrency"
   (Send and Sync are auto traits tracking which
   types can be safely used across thread
   boundaries; a type composed entirely of
   Send/Sync types is Send/Sync, and `T: Sync`
   exactly when `&T: Send`) and the Rustonomicon,
   "Send and Sync" (raw pointers are neither,
   because they have no safety guards; unsynchronized
   shared mutable state is what the traits exclude)
   — the two-bit structural summary `sendSync`
   already mechanized in the Ownership layer, and
   the judgement order below: a value that is not
   Send never reaches the Sync question.  Clebsch,
   Drossopoulou, Blessing & McNeil, "Deny
   Capabilities for Safe, Fast Actors", AGERE 2015 —
   only sendable references (unique `iso`, deeply
   immutable `val`, identity-only `tag`) cross an
   actor boundary, because the capability denies
   the aliases that would race; here a snapshot
   capture is the sendable path, an immutable
   global the shareable path, and a `ref`/`mut_ref`
   alias into parent storage is denied outright,
   whatever its summary, because a detached child
   may outlive the borrowed frame.  Smith, "Notes
   on structured concurrency, or: Go statement
   considered harmful", 2018 — a spawned child's
   lifetime is the scope question; XPhage's spawn
   sites split into one child receiving a snapshot
   (Send suffices) and a work closure invoked
   concurrently from several tasks (its captures
   must also be Sync and unmutated), which is the
   `shared` flag in the spawn table below.  Pnueli,
   Siegel & Singerman, TACAS 1998, grounds the
   linkage table below, as in the join, loan,
   placeholder, scope, summary and lambda layers.

   Why this gap, and why it is honestly provable:
   the lambda layer left the Send/Sync capture
   checks (XP3016/XP3019) and the `thread_share`
   class unmechanized, because they read the
   capture vocabulary that layer built.  Reading
   `check_echo_ffi_safety` in `capsule.cpp`, the
   judgement is a pure decision over resolved
   inputs.  A two-bit summary is derived per type:
   qualifiers, closure, raw-pointer and `flux`
   leaves are decided directly, and every aggregate
   shape — forge fields and enum payloads with
   generic arguments substituted, tuple and array
   elements, collection and unknown-generic
   arguments — combines its parts by conjunction;
   an unknown, `auto`, opaque or generic-parameter
   type is a trusted leaf, and a recursive type
   revisiting itself is trusted coinductively.
   Each identifier a child body uses is then
   classified by resolution: a local is the child's
   own, an enclosing binding is a capture judged by
   `judge_capture`, a mutable global is XP3015, a
   typed global that is not Sync is XP3019, and
   anything else is not judged.  `judge_capture`
   decides in a fixed order — a literal closure is
   judged by its own captures in shared mode, a
   `ref`/`mut_ref` alias, a raw pointer or a
   non-Send type is XP3016, a Send-but-not-Sync
   type is XP3019, and a capture the concurrently
   invoked work closure mutates is XP3019 even
   when its type is Sync — and the shared-closure
   walk judges each captured name once.  The Echo
   result type crossing back and a generic spawn
   parameter's concrete argument are judged by the
   same summary without the alias ban when the
   argument is not an identifier.  Beside it,
   `thread_share` is a three-point class
   (0 no sharing, 1 snapshot-captured, 2 touches
   global storage) joined by maximum over the
   body's escape, capture and mutation actions,
   with a callee's class propagating exactly when
   a parameter, `self` or global source escapes
   into it.  Those decisions are what this layer
   mechanizes.

   What this layer adds: the verdict vocabulary
   (`SSVerdict`, `ssCode`) and the parts conjunction
   (`summarizeParts`) agreeing with the Ownership
   layer's pair summary; the capture judgement
   (`judgeCaptureSS`) with its exact verdict
   conditions and check order, and the crossing
   judgement (`judgeCrossingSS`) for results and
   generic arguments, with the exact relation
   between the two; the mutation scan
   (`mutatesNameSS`) behind the shared-capture
   rule, with shadowing exact; the shared-closure
   walk (`judgeSharedSS`, each name judged once)
   and the child-body identifier classification
   (`classifyUseSS`, `walkCodesSS`, duplicates
   preserved) with the diagnostic de-duplication
   (`dedupDiagsSS`) that reconciles the two; the
   spawn-site table (`spawnSiteSS`: work-closure
   argument index and shared flag per callee); the
   generic bound judgement; and the `thread_share`
   lattice (`ShareClass`, `joinShare`, `foldShare`)
   with its exact class conditions and the
   auto-capsule gate reading it.

   Headline facts, proved for every fragment input:
   an aggregate is Send (Sync) exactly when every
   part is, a raw-pointer or `flux` part poisons
   both bits, and a closure part costs exactly
   Sync.  A capture is XP3016 exactly when it is a
   top-level alias, contains a raw pointer, or is
   not Send — a `ref` to a Sync referent is still
   XP3016, and XP3016 is decided before XP3019 —
   XP3019 exactly when it is Send, not an alias,
   and either not Sync or mutated by a shared work
   closure, and accepted exactly otherwise; a
   snapshot mutated by one child is accepted, the
   same capture mutated by a shared closure is
   not.  A name is mutated exactly when a mutating
   action on it precedes any declaration shadowing
   it.  The shared walk emits each name at most
   once and is silent exactly when every capture
   is accepted and no mutable global is touched,
   while the child walk preserves duplicate uses
   and the diagnostic layer de-duplicates identical
   faults.  The spawn table's shared sites are
   exactly `task_map_int` and
   `http_server_serve_concurrent`.  `thread_share`
   is the maximum of its actions: class 2 exactly
   when some action touches global storage, class
   0 exactly when none shares, and the auto-capsule
   gate `thread_share < 2` holds exactly when no
   action is global.

   Honest scope: type-string parsing, generic
   substitution into fields, the coinductive
   visiting set and memo, binding and global
   resolution, type inference for bindings, which
   closure a binding visibly holds, and which
   pulses and methods a child follows into are
   inputs from the C++ front half, as symbol
   resolution was the lambda layer's input; the
   substituted parts list and the resolved use
   kind are where those inputs enter.  Two gaps
   are pinned as they stand in the linkage table:
   an enum variant payload does not reach the
   summary (a raw-pointer or closure payload is
   accepted into a child), where the same field
   in a forge is judged; and a closure forwarded
   through a parameter is a trusted boundary, so a
   mutating closure supplied there is accepted.
   `thread_share` raises no diagnostic and is not
   printed, so it is pinned by its theorems here,
   not by the differential; the differential pins
   the judgement it sits beside.  Closure type
   inference, `stores_params_into` region targets,
   place-suffix construction, declaration
   collection, module/realm paths and
   method/field/type resolution remain
   unmechanized.  The linkage is a corpus
   differential over generated shapes, not a
   refinement proof over all programs.  Not a
   whole-language or Rust-level claim; the
   limitations section stays. -/

/-- The judgement verdicts of the Echo/task safety
    pass: accepted, XP3015 (mutable global touched
    by a child), XP3016 (non-Send or alias capture),
    XP3019 (non-Sync sharing). -/
inductive SSVerdict where
  | ok
  | globalRace
  | notSend
  | notSync
  deriving DecidableEq, Repr

/-- The diagnostic code of a verdict; `ok` emits
    nothing, coded 0 here so tables stay numeric. -/
def ssCode : SSVerdict → Nat
  | .ok => 0
  | .globalRace => 3015
  | .notSend => 3016
  | .notSync => 3019

theorem ssCode_injective_on_errors
    {a b : SSVerdict} (ha : a ≠ .ok) (hb : b ≠ .ok)
    (h : ssCode a = ssCode b) : a = b := by
  cases a <;> cases b <;> simp_all [ssCode]

/- ── The parts conjunction ──────────────────────────
   Every aggregate shape the C++ summary recurses
   over — forge fields, enum payloads, tuple and
   array elements, generic arguments, with generic
   substitution already applied by the front half —
   combines by conjunction over its parts.  The
   Ownership layer's `pair` is the two-part case. -/

/-- Combine part summaries by conjunction, starting
    from the trusted leaf `(true, true)`: an empty
    aggregate (a fieldless forge) crosses freely. -/
def summarizeParts : List SType → Bool × Bool
  | [] => (true, true)
  | t :: rest =>
      ((sendSync t).1 && (summarizeParts rest).1,
       (sendSync t).2 && (summarizeParts rest).2)

theorem summarizeParts_nil :
    summarizeParts [] = (true, true) := rfl

theorem summarizeParts_singleton (t : SType) :
    summarizeParts [t] = sendSync t := by
  cases h : sendSync t <;> simp [summarizeParts, h]

/-- The parts conjunction agrees with the pair
    summary on two parts: one algebra, two shapes. -/
theorem summarizeParts_pair (a b : SType) :
    summarizeParts [a, b] = sendSync (.pair a b) := by
  cases ha : sendSync a <;> cases hb : sendSync b <;>
    simp [summarizeParts, sendSync, ha, hb]

/-- An aggregate is Send exactly when every part
    is Send. -/
theorem summarizeParts_fst_iff {parts : List SType} :
    (summarizeParts parts).1 = true ↔
    ∀ t ∈ parts, isSend t = true := by
  induction parts with
  | nil => simp [summarizeParts]
  | cons t rest ih =>
      simp only [summarizeParts, List.mem_cons,
        Bool.and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩ x (rfl | hx)
        · exact h1
        · exact ih.mp h2 x hx
      · intro h
        exact ⟨h t (Or.inl rfl),
          ih.mpr (fun x hx => h x (Or.inr hx))⟩

/-- An aggregate is Sync exactly when every part
    is Sync. -/
theorem summarizeParts_snd_iff {parts : List SType} :
    (summarizeParts parts).2 = true ↔
    ∀ t ∈ parts, isSync t = true := by
  induction parts with
  | nil => simp [summarizeParts]
  | cons t rest ih =>
      simp only [summarizeParts, List.mem_cons,
        Bool.and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩ x (rfl | hx)
        · exact h1
        · exact ih.mp h2 x hx
      · intro h
        exact ⟨h t (Or.inl rfl),
          ih.mpr (fun x hx => h x (Or.inr hx))⟩

/-- Splitting an aggregate's parts splits the
    conjunction: field order and grouping are
    irrelevant to the summary. -/
theorem summarizeParts_append (a b : List SType) :
    summarizeParts (a ++ b) =
    ((summarizeParts a).1 && (summarizeParts b).1,
     (summarizeParts a).2 && (summarizeParts b).2) := by
  induction a with
  | nil => simp [summarizeParts]
  | cons t rest ih =>
      simp only [List.cons_append, summarizeParts, ih]
      cases sendSync t <;> cases summarizeParts rest <;>
        cases summarizeParts b <;> simp [Bool.and_assoc]

/-- A raw-pointer part poisons both bits of the
    aggregate, wherever it sits. -/
theorem summarizeParts_raw_mem {parts : List SType}
    {t : SType} (ht : t ∈ parts)
    (h : containsRaw t = true) :
    summarizeParts parts = (false, false) := by
  have hp := containsRaw_poisons h
  have h1 : (summarizeParts parts).1 = false := by
    cases h' : (summarizeParts parts).1 with
    | false => rfl
    | true =>
        have hall := summarizeParts_fst_iff.mp h'
        rw [hall t ht] at hp
        exact Bool.noConfusion hp.1
  have h2 : (summarizeParts parts).2 = false := by
    cases h' : (summarizeParts parts).2 with
    | false => rfl
    | true =>
        have hall := summarizeParts_snd_iff.mp h'
        rw [hall t ht] at hp
        exact Bool.noConfusion hp.2
  cases h' : summarizeParts parts with
  | mk x y =>
      rw [h'] at h1 h2
      simp only [Prod.fst, Prod.snd] at h1 h2
      rw [h1, h2]
theorem summarizeParts_flux_mem {parts : List SType}
    {t : SType} (ht : t ∈ parts)
    (h : containsFlux t = true) :
    summarizeParts parts = (false, false) := by
  have hp := containsFlux_poisons h
  have h1 : (summarizeParts parts).1 = false := by
    cases h' : (summarizeParts parts).1 with
    | false => rfl
    | true =>
        have hall := summarizeParts_fst_iff.mp h'
        rw [hall t ht] at hp
        exact Bool.noConfusion hp.1
  have h2 : (summarizeParts parts).2 = false := by
    cases h' : (summarizeParts parts).2 with
    | false => rfl
    | true =>
        have hall := summarizeParts_snd_iff.mp h'
        rw [hall t ht] at hp
        exact Bool.noConfusion hp.2
  cases h' : summarizeParts parts with
  | mk x y =>
      rw [h'] at h1 h2
      simp only [Prod.fst, Prod.snd] at h1 h2
      rw [h1, h2]
theorem summarizeParts_closure_cons
    (parts : List SType) :
    summarizeParts (.closure :: parts) =
    ((summarizeParts parts).1, false) := by
  simp [summarizeParts, sendSync]

/-- Removing parts can only help: a sub-aggregate
    of a Send aggregate is Send, and likewise
    Sync.  (Generic substitution is the dual move:
    the substituted part decides.) -/
theorem summarizeParts_subset_fst
    {small big : List SType}
    (hsub : ∀ t ∈ small, t ∈ big)
    (h : (summarizeParts big).1 = true) :
    (summarizeParts small).1 = true :=
  summarizeParts_fst_iff.mpr
    (fun t ht => summarizeParts_fst_iff.mp h t
      (hsub t ht))

theorem summarizeParts_subset_snd
    {small big : List SType}
    (hsub : ∀ t ∈ small, t ∈ big)
    (h : (summarizeParts big).2 = true) :
    (summarizeParts small).2 = true :=
  summarizeParts_snd_iff.mpr
    (fun t ht => summarizeParts_snd_iff.mp h t
      (hsub t ht))

/- ── The capture judgement ──────────────────────────
   `judge_capture` in `capsule.cpp`, for a binding
   that is not a visible literal closure (that case
   is the shared walk below): a top-level
   `ref`/`mut_ref` alias, a raw pointer anywhere in
   the written type, or a non-Send summary is
   XP3016; else a non-Sync summary is XP3019; else
   a capture mutated by a concurrently invoked
   (`shared`) work closure is XP3019; else the
   capture crosses.  The raw-pointer test reads the
   written type string, so it sees a nested
   `Vec<*mut int>` but not a forge field; the
   summary sees the field.  Both routes land on
   XP3016, which `containsRaw` models directly. -/

/-- Is the written type a top-level borrow alias?
    The alias ban is about the qualifier on the
    binding itself, not a borrow nested in a
    container. -/
def isAliasSS : SType → Bool
  | .ref _ => true
  | .mutRef _ => true
  | _ => false

/-- The capture judgement: `shared` is the spawn
    site's concurrent-invocation flag, `mutates`
    whether the work closure mutates this capture
    (`mutatesNameSS` below). -/
def judgeCaptureSS (shared mutates : Bool)
    (t : SType) : SSVerdict :=
  if isAliasSS t || containsRaw t || !isSend t then
    .notSend
  else if !isSync t then
    .notSync
  else if shared && mutates then
    .notSync
  else
    .ok

/-- XP3016 exactly: an alias, a raw pointer inside,
    or a non-Send summary.  The shared/mutation
    inputs cannot change this verdict — Send is
    decided before Sync is asked. -/
theorem judgeCaptureSS_notSend_iff
    {shared mutates : Bool} {t : SType} :
    judgeCaptureSS shared mutates t = .notSend ↔
    isAliasSS t = true ∨ containsRaw t = true ∨
      isSend t = false := by
  cases ha : isAliasSS t <;> cases hr : containsRaw t <;>
    cases hs : isSend t <;> cases hy : isSync t <;>
    cases shared <;> cases mutates <;>
    simp [judgeCaptureSS, ha, hr, hs, hy]
theorem judgeCaptureSS_notSync_iff
    {shared mutates : Bool} {t : SType} :
    judgeCaptureSS shared mutates t = .notSync ↔
    isAliasSS t = false ∧ containsRaw t = false ∧
      isSend t = true ∧
      (isSync t = false ∨
        (shared = true ∧ mutates = true)) := by
  cases ha : isAliasSS t <;> cases hr : containsRaw t <;>
    cases hs : isSend t <;> cases hy : isSync t <;>
    cases shared <;> cases mutates <;>
    simp [judgeCaptureSS, ha, hr, hs, hy]
theorem judgeCaptureSS_ok_iff
    {shared mutates : Bool} {t : SType} :
    judgeCaptureSS shared mutates t = .ok ↔
    isAliasSS t = false ∧ containsRaw t = false ∧
      isSend t = true ∧ isSync t = true ∧
      ¬(shared = true ∧ mutates = true) := by
  cases ha : isAliasSS t <;> cases hr : containsRaw t <;>
    cases hs : isSend t <;> cases hy : isSync t <;>
    cases shared <;> cases mutates <;>
    simp [judgeCaptureSS, ha, hr, hs, hy]
theorem judgeCaptureSS_cases
    (shared mutates : Bool) (t : SType) :
    judgeCaptureSS shared mutates t = .notSend ∨
    judgeCaptureSS shared mutates t = .notSync ∨
    judgeCaptureSS shared mutates t = .ok := by
  cases h : judgeCaptureSS shared mutates t with
  | ok => exact Or.inr (Or.inr rfl)
  | globalRace =>
      -- The capture judgement never reports the
      -- global race; that is the walk's verdict.
      unfold judgeCaptureSS at h
      split at h
      · exact SSVerdict.noConfusion h
      · split at h
        · exact SSVerdict.noConfusion h
        · split at h <;>
            exact SSVerdict.noConfusion h
  | notSend => exact Or.inl rfl
  | notSync => exact Or.inr (Or.inl rfl)

/-- A `ref` capture is XP3016 even when the
    referent is Sync and the summary is clean: the
    alias ban is about the borrowed frame's
    lifetime, not the referent's thread safety. -/
theorem judgeCaptureSS_ref_always (shared mutates : Bool)
    (t : SType) :
    judgeCaptureSS shared mutates (.ref t) = .notSend :=
  judgeCaptureSS_notSend_iff.mpr (Or.inl rfl)

theorem judgeCaptureSS_mutRef_always
    (shared mutates : Bool) (t : SType) :
    judgeCaptureSS shared mutates (.mutRef t) =
      .notSend :=
  judgeCaptureSS_notSend_iff.mpr (Or.inl rfl)

/-- XP3016 is decided before XP3019: a `mut_ref`
    to a closure — Send, not Sync — is XP3016 by
    the alias ban, never XP3019 by the summary. -/
theorem judgeCaptureSS_alias_before_sync
    (shared mutates : Bool) :
    judgeCaptureSS shared mutates (.mutRef .closure) =
      .notSend ∧
    isSend (.mutRef .closure) = true ∧
    isSync (.mutRef .closure) = false :=
  ⟨judgeCaptureSS_mutRef_always shared mutates _,
   rfl, rfl⟩

/-- A closure-typed value (a forge field, a
    container element — not a literal, whose
    captures are judged instead) is XP3019:
    Send, never Sync. -/
theorem judgeCaptureSS_closure (shared mutates : Bool) :
    judgeCaptureSS shared mutates .closure =
      .notSync :=
  judgeCaptureSS_notSync_iff.mpr
    ⟨rfl, rfl, rfl, Or.inl rfl⟩

/-- A raw pointer, and any aggregate containing
    one, is XP3016. -/
theorem judgeCaptureSS_raw (shared mutates : Bool)
    {t : SType} (h : containsRaw t = true) :
    judgeCaptureSS shared mutates t = .notSend :=
  judgeCaptureSS_notSend_iff.mpr (Or.inr (Or.inl h))

/-- `flux` state captured by value is XP3016 by
    the summary: neither Send nor Sync. -/
theorem judgeCaptureSS_flux (shared mutates : Bool) :
    judgeCaptureSS shared mutates .flux = .notSend :=
  judgeCaptureSS_notSend_iff.mpr
    (Or.inr (Or.inr rfl))

/-- Sharing only ever hurts: a capture accepted
    under a shared work closure is accepted by a
    single child, and a capture rejected by a
    single child stays rejected under sharing. -/
theorem judgeCaptureSS_shared_mono
    {mutates : Bool} {t : SType}
    (h : judgeCaptureSS true mutates t = .ok) :
    judgeCaptureSS false mutates t = .ok := by
  rw [judgeCaptureSS_ok_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun hc => h.2.2.2.2 ⟨rfl, hc.2⟩⟩

theorem judgeCaptureSS_unshared_reject_mono
    {mutates : Bool} {t : SType}
    (h : judgeCaptureSS false mutates t = .notSend) :
    judgeCaptureSS true mutates t = .notSend :=
  judgeCaptureSS_notSend_iff.mpr
    (judgeCaptureSS_notSend_iff.mp h)

/-- The snapshot path: a Sync aggregate one child
    mutates crosses; the same capture mutated by a
    concurrently invoked closure is XP3019. -/
theorem judgeCaptureSS_snapshot_vs_shared
    {t : SType} (ha : isAliasSS t = false)
    (hr : containsRaw t = false)
    (hs : isSend t = true) (hy : isSync t = true) :
    judgeCaptureSS false true t = .ok ∧
    judgeCaptureSS true true t = .notSync ∧
    judgeCaptureSS true false t = .ok :=
  ⟨judgeCaptureSS_ok_iff.mpr
     ⟨ha, hr, hs, hy, by simp⟩,
   judgeCaptureSS_notSync_iff.mpr
     ⟨ha, hr, hs, Or.inr ⟨rfl, rfl⟩⟩,
   judgeCaptureSS_ok_iff.mpr
     ⟨ha, hr, hs, hy, by simp⟩⟩

/- ── The crossing judgement ─────────────────────────
   A value crossing back from a child (the Echo
   result type) or into a generic spawn parameter
   as a non-identifier argument is judged by the
   summary alone: no alias ban, because no parent
   frame is borrowed.  An identifier argument to a
   generic spawn pulse goes through the capture
   judgement instead, alias ban included. -/

/-- Summary-only judgement: XP3016 when not Send,
    else XP3019 when not Sync, else accepted. -/
def judgeCrossingSS (t : SType) : SSVerdict :=
  if !isSend t then .notSend
  else if !isSync t then .notSync
  else .ok

theorem judgeCrossingSS_notSend_iff {t : SType} :
    judgeCrossingSS t = .notSend ↔
    isSend t = false := by
  unfold judgeCrossingSS
  cases hs : isSend t <;> cases hy : isSync t <;>
    simp [hs, hy]

theorem judgeCrossingSS_notSync_iff {t : SType} :
    judgeCrossingSS t = .notSync ↔
    isSend t = true ∧ isSync t = false := by
  unfold judgeCrossingSS
  cases hs : isSend t <;> cases hy : isSync t <;>
    simp [hs, hy]

theorem judgeCrossingSS_ok_iff {t : SType} :
    judgeCrossingSS t = .ok ↔
    isSend t = true ∧ isSync t = true := by
  unfold judgeCrossingSS
  cases hs : isSend t <;> cases hy : isSync t <;>
    simp [hs, hy]

/-- The two judgements agree on rejection by
    summary: a crossing XP3016 is a capture
    XP3016, and an accepted capture crosses. -/
theorem judgeCrossingSS_notSend_capture
    {shared mutates : Bool} {t : SType}
    (h : judgeCrossingSS t = .notSend) :
    judgeCaptureSS shared mutates t = .notSend :=
  judgeCaptureSS_notSend_iff.mpr
    (Or.inr (Or.inr
      (judgeCrossingSS_notSend_iff.mp h)))

theorem judgeCaptureSS_ok_crossing
    {shared mutates : Bool} {t : SType}
    (h : judgeCaptureSS shared mutates t = .ok) :
    judgeCrossingSS t = .ok := by
  have h' := judgeCaptureSS_ok_iff.mp h
  exact judgeCrossingSS_ok_iff.mpr
    ⟨h'.2.2.1, h'.2.2.2.1⟩

/-- Where they differ is exactly the alias ban: a
    `ref` to a Sync referent crosses as a result
    but may not be captured. -/
theorem judgeCrossingSS_ref_scalar :
    judgeCrossingSS (.ref .scalar) = .ok ∧
    judgeCaptureSS false false (.ref .scalar) =
      .notSend :=
  ⟨rfl, judgeCaptureSS_ref_always false false _⟩

/-- A crossing XP3019 is a capture XP3019, or
    XP3016 when the alias ban fires first. -/
theorem judgeCrossingSS_notSync_capture
    {shared mutates : Bool} {t : SType}
    (h : judgeCrossingSS t = .notSync) :
    judgeCaptureSS shared mutates t = .notSync ∨
    judgeCaptureSS shared mutates t = .notSend := by
  have h' := judgeCrossingSS_notSync_iff.mp h
  by_cases ha : isAliasSS t = true
  · exact Or.inr (judgeCaptureSS_notSend_iff.mpr
      (Or.inl ha))
  · have ha' : isAliasSS t = false := by
      cases h'' : isAliasSS t with
      | false => rfl
      | true => exact absurd h'' ha
    by_cases hr : containsRaw t = true
    · exact Or.inr (judgeCaptureSS_notSend_iff.mpr
        (Or.inr (Or.inl hr)))
    · have hr' : containsRaw t = false := by
        cases h'' : containsRaw t with
        | false => rfl
        | true => exact absurd h'' hr
      exact Or.inl (judgeCaptureSS_notSync_iff.mpr
        ⟨ha', hr', h'.1, Or.inl h'.2⟩)

/-- The generic spawn-parameter judgement: an
    identifier argument is a capture (alias ban
    included), any other argument shape is judged
    by its bound type's summary alone. -/
def judgeGenericBoundSS (isIdent shared mutates : Bool)
    (t : SType) : SSVerdict :=
  if isIdent then judgeCaptureSS shared mutates t
  else judgeCrossingSS t

theorem judgeGenericBoundSS_ident
    (shared mutates : Bool) (t : SType) :
    judgeGenericBoundSS true shared mutates t =
      judgeCaptureSS shared mutates t := rfl

theorem judgeGenericBoundSS_nonIdent
    (shared mutates : Bool) (t : SType) :
    judgeGenericBoundSS false shared mutates t =
      judgeCrossingSS t := rfl

/- ── The mutation scan ──────────────────────────────
   `mutates_name` in `capsule.cpp`: does this body
   mutate the named capture — assign to it or a
   place under it, call a mutating method on it, or
   pass it to a `mut_ref` parameter?  Names declared
   inside shadow the capture: a declaration's
   initializer is scanned before the name binds, so
   a mutation in the initializer still counts and
   one after it does not.  The fragment is the
   action sequence the scan distinguishes, in
   traversal order; place roots are resolved by the
   front half. -/

/-- One scanned action: a declaration binding a
    name, a mutation of a place root (assignment,
    mutating method, `mut_ref` argument — the scan
    treats them alike), or any other use. -/
inductive MutAction where
  | declare (name : String)
  | mutateRoot (name : String)
  | use (name : String)
  deriving DecidableEq, Repr

/-- The names declared by an action sequence, in
    order, on top of an initial declared set. -/
def declaredAfterSS (declared : List String) :
    List MutAction → List String
  | [] => declared
  | .declare x :: rest => declaredAfterSS (x :: declared) rest
  | _ :: rest => declaredAfterSS declared rest

/-- Does the sequence mutate `name`, given the
    names already declared (shadowing) before it? -/
def mutatesNameSS (declared : List String)
    (name : String) : List MutAction → Bool
  | [] => false
  | .declare x :: rest =>
      mutatesNameSS (x :: declared) name rest
  | .mutateRoot x :: rest =>
      (x = name && !(name ∈ declared)) ||
        mutatesNameSS declared name rest
  | .use _ :: rest => mutatesNameSS declared name rest

/-- A shadowed name is never the capture: once
    declared, no later action mutates the outer
    binding. -/
theorem mutatesNameSS_of_declared
    {declared : List String} {name : String}
    (h : name ∈ declared) (actions : List MutAction) :
    mutatesNameSS declared name actions = false := by
  induction actions generalizing declared with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | declare x =>
          exact ih (List.mem_cons_of_mem x h)
      | mutateRoot x =>
          simp [mutatesNameSS, h, ih h]
      | use x => exact ih h

/-- Declaring the name first shadows every later
    mutation of it. -/
theorem mutatesNameSS_declare_shadows
    (declared : List String) (name : String)
    (actions : List MutAction) :
    mutatesNameSS declared name
      (.declare name :: actions) = false :=
  mutatesNameSS_of_declared (List.mem_cons_self)
    actions

/-- A mutation of the unshadowed name counts,
    whatever follows. -/
theorem mutatesNameSS_mutate_head
    {declared : List String} {name : String}
    (h : name ∉ declared) (actions : List MutAction) :
    mutatesNameSS declared name
      (.mutateRoot name :: actions) = true := by
  simp [mutatesNameSS, h]

/-- Mutating another name, and reading this one,
    do not count. -/
theorem mutatesNameSS_other_head
    {declared : List String} {name x : String}
    (h : x ≠ name) (actions : List MutAction) :
    mutatesNameSS declared name
      (.mutateRoot x :: actions) =
      mutatesNameSS declared name actions := by
  simp [mutatesNameSS, h]

theorem mutatesNameSS_use_head
    (declared : List String) (name x : String)
    (actions : List MutAction) :
    mutatesNameSS declared name (.use x :: actions) =
      mutatesNameSS declared name actions := rfl

/-- Sequential composition: scanning a concatenation
    is scanning the first part, then the second
    under the declarations the first part made —
    the initializer-before-binding order, stated
    for whole sequences. -/
theorem mutatesNameSS_append
    (declared : List String) (name : String)
    (a b : List MutAction) :
    mutatesNameSS declared name (a ++ b) =
    (mutatesNameSS declared name a ||
      mutatesNameSS (declaredAfterSS declared a)
        name b) := by
  induction a generalizing declared with
  | nil => simp [mutatesNameSS, declaredAfterSS]
  | cons act rest ih =>
      cases act with
      | declare x =>
          simp only [List.cons_append, mutatesNameSS,
            declaredAfterSS]
          exact ih _
      | mutateRoot x =>
          simp only [List.cons_append, mutatesNameSS,
            declaredAfterSS, ih, Bool.or_assoc]
      | use x =>
          simp only [List.cons_append, mutatesNameSS,
            declaredAfterSS]
          exact ih _

theorem declaredAfterSS_append
    (declared : List String) (a b : List MutAction) :
    declaredAfterSS declared (a ++ b) =
      declaredAfterSS (declaredAfterSS declared a) b := by
  induction a generalizing declared with
  | nil => rfl
  | cons act rest ih =>
      cases act <;> simp [declaredAfterSS, ih]

/-- The scan is monotone in the body: a mutation
    found in a prefix is found in the whole. -/
theorem mutatesNameSS_prefix
    {declared : List String} {name : String}
    {a b : List MutAction}
    (h : mutatesNameSS declared name a = true) :
    mutatesNameSS declared name (a ++ b) = true := by
  rw [mutatesNameSS_append, h]
  rfl

/-- Enlarging the declared set can only shadow
    more: a mutation found under more declarations
    was already there under fewer. -/
theorem mutatesNameSS_declared_mono
    {small big : List String} {name : String}
    (hsub : ∀ x ∈ small, x ∈ big)
    {actions : List MutAction}
    (h : mutatesNameSS big name actions = true) :
    mutatesNameSS small name actions = true := by
  induction actions generalizing small big with
  | nil => simp [mutatesNameSS] at h
  | cons act rest ih =>
      cases act with
      | declare x =>
          exact ih (fun y hy => by
            cases hy with
            | head => exact List.mem_cons_self
            | tail _ hy' =>
                exact List.mem_cons_of_mem x (hsub y hy')) h
      | mutateRoot x =>
          simp only [mutatesNameSS, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          rcases h with ⟨rfl, hnd⟩ | h
          · refine Or.inl ⟨rfl, ?_⟩
            cases hdec : decide (x ∈ small) with
            | true =>
                have hm : x ∈ small := by
                  simpa using hdec
                have hnb : x ∉ big := by
                  simpa using hnd
                exact absurd (hsub _ hm) hnb
            | false => rfl
          · exact Or.inr (ih hsub h)
      | use x => exact ih hsub h

/- ── The shared-closure walk ────────────────────────
   `judge_closure_shared`: a closure value shared
   between tasks has its captures judged in shared
   mode, each name once (the `judged` set), names
   declared inside the body skipped, and a mutable
   global it touches is XP3015.  A name that is
   neither captured nor a mutable global — a const,
   an immutable global — is not judged here. -/

/-- One identifier use inside a shared closure,
    resolved by the front half: a capture with its
    type and whether the body mutates it, a mutable
    global, a name declared inside, or an unjudged
    name. -/
inductive SharedUse where
  | capture (name : String) (t : SType)
      (mutates : Bool)
  | mutableGlobal (name : String)
  | declaredInside (name : String)
  | unjudged (name : String)
  deriving DecidableEq, Repr

/-- The name a use is judged under. -/
def sharedUseName : SharedUse → String
  | .capture name _ _ => name
  | .mutableGlobal name => name
  | .declaredInside name => name
  | .unjudged name => name

/-- The shared walk from a judged set: emitted
    `(name, verdict)` pairs for the rejected uses,
    in first-use order, each name at most once. -/
def judgeSharedFromSS (judged : List String) :
    List SharedUse → List (String × SSVerdict)
  | [] => []
  | .capture name t mutates :: rest =>
      if name ∈ judged then
        judgeSharedFromSS judged rest
      else
        let v := judgeCaptureSS true mutates t
        (if v = .ok then []
         else [(name, v)]) ++
          judgeSharedFromSS (name :: judged) rest
  | .mutableGlobal name :: rest =>
      if name ∈ judged then
        judgeSharedFromSS judged rest
      else
        [(name, .globalRace)] ++
          judgeSharedFromSS (name :: judged) rest
  | .declaredInside _ :: rest =>
      judgeSharedFromSS judged rest
  | .unjudged name :: rest =>
      if name ∈ judged then
        judgeSharedFromSS judged rest
      else
        judgeSharedFromSS (name :: judged) rest

/-- The shared walk over a whole closure body. -/
def judgeSharedSS (uses : List SharedUse) :
    List (String × SSVerdict) :=
  judgeSharedFromSS [] uses

/-- Each name is emitted at most once, however
    often the body uses it. -/
theorem judgeSharedFromSS_nodup
    (judged : List String) (uses : List SharedUse) :
    ((judgeSharedFromSS judged uses).map
      Prod.fst).Nodup ∧
    ∀ p ∈ judgeSharedFromSS judged uses,
      p.1 ∉ judged := by
  induction uses generalizing judged with
  | nil => exact ⟨List.nodup_nil, by simp [judgeSharedFromSS]⟩
  | cons u rest ih =>
      cases u with
      | capture name t mutates =>
          by_cases h : name ∈ judged
          · simp only [judgeSharedFromSS, h, if_true]
            exact ih judged
          · have ih' := ih (name :: judged)
            simp only [judgeSharedFromSS, h, if_false]
            by_cases hv : judgeCaptureSS true mutates t =
                .ok
            · simp only [hv, if_true, List.nil_append]
              exact ⟨ih'.1, fun p hp =>
                fun hm => ih'.2 p hp
                  (List.mem_cons_of_mem name hm)⟩
            · simp only [hv, if_false, List.singleton_append,
                List.map_cons, List.nodup_cons]
              refine ⟨⟨?_, ih'.1⟩, ?_⟩
              · intro hm
                simp only [List.mem_map] at hm
                obtain ⟨p, hp, hpe⟩ := hm
                exact ih'.2 p hp
                  (by rw [← hpe];
                      exact List.mem_cons_self)
              · intro p hp
                simp only [List.mem_cons] at hp
                rcases hp with rfl | hp
                · exact h
                · exact fun hm => ih'.2 p hp
                    (List.mem_cons_of_mem name hm)
      | mutableGlobal name =>
          by_cases h : name ∈ judged
          · simp only [judgeSharedFromSS, h, if_true]
            exact ih judged
          · have ih' := ih (name :: judged)
            simp only [judgeSharedFromSS, h, if_false,
              List.singleton_append, List.map_cons,
              List.nodup_cons]
            refine ⟨⟨?_, ih'.1⟩, ?_⟩
            · intro hm
              simp only [List.mem_map] at hm
              obtain ⟨p, hp, hpe⟩ := hm
              exact ih'.2 p hp
                (by rw [← hpe];
                    exact List.mem_cons_self)
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · exact h
              · exact fun hm => ih'.2 p hp
                  (List.mem_cons_of_mem name hm)
      | declaredInside name =>
          simp only [judgeSharedFromSS]
          exact ih judged
      | unjudged name =>
          by_cases h : name ∈ judged
          · simp only [judgeSharedFromSS, h, if_true]
            exact ih judged
          · have ih' := ih (name :: judged)
            simp only [judgeSharedFromSS, h, if_false]
            exact ⟨ih'.1, fun p hp hm =>
              ih'.2 p hp (List.mem_cons_of_mem name hm)⟩

theorem judgeSharedSS_nodup (uses : List SharedUse) :
    ((judgeSharedSS uses).map Prod.fst).Nodup :=
  (judgeSharedFromSS_nodup [] uses).1

/-- A duplicated use changes nothing: the second
    occurrence is already judged. -/
theorem judgeSharedSS_dup_capture
    (name : String) (t : SType) (mutates : Bool)
    (rest : List SharedUse) :
    judgeSharedSS
        (.capture name t mutates ::
          .capture name t mutates :: rest) =
      judgeSharedSS (.capture name t mutates :: rest) := by
  unfold judgeSharedSS
  simp [judgeSharedFromSS]

/-- Silence exactly: the shared walk emits nothing
    when every capture is accepted in shared mode
    and no mutable global is touched — and a
    rejected capture or mutable global anywhere
    breaks the silence. -/
theorem judgeSharedSS_eq_nil_of_all_ok
    {uses : List SharedUse}
    (hcap : ∀ name t mutates,
      SharedUse.capture name t mutates ∈ uses →
      judgeCaptureSS true mutates t = .ok)
    (hglob : ∀ name,
      SharedUse.mutableGlobal name ∈ uses → False) :
    judgeSharedSS uses = [] := by
  have key : ∀ (judged : List String)
      (us : List SharedUse),
      (∀ name t mutates,
        SharedUse.capture name t mutates ∈ us →
        judgeCaptureSS true mutates t = .ok) →
      (∀ name, SharedUse.mutableGlobal name ∈ us →
        False) →
      judgeSharedFromSS judged us = [] := by
    intro judged us
    induction us generalizing judged with
    | nil => intro _ _; rfl
    | cons u rest ih =>
        intro hc hg
        cases u with
        | capture name t mutates =>
            by_cases h : name ∈ judged
            · simp only [judgeSharedFromSS, h, if_true]
              exact ih judged
                (fun n t' m hm => hc n t' m
                  (List.mem_cons_of_mem _ hm))
                (fun n hm => hg n
                  (List.mem_cons_of_mem _ hm))
            · have hv := hc name t mutates
                (List.mem_cons_self)
              simp only [judgeSharedFromSS, h, if_false,
                hv, if_true, List.nil_append]
              exact ih (name :: judged)
                (fun n t' m hm => hc n t' m
                  (List.mem_cons_of_mem _ hm))
                (fun n hm => hg n
                  (List.mem_cons_of_mem _ hm))
        | mutableGlobal name =>
            exact absurd (List.mem_cons_self)
              (fun hm => hg name hm)
        | declaredInside name =>
            simp only [judgeSharedFromSS]
            exact ih judged
              (fun n t' m hm => hc n t' m
                (List.mem_cons_of_mem _ hm))
              (fun n hm => hg n
                (List.mem_cons_of_mem _ hm))
        | unjudged name =>
            by_cases h : name ∈ judged
            · simp only [judgeSharedFromSS, h, if_true]
              exact ih judged
                (fun n t' m hm => hc n t' m
                  (List.mem_cons_of_mem _ hm))
                (fun n hm => hg n
                  (List.mem_cons_of_mem _ hm))
            · simp only [judgeSharedFromSS, h, if_false]
              exact ih (name :: judged)
                (fun n t' m hm => hc n t' m
                  (List.mem_cons_of_mem _ hm))
                (fun n hm => hg n
                  (List.mem_cons_of_mem _ hm))
  exact key [] uses hcap hglob

/-- A mutable global touched by a shared closure is
    XP3015, named once. -/
theorem judgeSharedSS_mutableGlobal_mem
    (name : String) (rest : List SharedUse) :
    (name, SSVerdict.globalRace) ∈
      judgeSharedSS (.mutableGlobal name :: rest) := by
  unfold judgeSharedSS
  simp [judgeSharedFromSS]

/-- A rejected capture heading the body is emitted
    with its capture verdict. -/
theorem judgeSharedSS_capture_head
    {name : String} {t : SType} {mutates : Bool}
    (h : judgeCaptureSS true mutates t ≠ .ok)
    (rest : List SharedUse) :
    (name, judgeCaptureSS true mutates t) ∈
      judgeSharedSS (.capture name t mutates :: rest) := by
  unfold judgeSharedSS
  simp [judgeSharedFromSS, h]

/- ── The child-body walk ────────────────────────────
   `walk_task`: each identifier use in a child body
   is classified by resolution.  A local is the
   child's own and is not judged (it shadows any
   enclosing binding of the same name); an enclosing
   binding is a capture; a mutable global is
   XP3015, decided before the typed-global Sync
   question; a typed global that is not Sync is
   XP3019; anything else is not judged.  Duplicate
   uses are judged duplicate times — de-duplication
   is the diagnostic layer's job, below. -/

/-- One identifier use in a child body, resolved. -/
inductive UseKindSS where
  | local
  | enclosing (t : SType) (mutates : Bool)
  | mutableGlobal
  | typedGlobal (t : SType)
  | unjudged
  deriving DecidableEq, Repr

/-- Classify one use: `none` is not judged,
    `some .ok` judged and accepted. -/
def classifyUseSS (shared : Bool) :
    UseKindSS → Option SSVerdict
  | .local => none
  | .enclosing t mutates =>
      some (judgeCaptureSS shared mutates t)
  | .mutableGlobal => some .globalRace
  | .typedGlobal t =>
      if isSync t then none else some .notSync
  | .unjudged => none

theorem classifyUseSS_local (shared : Bool) :
    classifyUseSS shared .local = none := rfl

theorem classifyUseSS_mutableGlobal (shared : Bool) :
    classifyUseSS shared .mutableGlobal =
      some .globalRace := rfl

/-- A typed global is XP3019 exactly when it is not
    Sync: an immutable scalar or `Vec` global reads
    freely, a closure-typed global does not. -/
theorem classifyUseSS_typedGlobal_iff
    {shared : Bool} {t : SType} :
    classifyUseSS shared (.typedGlobal t) =
      some .notSync ↔ isSync t = false := by
  unfold classifyUseSS
  cases h : isSync t <;> simp [h]

theorem classifyUseSS_typedGlobal_ok
    {shared : Bool} {t : SType}
    (h : isSync t = true) :
    classifyUseSS shared (.typedGlobal t) = none := by
  simp [classifyUseSS, h]

/-- The codes a child body emits, in use order,
    duplicates preserved. -/
def walkCodesSS (shared : Bool)
    (uses : List UseKindSS) : List Nat :=
  uses.filterMap (fun u =>
    match classifyUseSS shared u with
    | some v => if v = .ok then none else some (ssCode v)
    | none => none)

theorem walkCodesSS_nil (shared : Bool) :
    walkCodesSS shared [] = [] := rfl

theorem walkCodesSS_append (shared : Bool)
    (a b : List UseKindSS) :
    walkCodesSS shared (a ++ b) =
      walkCodesSS shared a ++ walkCodesSS shared b := by
  simp [walkCodesSS, List.filterMap_append]

/-- A code is emitted exactly when some use
    classifies to that verdict. -/
theorem mem_walkCodesSS_iff {shared : Bool}
    {uses : List UseKindSS} {code : Nat} :
    code ∈ walkCodesSS shared uses ↔
    ∃ u ∈ uses, ∃ v : SSVerdict,
      classifyUseSS shared u = some v ∧
      v ≠ .ok ∧ ssCode v = code := by
  unfold walkCodesSS
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, h⟩
    cases hc : classifyUseSS shared u with
    | none => simp [hc] at h
    | some v =>
        by_cases hv : v = .ok
        · simp [hc, hv] at h
        · simp [hc, hv] at h
          exact ⟨u, hu, v, hc, hv, h⟩
  · rintro ⟨u, hu, v, hc, hv, rfl⟩
    exact ⟨u, hu, by simp [hc, hv]⟩

/-- Duplicate uses duplicate the diagnostic at
    this layer: the same raw capture read twice is
    XP3016 twice, before de-duplication. -/
theorem walkCodesSS_dup_raw (shared : Bool) :
    walkCodesSS shared
      [.enclosing .rawPtr false,
       .enclosing .rawPtr false] = [3016, 3016] := by
  cases shared <;> rfl

/-- A body of locals, accepted captures and Sync
    globals is silent. -/
theorem walkCodesSS_eq_nil_of_all_ok
    {shared : Bool} {uses : List UseKindSS}
    (h : ∀ u ∈ uses, ∀ v : SSVerdict,
      classifyUseSS shared u = some v → v = .ok) :
    walkCodesSS shared uses = [] := by
  cases h' : walkCodesSS shared uses with
  | nil => rfl
  | cons c rest =>
      have hm : c ∈ walkCodesSS shared uses := by
        rw [h']; exact List.mem_cons_self
      obtain ⟨u, hu, v, hc, hv, -⟩ :=
        mem_walkCodesSS_iff.mp hm
      exact absurd (h u hu v hc) hv

/- ── Diagnostic de-duplication ──────────────────────
   `SemanticAnalyzer::error` keeps one diagnostic
   per fault: the same code, message and span
   emitted twice — a shared closure judged at two
   spawn sites, a check running at two sites for
   one construct — is reported once.  The column
   is part of the identity: the same fault at two
   columns is two faults. -/

/-- A diagnostic's identity: code, message, line,
    column (the file is fixed within one analysis). -/
structure DiagKeySS where
  code : Nat
  message : String
  line : Nat
  col : Nat
  deriving DecidableEq, Repr

/-- First-occurrence de-duplication from a seen
    set. -/
def dedupDiagsFromSS (seen : List DiagKeySS) :
    List DiagKeySS → List DiagKeySS
  | [] => []
  | d :: rest =>
      if d ∈ seen then dedupDiagsFromSS seen rest
      else d :: dedupDiagsFromSS (d :: seen) rest

/-- First-occurrence de-duplication. -/
def dedupDiagsSS (ds : List DiagKeySS) :
    List DiagKeySS :=
  dedupDiagsFromSS [] ds

theorem dedupDiagsSS_nil : dedupDiagsSS [] = [] := rfl

/-- De-duplication keeps exactly the faults that
    occurred and were not already seen, each once. -/
theorem dedupDiagsFromSS_spec
    (seen : List DiagKeySS) (ds : List DiagKeySS) :
    (∀ d, d ∈ dedupDiagsFromSS seen ds ↔
      d ∈ ds ∧ d ∉ seen) ∧
    (dedupDiagsFromSS seen ds).Nodup := by
  induction ds generalizing seen with
  | nil =>
      exact ⟨fun d => by simp [dedupDiagsFromSS],
        List.nodup_nil⟩
  | cons e rest ih =>
      by_cases h : e ∈ seen
      · have ih' := ih seen
        simp only [dedupDiagsFromSS, h, if_true]
        refine ⟨fun d => ?_, ih'.2⟩
        rw [ih'.1 d]
        constructor
        · rintro ⟨hm, hs⟩
          exact ⟨List.mem_cons_of_mem e hm, hs⟩
        · rintro ⟨hm, hs⟩
          cases hm with
          | head => exact absurd h hs
          | tail _ hm' => exact ⟨hm', hs⟩
      · have ih' := ih (e :: seen)
        simp only [dedupDiagsFromSS, h, if_false,
          List.nodup_cons]
        refine ⟨fun d => ?_, ⟨?_, ih'.2⟩⟩
        · rw [List.mem_cons, ih'.1 d]
          constructor
          · rintro (rfl | ⟨hm, hs⟩)
            · exact ⟨List.mem_cons_self, h⟩
            · exact ⟨List.mem_cons_of_mem e hm,
                fun hs' => hs (List.mem_cons_of_mem e hs')⟩
          · rintro ⟨hm, hs⟩
            by_cases hd : d = e
            · exact Or.inl hd
            · cases hm with
              | head => exact absurd rfl hd
              | tail _ hm' =>
                  refine Or.inr ⟨hm', ?_⟩
                  intro hm''
                  cases hm'' with
                  | head => exact hd rfl
                  | tail _ hm''' => exact hs hm'''
        · intro hm
          exact ((ih'.1 e).mp hm).2
            (List.mem_cons_self)

theorem mem_dedupDiagsSS_iff {d : DiagKeySS}
    {ds : List DiagKeySS} :
    d ∈ dedupDiagsSS ds ↔ d ∈ ds := by
  have h := (dedupDiagsFromSS_spec [] ds).1 d
  simpa [dedupDiagsSS] using h

theorem dedupDiagsSS_nodup (ds : List DiagKeySS) :
    (dedupDiagsSS ds).Nodup :=
  (dedupDiagsFromSS_spec [] ds).2

/-- The same fault twice is reported once. -/
theorem dedupDiagsSS_dup (d : DiagKeySS)
    (rest : List DiagKeySS) :
    dedupDiagsSS (d :: d :: rest) =
      dedupDiagsSS (d :: rest) := by
  unfold dedupDiagsSS
  simp [dedupDiagsFromSS]

/-- The same fault at another column is a second
    fault: the column is part of the identity. -/
theorem dedupDiagsSS_other_col (d : DiagKeySS) :
    (dedupDiagsSS
      [d, ⟨d.code, d.message, d.line,
        d.col + 1⟩]).length = 2 := by
  have hne : (⟨d.code, d.message, d.line,
      d.col + 1⟩ : DiagKeySS) ≠ d := by
    intro h
    have hc := congrArg DiagKeySS.col h
    simp at hc
  unfold dedupDiagsSS
  simp [dedupDiagsFromSS, hne]

/-- De-duplication is idempotent. -/
theorem dedupDiagsSS_idempotent
    (ds : List DiagKeySS) :
    dedupDiagsSS (dedupDiagsSS ds) =
      dedupDiagsSS ds := by
  have key : ∀ (seen : List DiagKeySS)
      (l : List DiagKeySS), l.Nodup →
      (∀ d ∈ l, d ∉ seen) →
      dedupDiagsFromSS seen l = l := by
    intro seen l
    induction l generalizing seen with
    | nil => intro _ _; rfl
    | cons e rest ih =>
        intro hnd hseen
        rw [List.nodup_cons] at hnd
        have he : e ∉ seen :=
          hseen e (List.mem_cons_self)
        simp only [dedupDiagsFromSS, he, if_false]
        rw [ih (e :: seen) hnd.2]
        intro d hd hm
        cases hm with
        | head => exact hnd.1 hd
        | tail _ hm' =>
            exact hseen d (List.mem_cons_of_mem e hd) hm'
  unfold dedupDiagsSS
  exact key [] _ (dedupDiagsSS_nodup ds) (by simp)

/- ── The spawn-site table ───────────────────────────
   `kSpawn` in `capsule.cpp`: the callees whose
   work-closure argument crosses into a child, the
   argument's index, and whether the closure is
   invoked concurrently from several tasks
   (`shared`, so its captures must be Sync and
   unmutated) or received by one child (a snapshot,
   Send and Sync of the capture as judged above).
   A callee not in the table is an ordinary call:
   its closure argument is not judged as crossing,
   which is the forwarded-through-a-parameter
   trusted boundary when the closure is a parameter
   of the enclosing pulse. -/

/-- The spawn table: callee, work-closure argument
    index, shared flag. -/
def spawnTableSS : List (String × Nat × Bool) :=
  [("task_spawn", 0, false),
   ("echo_spawn", 0, false),
   ("echo_spawn_cancellable", 0, false),
   ("echo_str_spawn", 0, false),
   ("echo_str_spawn_cancellable", 0, false),
   ("echo_float_spawn", 0, false),
   ("echo_float_spawn_cancellable", 0, false),
   ("echo_bool_spawn", 0, false),
   ("echo_bool_spawn_cancellable", 0, false),
   ("echo_agg_spawn", 0, false),
   ("echo_agg_spawn_cancellable", 0, false),
   ("task_map_int", 1, true),
   ("echo_scope_spawn", 1, false),
   ("http_server_serve_concurrent", 1, true)]

/-- Look a callee up in the spawn table. -/
def spawnSiteSS (callee : String) :
    Option (Nat × Bool) :=
  (spawnTableSS.find? (fun row => row.1 = callee)).map
    (fun row => (row.2.1, row.2.2))

theorem spawnTableSS_length :
    spawnTableSS.length = 14 := by decide

theorem spawnTableSS_keys_nodup :
    (spawnTableSS.map Prod.fst).Nodup := by decide

/-- The shared sites are exactly the concurrent
    ones: a mapped work closure and a concurrent
    HTTP handler.  Every other spawn hands its
    closure to one child. -/
theorem spawnSiteSS_shared_iff {callee : String}
    {idx : Nat} :
    spawnSiteSS callee = some (idx, true) ↔
    (callee = "task_map_int" ∧ idx = 1) ∨
    (callee = "http_server_serve_concurrent" ∧
      idx = 1) := by
  constructor
  · intro h
    unfold spawnSiteSS at h
    cases hf : spawnTableSS.find?
        (fun row => row.1 = callee) with
    | none => simp [hf] at h
    | some row =>
        have hmem : row ∈ spawnTableSS :=
          List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [hf, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hidx, hshared⟩ := h
        have hname : row.1 = callee := by
          simpa using hpred
        have hrow := hmem
        simp only [spawnTableSS, List.mem_cons,
          List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;>
          simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- The work closure is the first argument except
    where a leading argument precedes it: the mapped
    collection, the scope, the port. -/
theorem spawnSiteSS_index_le_one {callee : String}
    {idx : Nat} {shared : Bool}
    (h : spawnSiteSS callee = some (idx, shared)) :
    idx ≤ 1 := by
  unfold spawnSiteSS at h
  cases hf : spawnTableSS.find?
      (fun row => row.1 = callee) with
  | none => simp [hf] at h
  | some row =>
      have hmem : row ∈ spawnTableSS :=
        List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [hf, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨hidx, -⟩ := h
      have hrow := hmem
      simp only [spawnTableSS, List.mem_cons,
        List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> simp_all <;> omega

/-- An ordinary callee is not a spawn site: its
    closure argument crosses no boundary here. -/
theorem spawnSiteSS_unknown (callee : String)
    (h : ∀ row ∈ spawnTableSS, row.1 ≠ callee) :
    spawnSiteSS callee = none := by
  have hnone : spawnTableSS.find?
      (fun row => row.1 = callee) = none := by
    rw [List.find?_eq_none]
    intro row hrow
    simp [h row hrow]
  unfold spawnSiteSS
  simp [hnone]

theorem spawnSiteSS_task_spawn :
    spawnSiteSS "task_spawn" = some (0, false) := by
  decide

theorem spawnSiteSS_task_map_int :
    spawnSiteSS "task_map_int" = some (1, true) := by
  decide

theorem spawnSiteSS_echo_scope_spawn :
    spawnSiteSS "echo_scope_spawn" =
      some (1, false) := by
  decide

/- ── The `thread_share` class ───────────────────────
   `PulseSummary::thread_share` in `summaries.cpp`:
   0 no sharing observed, 1 snapshot-captured by a
   closure (or escaped into one), 2 stored into or
   mutated through global storage.  Every action
   joins its class by maximum, so the class only
   grows through the summary fixpoint; a callee's
   class propagates into the caller exactly when a
   parameter, `self` or global source escapes into
   the callee (`note_escape`'s source test), and
   the auto-capsule placement gate reads
   `thread_share < 2`.  No diagnostic is raised
   from the class; it is recorded for Echo and
   placement. -/

/-- The three-point share class. -/
inductive ShareClass where
  | none
  | snapshot
  | global
  deriving DecidableEq, Repr

/-- The class as the C++ integer. -/
def shareRank : ShareClass → Nat
  | .none => 0
  | .snapshot => 1
  | .global => 2

/-- Join by maximum: the `std::max` every update
    performs. -/
def joinShare : ShareClass → ShareClass → ShareClass
  | .global, _ => .global
  | _, .global => .global
  | .snapshot, _ => .snapshot
  | _, .snapshot => .snapshot
  | .none, .none => .none

theorem joinShare_comm (a b : ShareClass) :
    joinShare a b = joinShare b a := by
  cases a <;> cases b <;> rfl

theorem joinShare_assoc (a b c : ShareClass) :
    joinShare (joinShare a b) c =
      joinShare a (joinShare b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem joinShare_idem (a : ShareClass) :
    joinShare a a = a := by
  cases a <;> rfl

theorem joinShare_none_left (a : ShareClass) :
    joinShare .none a = a := by
  cases a <;> rfl

theorem joinShare_global_left (a : ShareClass) :
    joinShare .global a = .global := rfl

theorem joinShare_rank (a b : ShareClass) :
    shareRank (joinShare a b) =
      max (shareRank a) (shareRank b) := by
  cases a <;> cases b <;> rfl

/-- Joining never lowers the class: the summary
    only grows, which is what makes the fixpoint
    monotone in this field. -/
theorem joinShare_rank_ge_left (a b : ShareClass) :
    shareRank a ≤ shareRank (joinShare a b) := by
  rw [joinShare_rank]
  exact Nat.le_max_left _ _

theorem joinShare_rank_ge_right (a b : ShareClass) :
    shareRank b ≤ shareRank (joinShare a b) := by
  rw [joinShare_rank]
  exact Nat.le_max_right _ _

theorem shareRank_le_two (a : ShareClass) :
    shareRank a ≤ 2 := by
  cases a <;> decide

/-- One sharing action in a body: an escape of a
    source into a closure, container, field, global
    or callee at a stated class (the class is the
    callee's own `thread_share` when a storing
    callee is the destination, 1 for an unknown or
    closure destination, 2 for global storage), a
    mutation of global storage, a snapshot capture
    of a parameter/`self`/borrow by a nested
    closure, or a capture of a global by one.  An
    escape whose source is purely local — no
    parameter, `self` or global in it — records
    nothing. -/
inductive ShareAction where
  | escape (hasSource : Bool) (share : ShareClass)
  | mutateGlobal
  | captureSnapshot
  | captureGlobal
  deriving DecidableEq, Repr

/-- The class one action contributes. -/
def actionShare : ShareAction → ShareClass
  | .escape true share => share
  | .escape false _ => .none
  | .mutateGlobal => .global
  | .captureSnapshot => .snapshot
  | .captureGlobal => .global

/-- A callee's class propagates exactly when a
    tracked source escapes into it. -/
theorem actionShare_escape_iff
    {hasSource : Bool} {share : ShareClass} :
    actionShare (.escape hasSource share) = share ↔
    hasSource = true ∨ share = .none := by
  cases hasSource <;> cases share <;> decide

/-- The body's class: the join of its actions. -/
def foldShare : List ShareAction → ShareClass
  | [] => .none
  | a :: rest => joinShare (actionShare a)
      (foldShare rest)

theorem foldShare_nil : foldShare [] = .none := rfl

theorem foldShare_append (a b : List ShareAction) :
    foldShare (a ++ b) =
      joinShare (foldShare a) (foldShare b) := by
  induction a with
  | nil => simp [foldShare, joinShare_none_left]
  | cons act rest ih =>
      simp only [List.cons_append, foldShare, ih,
        joinShare_assoc]

/-- Every action's class is below the body's:
    the class is an upper bound of its actions. -/
theorem actionShare_le_foldShare
    {actions : List ShareAction} {a : ShareAction}
    (h : a ∈ actions) :
    shareRank (actionShare a) ≤
      shareRank (foldShare actions) := by
  induction actions with
  | nil => cases h
  | cons act rest ih =>
      cases h with
      | head =>
          exact joinShare_rank_ge_left _ _
      | tail _ h' =>
          exact Nat.le_trans (ih h')
            (joinShare_rank_ge_right _ _)

/-- Class 2 exactly: some action touches global
    storage — a global mutation, a global capture,
    a store into global storage, or a tracked
    source escaping into a class-2 callee. -/
theorem foldShare_global_iff
    {actions : List ShareAction} :
    foldShare actions = .global ↔
    ∃ a ∈ actions, actionShare a = .global := by
  induction actions with
  | nil => simp [foldShare]
  | cons act rest ih =>
      simp only [foldShare, List.mem_cons]
      constructor
      · intro h
        cases ha : actionShare act with
        | global =>
            exact ⟨act, Or.inl rfl, ha⟩
        | snapshot =>
            have : foldShare rest = .global := by
              cases hr : foldShare rest <;>
                simp [joinShare, ha, hr] at h ⊢
            obtain ⟨a, hm, hshare⟩ := ih.mp this
            exact ⟨a, Or.inr hm, hshare⟩
        | none =>
            have : foldShare rest = .global := by
              cases hr : foldShare rest <;>
                simp [joinShare, ha, hr] at h ⊢
            obtain ⟨a, hm, hshare⟩ := ih.mp this
            exact ⟨a, Or.inr hm, hshare⟩
      · rintro ⟨a, (rfl | hm), hshare⟩
        · simp [joinShare, hshare]
        · have : foldShare rest = .global :=
            ih.mpr ⟨a, hm, hshare⟩
          cases ha : actionShare act <;>
            simp [joinShare, ha, this]

/-- Class 0 exactly: no action shares anything. -/
theorem foldShare_none_iff
    {actions : List ShareAction} :
    foldShare actions = .none ↔
    ∀ a ∈ actions, actionShare a = .none := by
  induction actions with
  | nil => simp [foldShare]
  | cons act rest ih =>
      simp only [foldShare, List.mem_cons]
      constructor
      · rintro h a (rfl | hm)
        · cases ha : actionShare a <;>
            cases hr : foldShare rest <;>
            simp [joinShare, ha, hr] at h ⊢
        · have hr : foldShare rest = .none := by
            cases ha : actionShare act <;>
              cases hr : foldShare rest <;>
              simp [joinShare, ha, hr] at h ⊢
          exact ih.mp hr a hm
      · intro h
        have ha := h act (Or.inl (rfl : act = act))
        have hr : foldShare rest = .none :=
          ih.mpr (fun a hm => h a (Or.inr hm))
        simp [joinShare, ha, hr]

/-- Class 1 exactly: something is snapshot-shared
    and nothing touches global storage. -/
theorem foldShare_snapshot_iff
    {actions : List ShareAction} :
    foldShare actions = .snapshot ↔
    (∃ a ∈ actions, actionShare a = .snapshot) ∧
    ¬ ∃ a ∈ actions, actionShare a = .global := by
  constructor
  · intro h
    constructor
    · by_cases hcon :
          ∃ a ∈ actions, actionShare a = .snapshot
      · exact hcon
      · exfalso
        have hnone : foldShare actions = .none := by
          rw [foldShare_none_iff]
          intro a hm
          cases ha : actionShare a with
          | none => rfl
          | snapshot =>
              exact absurd ⟨a, hm, ha⟩ hcon
          | global =>
              have hg : foldShare actions = .global :=
                foldShare_global_iff.mpr ⟨a, hm, ha⟩
              rw [h] at hg
              exact ShareClass.noConfusion hg
        rw [h] at hnone
        exact ShareClass.noConfusion hnone
    · intro hcon
      have hg : foldShare actions = .global :=
        foldShare_global_iff.mpr hcon
      rw [h] at hg
      exact ShareClass.noConfusion hg
  · rintro ⟨⟨a, hm, ha⟩, hglob⟩
    have hge := actionShare_le_foldShare hm
    rw [ha] at hge
    cases hf : foldShare actions with
    | none =>
        rw [hf] at hge
        simp [shareRank] at hge
    | snapshot => rfl
    | global =>
        exact absurd (foldShare_global_iff.mp hf)
          hglob

/-- The auto-capsule gate `thread_share < 2` holds
    exactly when no action touches global storage:
    a pulse that only snapshot-shares may still be
    placed inside an automatic capsule. -/
theorem foldShare_gate_iff
    {actions : List ShareAction} :
    shareRank (foldShare actions) < 2 ↔
    ¬ ∃ a ∈ actions, actionShare a = .global := by
  constructor
  · intro h hcon
    have hg : foldShare actions = .global :=
      foldShare_global_iff.mpr hcon
    rw [hg] at h
    simp [shareRank] at h
  · intro h
    cases hf : foldShare actions with
    | none => decide
    | snapshot => decide
    | global =>
        exact absurd (foldShare_global_iff.mp hf) h

/-- Growing the body only grows the class. -/
theorem foldShare_append_rank_ge
    (a b : List ShareAction) :
    shareRank (foldShare a) ≤
      shareRank (foldShare (a ++ b)) := by
  rw [foldShare_append]
  exact joinShare_rank_ge_left _ _

/- ── Linkage table ──────────────────────────────────
   The differential corpus `check_sendsync_linkage.py`
   generates each shape, runs the real C++ analyser,
   and compares diagnostic codes in order.  Two
   rows pin gaps as they stand: an enum variant
   payload does not reach the summary, and a
   closure forwarded through a parameter is a
   trusted boundary.  One row carries the capture
   layer's own codes beside XP3019 (a closure-typed
   global read in a child). -/

def sendsyncLinkageTable :
    List (String × List Nat) := [
  ("sendsync:scalarCaptureOk", []),
  ("sendsync:vecReadCaptureOk", []),
  ("sendsync:vecMutateSingleOk", []),
  ("sendsync:ownParamCaptureOk", []),
  ("sendsync:refParamCapture", [3016]),
  ("sendsync:mutRefParamCaptureTwice", [3016, 3016]),
  ("sendsync:rawPtrCapture", [3016]),
  ("sendsync:rawCaptureUsedTwice", [3016, 3016]),
  ("sendsync:forgeRawField", [3016]),
  ("sendsync:forgeClosureField", [3019]),
  ("sendsync:vecClosureCapture", [3019]),
  ("sendsync:vecRawCapture", [3016]),
  ("sendsync:tupleClosureCapture", [3019]),
  ("sendsync:genericWrapClosure", [3019]),
  ("sendsync:genericWrapVecOk", []),
  ("sendsync:optionClosureCapture", [3019]),
  ("sendsync:mapRawValueCapture", [3016]),
  ("sendsync:recursiveForgeOk", []),
  ("sendsync:recursiveForgeRaw", [3016]),
  ("sendsync:enumRawPayloadGap", []),
  ("sendsync:enumClosurePayloadGap", []),
  ("sendsync:fluxGlobalTouch", [3015, 3015]),
  ("sendsync:constGlobalOk", []),
  ("sendsync:globalClosureRead", [3019, 2061, 2062]),
  ("sendsync:sharedClosureMutate", [3019]),
  ("sendsync:sharedClosureTwoSpawnsDedup", [3019]),
  ("sendsync:sharedClosureReadOk", []),
  ("sendsync:sharedScalarMutate", [3019]),
  ("sendsync:sharedMutRefArgMutate", [3019]),
  ("sendsync:sharedAssignMutate", [3019]),
  ("sendsync:sharedShadowInsideOk", []),
  ("sendsync:taskMapMutateCapture", [3019]),
  ("sendsync:taskMapScalarMutate", [3019]),
  ("sendsync:taskMapReadCaptureOk", []),
  ("sendsync:taskMapRefCapture", [3016]),
  ("sendsync:httpSharedMutate", [3019]),
  ("sendsync:echoAggResultClosure", [3019]),
  ("sendsync:echoAggResultRaw", [3016]),
  ("sendsync:echoAggResultVecOk", []),
  ("sendsync:genericSpawnRaw", [3016]),
  ("sendsync:genericSpawnClosure", [3019]),
  ("sendsync:genericSpawnVecOk", []),
  ("sendsync:genericVecSpawnRaw", [3016]),
  ("sendsync:nestedSpawnRaw", [3016]),
  ("sendsync:localShadowCaptureOk", []),
  ("sendsync:paramForwardedClosureTrusted", []),
  ("sendsync:letBoundSpawnMutateOk", []),
  ("sendsync:reassignedClosureMutRef", [3016, 3016]),
  ("sendsync:methodFluxFollow", [3015, 3015]),
  ("sendsync:pulseFluxFollow", [3015, 3015]),
  ("sendsync:selfRawCapture", [3016]),
  ("sendsync:echoScopeRefCapture", [3016])
]

theorem sendsyncLinkageTable_length :
    sendsyncLinkageTable.length = 52 := by decide

theorem sendsyncLinkageTable_keys_nodup :
    (sendsyncLinkageTable.map Prod.fst).Nodup := by
  decide

/-- Every code the Send/Sync shapes emit is one of
    the judgement codes or the capture layer's two
    global-capture codes, and all five occur. -/
theorem sendsyncLinkageTable_codes :
    (∀ row ∈ sendsyncLinkageTable,
      ∀ code ∈ row.2,
        code = 2061 ∨ code = 2062 ∨ code = 3015 ∨
          code = 3016 ∨ code = 3019) ∧
    (∃ row ∈ sendsyncLinkageTable, 2061 ∈ row.2) ∧
    (∃ row ∈ sendsyncLinkageTable, 2062 ∈ row.2) ∧
    (∃ row ∈ sendsyncLinkageTable, 3015 ∈ row.2) ∧
    (∃ row ∈ sendsyncLinkageTable, 3016 ∈ row.2) ∧
    (∃ row ∈ sendsyncLinkageTable, 3019 ∈ row.2) ∧
    (∃ row ∈ sendsyncLinkageTable, row.2 = []) := by
  decide


end XPhageCore
