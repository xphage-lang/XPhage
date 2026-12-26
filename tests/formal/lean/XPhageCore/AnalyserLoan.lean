/- XPhage formal core — AnalyserLoan: borrow loan
   liveness and loan origin, the XP3020 analysis.
   New layer module; imports the analyser join layer
   (moved-state merge) above the ownership cores. -/

import XPhageCore.AnalyserJoin

namespace XPhageCore

/- ── Analyser loan core: liveness / origin / kill ────

   Research grounding (ideas in XPhage's own form, no
   code copied): Jung et al., "RustBelt: Securing the
   Foundations of the Rust Programming Language", POPL
   2018 — a borrow is a loan whose validity interval
   ends at its last use, after which the origin may be
   mutated again; Matsakis, "Non-lexical lifetimes",
   Rust RFC 2094 (2017) — a loan is live only where it
   may still be used, not to the end of its lexical
   scope, which is exactly the location-sensitive
   liveness modelled below; the Polonius loan analysis
   (rust-lang.github.io/polonius, loan and relation
   rules; Matsakis, "Polonius revisited, part 1", 2023)
   — an origin is a set of loans, subset edges between
   origins close transitively, loans flow to join
   points where their origin is live, and a loan
   invalidated while live is an error; Weiss et al.,
   "Oxide: The Essence of Rust", arXiv:1903.00982 —
   the source-level moved/borrowed discipline.  Pnueli,
   Siegel & Singerman, TACAS 1998, grounds the linkage
   table below, as in the join layer.

   What this layer adds: the earlier loan core
   (`liveAfter`/`invalidated` in Ownership) is one
   straight-line event path.  The C++ solver in
   `loan_liveness.cpp` is backward liveness over the
   statement tree — branches join by union, loops by
   fixpoint, reassignment kills — over origin *sets*
   closed under subset edges (reborrows and conditional
   origins through calls), with a must-reassign kill at
   a join where every path overwrites the loan.  This
   module mechanizes that shape for one loan identity:
   a statement tree whose leaves use the loan, mutate
   its origin, kill it (reassign the binding), return,
   or do something irrelevant; liveness as a backward
   transfer function `loanLiveBefore s after`; the XP3020
   check `loanCheck` (a mutation reached while the
   loan is live afterwards, masked where an earlier
   kill on every path means later uses belong to the
   fresh loan); origin sets as subset-edge closure;
   and the join of origins with and without the
   must-reassign kill.

   Headline facts, proved for every statement tree:
   liveness and the check are monotone in the
   live-after fact; a branch joins by union; the loop
   transfer is the *least* fixpoint of
   `x = after ∨ loanLiveBefore body x` (the back edge: a
   use at the top of the body keeps the loan live at a
   mutation at the bottom); if the loan is dead before
   a statement the check cannot fire inside it (no use
   after, no XP3020 — mutation after the last use is
   legal); a statement that kills on every path makes
   liveness independent of what follows it, so the
   must-reassign join really does retire the old loan;
   and origin membership is exactly subset closure,
   unioned at conditional joins and retired by the
   must-kill.

   Honest scope: one loan identity over an abstract
   statement tree.  Which statements use/mutate/kill a
   given loan — name resolution, scopes and shadowing,
   place-suffix overlap beyond `placeAlias`, callee
   summaries, placeholder origins and XP3021, lambda
   capture regions, const-bound loop guarantees — is
   the C++ solver's front half and is not mechanized
   here; subset edges are body-wide, as in the solver,
   not per-point as in MIR Polonius.  The linkage table
   ties generated program shapes to the real C++
   analyser; that is a corpus differential over those
   shapes, not a refinement proof over all programs.
   Not a whole-language or Rust-level claim; the
   limitations section stays. -/

/-- One loan's view of a statement tree.  `use` reads
    the loan, `mutate` writes (or reinitialises) a
    place aliasing its origin, `kill` reassigns the
    loan binding (a fresh loan identity from there),
    `ret` never falls through, `other` is irrelevant
    to this loan.  `branch` is `if`/`probe` arms
    already reduced to two sides (a missing else is
    `other`); `loop` is `while`/`for`. -/
inductive LoanStmt where
  | use | mutate | kill | ret | other
  | seq (a b : LoanStmt)
  | branch (a b : LoanStmt)
  | loop (body : LoanStmt)
  deriving DecidableEq, Repr

/-- Backward liveness transfer: is the loan live
    before `s`, given whether it is live after `s`?
    A use makes it live, a kill or return cuts the
    flow, a branch unions its arms, and a loop is the
    least fixpoint of `x = after ∨ loanLiveBefore body x`
    — live before the loop when live after it (zero
    iterations) or live before the body with the
    back edge feeding the same fact to the body end.
    On booleans the fixpoint is reached by iterating
    twice from `false`; `loanLiveBefore_loop_fixpoint`
    and `loanLiveBefore_loop_least` prove that. -/
def loanLiveBefore : LoanStmt → Bool → Bool
  | .use, _ => true
  | .mutate, after => after
  | .kill, _ => false
  | .ret, _ => false
  | .other, after => after
  | .seq a b, after => loanLiveBefore a (loanLiveBefore b after)
  | .branch a b, after =>
      loanLiveBefore a after || loanLiveBefore b after
  | .loop body, after =>
      after || loanLiveBefore body
        (after || loanLiveBefore body false)

/-- Does every fall-through path through `s` kill the
    loan (reassign it, or return)?  A loop may run
    zero times, so it never must-kills here; the
    solver's guaranteed-run loop kill (const bounds)
    is a front-half fact this layer takes as the
    `mustKill` input of `joinOriginSeeds` instead. -/
def killsAll : LoanStmt → Bool
  | .kill => true
  | .ret => true
  | .seq a b => killsAll a || killsAll b
  | .branch a b => killsAll a && killsAll b
  | _ => false

/-- The XP3020 check over the tree: some mutation of
    the origin is reached at a point where the loan
    is live afterwards.  In a sequence, mutations in
    the second half are masked when the first half
    kills on every path — uses after that point
    belong to the fresh loan, whose origin is judged
    separately.  A mutation inside a loop body is
    judged with the loan live at the body end exactly
    when it is live before the loop (the back edge). -/
def loanCheck : LoanStmt → Bool → Bool
  | .mutate, after => after
  | .seq a b, after =>
      loanCheck a (loanLiveBefore b after) ||
        (!killsAll a && loanCheck b after)
  | .branch a b, after =>
      loanCheck a after || loanCheck b after
  | .loop body, after =>
      loanCheck body (loanLiveBefore (.loop body) after)
  | _, _ => false

/- ── Monotonicity ──────────────────────────────────── -/

theorem loanLiveBefore_mono (s : LoanStmt) :
    ∀ {x y : Bool}, (x = true → y = true) →
      loanLiveBefore s x = true →
      loanLiveBefore s y = true := by
  induction s with
  | use => intro x y _ h; exact h
  | mutate => intro x y hxy h; exact hxy h
  | kill => intro x y _ h; cases h
  | ret => intro x y _ h; cases h
  | other => intro x y hxy h; exact hxy h
  | seq a b iha ihb =>
      intro x y hxy h
      simp only [loanLiveBefore] at h ⊢
      exact iha (fun hb => ihb hxy hb) h
  | branch a b iha ihb =>
      intro x y hxy h
      simp only [loanLiveBefore, Bool.or_eq_true] at h ⊢
      cases h with
      | inl h => exact Or.inl (iha hxy h)
      | inr h => exact Or.inr (ihb hxy h)
  | loop body ih =>
      intro x y hxy h
      simp only [loanLiveBefore, Bool.or_eq_true] at h ⊢
      cases h with
      | inl h => exact Or.inl (hxy h)
      | inr h =>
          right
          apply ih _ h
          intro hb
          simp only [Bool.or_eq_true] at hb ⊢
          cases hb with
          | inl hb => exact Or.inl (hxy hb)
          | inr hb => exact Or.inr hb

theorem loanCheck_mono (s : LoanStmt) :
    ∀ {x y : Bool}, (x = true → y = true) →
      loanCheck s x = true → loanCheck s y = true := by
  induction s with
  | use => intro x y _ h; cases h
  | mutate => intro x y hxy h; exact hxy h
  | kill => intro x y _ h; cases h
  | ret => intro x y _ h; cases h
  | other => intro x y _ h; cases h
  | seq a b iha ihb =>
      intro x y hxy h
      simp only [loanCheck, Bool.or_eq_true,
        Bool.and_eq_true] at h ⊢
      cases h with
      | inl h =>
          exact Or.inl
            (iha (fun hb =>
              loanLiveBefore_mono b hxy hb) h)
      | inr h =>
          exact Or.inr ⟨h.1, ihb hxy h.2⟩
  | branch a b iha ihb =>
      intro x y hxy h
      simp only [loanCheck, Bool.or_eq_true] at h ⊢
      cases h with
      | inl h => exact Or.inl (iha hxy h)
      | inr h => exact Or.inr (ihb hxy h)
  | loop body ih =>
      intro x y hxy h
      simp only [loanCheck] at h ⊢
      exact ih
        (fun hl => loanLiveBefore_mono (.loop body)
          hxy hl) h

/- ── Branch union and loop fixpoint ────────────────── -/

/-- Branch join is union, exactly: live before the
    branch iff live before either arm.  Location
    sensitivity is the corollary the linkage table
    pins: a mutation in one arm with the use only in
    the other arm does not invalidate. -/
theorem loanLiveBefore_branch_iff (a b : LoanStmt)
    (after : Bool) :
    loanLiveBefore (.branch a b) after = true ↔
    loanLiveBefore a after = true ∨
      loanLiveBefore b after = true := by
  simp [loanLiveBefore, Bool.or_eq_true]

theorem loanCheck_branch_iff (a b : LoanStmt)
    (after : Bool) :
    loanCheck (.branch a b) after = true ↔
    loanCheck a after = true ∨
      loanCheck b after = true := by
  simp [loanCheck, Bool.or_eq_true]

/-- The loop transfer satisfies its equation: live
    before the loop iff live after it, or live before
    the body with the loop-head fact fed to the body
    end along the back edge. -/
theorem loanLiveBefore_loop_fixpoint (body : LoanStmt)
    (after : Bool) :
    loanLiveBefore (.loop body) after =
      (after || loanLiveBefore body
        (loanLiveBefore (.loop body) after)) := by
  have hmono : loanLiveBefore body false = true →
      loanLiveBefore body true = true :=
    fun h => loanLiveBefore_mono body (fun _ => rfl) h
  simp only [loanLiveBefore]
  cases after <;>
    cases hf : loanLiveBefore body false <;>
    cases ht : loanLiveBefore body true <;>
    simp_all

/-- And it is the least such fact: any pre-fixpoint
    (a fact closed under the after-edge and the body
    transfer) is above the loop transfer.  The solver
    therefore claims liveness before a loop only when
    every sound over-approximation must. -/
theorem loanLiveBefore_loop_least (body : LoanStmt)
    (after y : Bool)
    (hpre : (after || loanLiveBefore body y) = true →
      y = true)
    (h : loanLiveBefore (.loop body) after = true) :
    y = true := by
  have h1 : (after || loanLiveBefore body false) = true →
      y = true := by
    intro h1
    apply hpre
    simp only [Bool.or_eq_true] at h1 ⊢
    cases h1 with
    | inl h1 => exact Or.inl h1
    | inr h1 =>
        right
        cases y with
        | true => exact loanLiveBefore_mono body (fun _ => rfl) h1
        | false => exact h1
  simp only [loanLiveBefore, Bool.or_eq_true] at h
  cases h with
  | inl h => exact h1 (by simp [h])
  | inr h =>
      apply hpre
      simp only [Bool.or_eq_true]
      right
      cases hb : (after || loanLiveBefore body false) with
      | false =>
          rw [hb] at h
          cases y with
          | true =>
              exact loanLiveBefore_mono body
                (fun _ => rfl) h
          | false => exact h
      | true =>
          have hy : y = true := h1 hb
          exact loanLiveBefore_mono body
            (fun _ => hy) h

/-- Zero iterations: live after a loop means live
    before it, whatever the body does. -/
theorem loanLiveBefore_loop_after (body : LoanStmt) :
    loanLiveBefore (.loop body) true = true := rfl

/-- Back-edge liveness, by name: a use at the top of
    the body keeps the loan live at a mutation at the
    bottom, even when the loan is dead after the loop
    — the next iteration's use is the use after the
    mutation.  This is the row `loan:loopUseMutate`
    in the linkage table. -/
theorem loanCheck_loop_back_edge :
    loanCheck (.loop (.seq .use .mutate)) false =
      true := by decide

theorem loanLiveBefore_loop_use :
    loanLiveBefore (.loop (.seq .use .other)) false =
      true := by decide

/- ── Kill, must-kill, and the dead-loan theorem ────── -/

/-- A kill cuts liveness: nothing after a
    reassignment keeps the old loan live. -/
theorem loanLiveBefore_seq_kill (s : LoanStmt)
    (after : Bool) :
    loanLiveBefore (.seq .kill s) after = false := rfl

/-- If some fall-through path does not kill the loan,
    the loan is live before the statement whenever it
    is live after it: the not-killing path carries
    the fact through. -/
theorem loanLiveBefore_true_of_not_killsAll
    (s : LoanStmt) (h : killsAll s = false) :
    loanLiveBefore s true = true := by
  induction s with
  | use => rfl
  | mutate => rfl
  | kill => cases h
  | ret => cases h
  | other => rfl
  | seq a b iha ihb =>
      simp only [killsAll, Bool.or_eq_false_iff] at h
      simp only [loanLiveBefore, ihb h.2]
      exact iha h.1
  | branch a b iha ihb =>
      simp only [killsAll, Bool.and_eq_false_iff] at h
      simp only [loanLiveBefore, Bool.or_eq_true]
      cases h with
      | inl h => exact Or.inl (iha h)
      | inr h => exact Or.inr (ihb h)
  | loop body _ => rfl

/-- A statement that kills on every path makes
    liveness before it independent of what follows:
    the must-reassign join retires the old loan, so a
    use after the join is a use of the fresh loan and
    cannot resurrect the old one's liveness. -/
theorem loanLiveBefore_indep_of_killsAll (s : LoanStmt)
    (h : killsAll s = true) (x y : Bool) :
    loanLiveBefore s x = loanLiveBefore s y := by
  induction s generalizing x y with
  | use => cases h
  | mutate => cases h
  | kill => rfl
  | ret => rfl
  | other => cases h
  | seq a b iha ihb =>
      simp only [killsAll, Bool.or_eq_true] at h
      simp only [loanLiveBefore]
      cases h with
      | inl h => exact iha h _ _
      | inr h => rw [ihb h x y]
  | branch a b iha ihb =>
      simp only [killsAll, Bool.and_eq_true] at h
      simp only [loanLiveBefore, iha h.1 x y, ihb h.2 x y]
  | loop body _ => cases h

/-- The must-kill at a branch join, as the solver
    runs it: when both arms reassign, liveness before
    the branch does not depend on the use after the
    join.  When only one arm reassigns, it does —
    the other path still holds the old loan
    (`loanLiveBefore_branch_one_kill`). -/
theorem loanLiveBefore_branch_both_kill (a b : LoanStmt)
    (ha : killsAll a = true) (hb : killsAll b = true)
    (x y : Bool) :
    loanLiveBefore (.branch a b) x =
      loanLiveBefore (.branch a b) y :=
  loanLiveBefore_indep_of_killsAll _
    (by simp [killsAll, ha, hb]) x y

theorem loanLiveBefore_branch_one_kill :
    loanLiveBefore (.branch .kill .other) true = true ∧
    loanLiveBefore (.branch .kill .other) false =
      false := by decide

/-- Soundness direction of the check: if XP3020
    fires inside `s`, the loan really is live before
    `s` — there is a use after the mutation on some
    path with no kill in between. -/
theorem loanCheck_true_loanLiveBefore_true (s : LoanStmt)
    (after : Bool)
    (h : loanCheck s after = true) :
    loanLiveBefore s after = true := by
  induction s generalizing after with
  | use => cases h
  | mutate => exact h
  | kill => cases h
  | ret => cases h
  | other => cases h
  | seq a b iha ihb =>
      simp only [loanCheck, Bool.or_eq_true,
        Bool.and_eq_true] at h
      simp only [loanLiveBefore]
      cases h with
      | inl h => exact iha _ h
      | inr h =>
          have hb : loanLiveBefore b after = true :=
            ihb after h.2
          have hka : killsAll a = false := by
            cases hk : killsAll a with
            | false => rfl
            | true => simp [hk] at h
          rw [hb]
          exact loanLiveBefore_true_of_not_killsAll a hka
  | branch a b iha ihb =>
      simp only [loanCheck, Bool.or_eq_true] at h
      simp only [loanLiveBefore, Bool.or_eq_true]
      cases h with
      | inl h => exact Or.inl (iha after h)
      | inr h => exact Or.inr (ihb after h)
  | loop body ih =>
      simp only [loanCheck] at h
      have := ih _ h
      rw [loanLiveBefore_loop_fixpoint]
      simp [this]

/-- The dead-loan theorem (non-lexical lifetimes):
    if the loan is dead before a statement, no
    mutation inside it invalidates the loan.  In
    particular mutation after the last use — dead
    before the mutation point — is legal, for every
    tree shape. -/
theorem loanCheck_of_loanLiveBefore_false (s : LoanStmt)
    (after : Bool)
    (h : loanLiveBefore s after = false) :
    loanCheck s after = false := by
  cases hc : loanCheck s after with
  | false => rfl
  | true =>
      rw [loanCheck_true_loanLiveBefore_true s after hc]
        at h
      cases h

/-- Mutation immediately before a use is caught, and
    mutation with the loan dead afterwards is not:
    the two straight-line poles of XP3020. -/
theorem loanCheck_mutate_use :
    loanCheck (.seq .mutate .use) false = true ∧
    loanCheck (.seq .use .mutate) false = false ∧
    loanCheck (.seq .kill (.seq .mutate .use)) false =
      false := by decide

/-- The check over a sequence, exactly: a mutation
    in the first half judged with liveness at the
    midpoint, or — unless the first half kills on
    every path — a mutation in the second half. -/
theorem loanCheck_seq_iff (a b : LoanStmt)
    (after : Bool) :
    loanCheck (.seq a b) after = true ↔
    loanCheck a (loanLiveBefore b after) = true ∨
      (killsAll a = false ∧
        loanCheck b after = true) := by
  simp only [loanCheck, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true']

/- ── Reachable ends: liveness across the join ──────── -/

/-- Liveness before a set of alternatives, excluding
    the ones that always return — the loan-side view
    of `reachableEnds` in the join layer. -/
def loanLiveBeforeEnds (ends : List (LoanStmt × Bool))
    (after : Bool) : Bool :=
  ends.any (fun e => !e.2 && loanLiveBefore e.1 after)

theorem loanLiveBeforeEnds_iff
    {ends : List (LoanStmt × Bool)} {after : Bool} :
    loanLiveBeforeEnds ends after = true ↔
    ∃ e ∈ ends, e.2 = false ∧
      loanLiveBefore e.1 after = true := by
  simp only [loanLiveBeforeEnds, List.any_eq_true,
    Bool.and_eq_true, Bool.not_eq_true']

/-- A returning alternative contributes no liveness:
    a use confined to it does not keep the loan live
    before the branch. -/
theorem loanLiveBeforeEnds_returning (s : LoanStmt)
    (after : Bool) :
    loanLiveBeforeEnds [(s, true)] after = false := by
  simp [loanLiveBeforeEnds]

/- ── The liveness interval: origin to last use ─────── -/

/-- The last use point of a loan (0 when unused). -/
def lastUse (uses : List Nat) : Nat :=
  uses.foldr max 0

theorem mem_le_lastUse {uses : List Nat} {u : Nat}
    (h : u ∈ uses) : u ≤ lastUse uses := by
  induction uses with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.mem_cons] at h
      unfold lastUse at ih ⊢
      simp only [List.foldr_cons]
      cases h with
      | inl h => omega
      | inr h =>
          have := ih h
          omega

theorem lastUse_mem {uses : List Nat}
    (h : uses ≠ []) : lastUse uses ∈ uses := by
  induction uses with
  | nil => exact absurd rfl h
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp [lastUse]
      | cons b rest' =>
          have hmem : lastUse (b :: rest') ∈
              b :: rest' := ih (by simp)
          show max a (lastUse (b :: rest')) ∈
            a :: b :: rest'
          cases Nat.le_total a
              (lastUse (b :: rest')) with
          | inl hle =>
              rw [Nat.max_eq_right hle]
              exact List.mem_cons_of_mem a hmem
          | inr hle =>
              rw [Nat.max_eq_left hle]
              exact List.mem_cons_self

/-- A loan issued at `born` is live at point `t`
    exactly on the interval from issue to last use:
    live at every use at or after issue, dead before
    issue and dead after the last use — the
    non-lexical-lifetime interval, so a mutation
    outside it cannot invalidate the loan. -/
def loanLiveAt (born : Nat) (uses : List Nat)
    (t : Nat) : Prop :=
  born ≤ t ∧ ∃ u ∈ uses, t ≤ u

theorem loanLiveAt_iff_interval {born t : Nat}
    {uses : List Nat} :
    loanLiveAt born uses t ↔
    born ≤ t ∧ t ≤ lastUse uses ∧ uses ≠ [] := by
  constructor
  · rintro ⟨hborn, u, hu, htu⟩
    exact ⟨hborn,
      Nat.le_trans htu (mem_le_lastUse hu),
      fun hnil => by rw [hnil] at hu; cases hu⟩
  · rintro ⟨hborn, ht, hne⟩
    exact ⟨hborn, lastUse uses, lastUse_mem hne, ht⟩

theorem not_loanLiveAt_before_born {born t : Nat}
    {uses : List Nat} (h : t < born) :
    ¬ loanLiveAt born uses t :=
  fun hl => absurd hl.1 (by omega)

theorem not_loanLiveAt_after_lastUse {born t : Nat}
    {uses : List Nat} (h : lastUse uses < t) :
    ¬ loanLiveAt born uses t := by
  intro hl
  obtain ⟨-, u, hu, htu⟩ := hl
  have := mem_le_lastUse hu
  omega

theorem loanLiveAt_use {born u : Nat}
    {uses : List Nat} (hborn : born ≤ u)
    (hu : u ∈ uses) : loanLiveAt born uses u :=
  ⟨hborn, u, hu, Nat.le_refl u⟩

/- ── Origin sets: subset closure ───────────────────── -/

/-- Subset reachability between origin ids: `a`
    reaches `b` when a chain of subset edges
    `a ⊆ … ⊆ b` says loans of `a` may flow into
    origin `b` (reborrow, conditional origin through
    a call).  The solver closes this graph by
    fixpoint; here it is the inductive closure. -/
inductive OriginReaches (edges : List (Nat × Nat)) :
    Nat → Nat → Prop where
  | refl (a : Nat) : OriginReaches edges a a
  | step {a b c : Nat} (h : (a, b) ∈ edges)
      (rest : OriginReaches edges b c) :
      OriginReaches edges a c

theorem OriginReaches.trans {edges : List (Nat × Nat)}
    {a b c : Nat}
    (hab : OriginReaches edges a b)
    (hbc : OriginReaches edges b c) :
    OriginReaches edges a c := by
  induction hab with
  | refl => exact hbc
  | step h _ ih => exact .step h (ih hbc)

theorem OriginReaches.mono_edges
    {edges edges' : List (Nat × Nat)}
    (hsub : ∀ e ∈ edges, e ∈ edges')
    {a b : Nat} (h : OriginReaches edges a b) :
    OriginReaches edges' a b := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (hsub _ h) ih

/-- The origin set of a loan: every origin id
    reachable from one of its seed origins.  A plain
    borrow seeds itself; a reborrow seeds the source
    loan's origin; a conditional origin seeds each
    branch's origin, so the set is their union. -/
def OriginSet (seeds : List Nat)
    (edges : List (Nat × Nat)) (p : Nat) : Prop :=
  ∃ s ∈ seeds, OriginReaches edges s p

theorem originSet_seed {seeds : List Nat}
    {edges : List (Nat × Nat)} {s : Nat}
    (h : s ∈ seeds) : OriginSet seeds edges s :=
  ⟨s, h, .refl s⟩

theorem originSet_step {seeds : List Nat}
    {edges : List (Nat × Nat)} {p q : Nat}
    (hp : OriginSet seeds edges p)
    (h : (p, q) ∈ edges) :
    OriginSet seeds edges q := by
  obtain ⟨s, hs, hr⟩ := hp
  exact ⟨s, hs, hr.trans (.step h (.refl q))⟩

theorem originSet_mono_seeds {seeds seeds' : List Nat}
    {edges : List (Nat × Nat)} {p : Nat}
    (hsub : ∀ s ∈ seeds, s ∈ seeds')
    (h : OriginSet seeds edges p) :
    OriginSet seeds' edges p := by
  obtain ⟨s, hs, hr⟩ := h
  exact ⟨s, hsub s hs, hr⟩

theorem originSet_mono_edges {seeds : List Nat}
    {edges edges' : List (Nat × Nat)} {p : Nat}
    (hsub : ∀ e ∈ edges, e ∈ edges')
    (h : OriginSet seeds edges p) :
    OriginSet seeds edges' p := by
  obtain ⟨s, hs, hr⟩ := h
  exact ⟨s, hs, hr.mono_edges hsub⟩

/-- Conditional origin is union, exactly: seeding
    from two branches reaches precisely what either
    branch reaches.  Mutating any origin in the union
    while the loan is live is XP3020 — the
    `loan:condOrigin*` linkage rows. -/
theorem originSet_append_iff {xs ys : List Nat}
    {edges : List (Nat × Nat)} {p : Nat} :
    OriginSet (xs ++ ys) edges p ↔
    OriginSet xs edges p ∨ OriginSet ys edges p := by
  constructor
  · rintro ⟨s, hs, hr⟩
    rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl ⟨s, hs, hr⟩
    · exact Or.inr ⟨s, hs, hr⟩
  · rintro (⟨s, hs, hr⟩ | ⟨s, hs, hr⟩)
    · exact ⟨s, List.mem_append.mpr (Or.inl hs), hr⟩
    · exact ⟨s, List.mem_append.mpr (Or.inr hs), hr⟩

theorem originSet_flatMap_iff
    {branchSeeds : List (List Nat)}
    {edges : List (Nat × Nat)} {p : Nat} :
    OriginSet (branchSeeds.flatMap id) edges p ↔
    ∃ bs ∈ branchSeeds, OriginSet bs edges p := by
  constructor
  · rintro ⟨s, hs, hr⟩
    rcases List.mem_flatMap.mp hs with ⟨bs, hbs, hs⟩
    exact ⟨bs, hbs, s, hs, hr⟩
  · rintro ⟨bs, hbs, s, hs, hr⟩
    exact ⟨s,
      List.mem_flatMap.mpr ⟨bs, hbs, hs⟩, hr⟩

/-- The origin seeds after a join where branches may
    have reassigned the loan.  Without a must-kill
    the pre-branch origin stays in the union (some
    path still holds it); with a must-kill — every
    path overwrote the loan, or a guaranteed-run loop
    did — only the branches' new origins remain. -/
def joinOriginSeeds (mustKill : Bool) (old : List Nat)
    (branchSeeds : List (List Nat)) : List Nat :=
  (if mustKill then [] else old) ++
    branchSeeds.flatMap id

theorem originSet_join_branch {mustKill : Bool}
    {old : List Nat} {branchSeeds : List (List Nat)}
    {edges : List (Nat × Nat)} {p : Nat}
    {bs : List Nat} (hbs : bs ∈ branchSeeds)
    (hp : OriginSet bs edges p) :
    OriginSet (joinOriginSeeds mustKill old
      branchSeeds) edges p := by
  apply originSet_mono_seeds _ hp
  intro s hs
  unfold joinOriginSeeds
  exact List.mem_append.mpr (Or.inr
    (List.mem_flatMap.mpr ⟨bs, hbs, hs⟩))

/-- Without a must-kill the old origin survives the
    join: reassigning on some paths only unions. -/
theorem originSet_join_old {old : List Nat}
    {branchSeeds : List (List Nat)}
    {edges : List (Nat × Nat)} {p : Nat}
    (hp : OriginSet old edges p) :
    OriginSet (joinOriginSeeds false old
      branchSeeds) edges p := by
  apply originSet_mono_seeds _ hp
  intro s hs
  unfold joinOriginSeeds
  exact List.mem_append.mpr (Or.inl hs)

/-- With a must-kill the old origin is retired:
    membership after the join comes from a branch's
    new origin alone, so mutating the old origin
    after the join is legal unless a new origin also
    reaches it.  The `loan:branchBothOld` /
    `loan:branchOneOld` linkage rows pin both sides
    against the real analyser. -/
theorem originSet_join_mustKill_iff {old : List Nat}
    {branchSeeds : List (List Nat)}
    {edges : List (Nat × Nat)} {p : Nat} :
    OriginSet (joinOriginSeeds true old
        branchSeeds) edges p ↔
    ∃ bs ∈ branchSeeds, OriginSet bs edges p := by
  unfold joinOriginSeeds
  simp only [↓reduceIte, List.nil_append]
  exact originSet_flatMap_iff

/- ── Mutation conflict over origin places ──────────── -/

/-- A mutation of place `q` conflicts with the loan
    when some origin in its set names a place
    aliasing `q` (`placeAlias`: one path prefixes the
    other, so a sibling field does not conflict and
    the whole root does). -/
def originConflict (placeOf : Nat → Place)
    (seeds : List Nat) (edges : List (Nat × Nat))
    (q : Place) : Prop :=
  ∃ p, OriginSet seeds edges p ∧
    placeAlias (placeOf p) q = true

theorem originConflict_seed {placeOf : Nat → Place}
    {seeds : List Nat} {edges : List (Nat × Nat)}
    {s : Nat} {q : Place} (hs : s ∈ seeds)
    (h : placeAlias (placeOf s) q = true) :
    originConflict placeOf seeds edges q :=
  ⟨s, originSet_seed hs, h⟩

/-- No aliasing origin, no conflict: mutating a
    sibling field of every origin place is legal
    while the loan is live. -/
theorem not_originConflict_of_no_alias
    {placeOf : Nat → Place} {seeds : List Nat}
    {edges : List (Nat × Nat)} {q : Place}
    (h : ∀ p, OriginSet seeds edges p →
      placeAlias (placeOf p) q = false) :
    ¬ originConflict placeOf seeds edges q := by
  rintro ⟨p, hp, halias⟩
  rw [h p hp] at halias
  cases halias

/-- Conflict is monotone in the origin set: widening
    seeds or edges (a conditional origin, a reborrow
    chain) can only add conflicts, never remove one —
    the conservative direction of the union join. -/
theorem originConflict_mono {placeOf : Nat → Place}
    {seeds seeds' : List Nat}
    {edges edges' : List (Nat × Nat)} {q : Place}
    (hseeds : ∀ s ∈ seeds, s ∈ seeds')
    (hedges : ∀ e ∈ edges, e ∈ edges')
    (h : originConflict placeOf seeds edges q) :
    originConflict placeOf seeds' edges' q := by
  obtain ⟨p, hp, halias⟩ := h
  exact ⟨p,
    originSet_mono_edges hedges
      (originSet_mono_seeds hseeds hp), halias⟩

/- ── Moved-state interaction ───────────────────────── -/

/-- Loan liveness does not resurrect a moved origin:
    if a fall-through alternative moved the origin
    binding, reading it after the branch join is
    XP3001 whatever the loan's liveness — the join
    layer's rejection, restated at the loan boundary
    so the two analyses compose. -/
theorem loan_origin_moved_join_read
    {st : SemaState} {hasElse : Bool}
    {ends : List (SemaState × Bool)} {id : Nat}
    {b : SemaBinding}
    (hLook : semaLookup st id = some b)
    {e : SemaState × Bool} (he : e ∈ ends)
    (hRet : e.2 = false)
    {b' : SemaBinding}
    (hLook' : semaLookup e.1 id = some b')
    (hMoved : b'.live = false)
    (_hLoanLive : loanLiveBeforeEnds
      (ends.map (fun e => (.use, e.2))) true = true) :
    ownDiagStep (branchJoinState st hasElse ends)
        (.read id) = .error 3001 :=
  branch_join_read_moved hLook he hRet hLook' hMoved

/- ── Linkage table: loan shapes vs the C++ analyser ──

   One row per generated program shape, checked
   against the real C++ analyser by
   `tests/formal/check_loan_linkage.py` in
   `make check-formal`: mutation before/after the
   last use, in branches (use after, use only in the
   other arm, returning arm), in loops (including the
   back-edge shape), through a reborrow chain, a
   conditional origin through a call, `mut_ref`
   reassignment straight-line and at branch/loop
   joins with and without the must-kill, sibling vs
   same field, and the snapshot write through a local
   `mut_ref`.  Codes are the exact diagnostic codes
   emitted, in order. -/
def loanLinkageTable : List (String × List Nat) := [
  ("loan:mutateBeforeUse", [3020]),
  ("loan:mutateAfterLastUse", []),
  ("loan:mutateNoUse", []),
  ("loan:mutateOtherOrigin", []),
  ("loan:branchMutateUseAfter", [3020]),
  ("loan:branchMutateNoUseAfter", []),
  ("loan:branchMutateUseOtherArm", []),
  ("loan:branchUseThenMutateAfter", []),
  ("loan:returnArmMutate", []),
  ("loan:probeMutateUseAfter", [3020]),
  ("loan:loopMutateUseAfter", [3020]),
  ("loan:loopUseMutate", [3020]),
  ("loan:loopMutateNoUse", []),
  ("loan:forMutateUseAfter", [3020]),
  ("loan:reborrowMutate", [3020]),
  ("loan:reborrowDead", []),
  ("loan:mutateReinitOrigin", [3020]),
  ("loan:condOriginFirst", [3020]),
  ("loan:condOriginSecond", [3020]),
  ("loan:reassignOld", []),
  ("loan:reassignNew", [3020]),
  ("loan:branchOneOld", [3020]),
  ("loan:branchBothOld", []),
  ("loan:branchBothNew", [3020]),
  ("loan:forGuaranteedOld", []),
  ("loan:forMaybeEmptyOld", [3020]),
  ("loan:siblingField", []),
  ("loan:sameField", [3020]),
  ("loan:mutRefSnapshotWrite", [3020])
]

theorem loanLinkageTable_length :
    loanLinkageTable.length = 29 := by decide

theorem loanLinkageTable_keys_nodup :
    (loanLinkageTable.map Prod.fst).Nodup := by decide

/-- Every code the loan shapes emit is XP3020 or
    nothing, and both outcomes occur: the table
    exercises invalidation and the legal shapes
    (after last use, must-kill, sibling field) that
    a lexical-scope checker would wrongly reject. -/
theorem loanLinkageTable_codes :
    (∀ row ∈ loanLinkageTable, ∀ code ∈ row.2,
      code = 3020) ∧
    (∃ row ∈ loanLinkageTable, 3020 ∈ row.2) ∧
    (∃ row ∈ loanLinkageTable, row.2 = []) := by
  decide

theorem loanLinkageTable_lookup :
    ∀ row ∈ loanLinkageTable,
      loanLinkageTable.lookup row.1 = some row.2 := by
  decide

/-- Worked examples in the tree model: branch
    mutation with use after the join fires; the same
    mutation with the use only in the other arm does
    not; both-arms kill masks the mutation after. -/
example :
    loanCheck (.seq (.branch .mutate .other) .use)
        false = true ∧
    loanCheck (.branch .mutate .use) false = false ∧
    loanCheck (.seq (.branch .kill .kill)
        (.seq .mutate .use)) false = false ∧
    loanCheck (.seq (.branch .kill .other)
        (.seq .mutate .use)) false = true := by
  decide

end XPhageCore
