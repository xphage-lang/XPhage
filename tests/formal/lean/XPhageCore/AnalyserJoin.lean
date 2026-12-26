/- XPhage formal core — AnalyserJoin: branch/loop/probe
   moved-state join, the dataflow merge the real analyser
   runs at every control-flow join point.
   New layer module; imports the linkage layer (the
   ownership diagnostic state machine). -/

import XPhageCore.Linkage

namespace XPhageCore

/- ── Analyser join core: snapshot / restore / join_moved ──

   Research grounding (ideas in XPhage's own form, no code
   copied): Kildall, "A Unified Approach to Global Program
   Optimization", POPL 1973 — program facts live in a
   semilattice and paths merge by the lattice join;
   Cousot & Cousot, "Abstract Interpretation: A Unified
   Lattice Model for Static Analysis of Programs by
   Construction or Approximation of Fixpoints", POPL 1977
   — the join is the least upper bound of the path states,
   sound because it over-approximates every path that
   reaches the join point; Weiss et al., "Oxide: The
   Essence of Rust", arXiv:1903.00982 — the moved/borrowed
   discipline whose state is being merged.  Pnueli, Siegel
   & Singerman, TACAS 1998, grounds the linkage table
   below, as in the ownership linkage layer.

   What this layer adds: the straight-line ownership
   machine (`semaStep`/`ownDiagStep`) and the abstract
   two-arm join facts (`joinLive`, `placeUsable_join_iff`)
   did not model the merge the C++ analyser actually runs.
   That merge is `snapshot_moved` / `restore_moved` /
   `join_moved` in `semantic_analyzer.cpp`, driven from
   `typecheck.cpp` for `if`/`elif`/`else`, `while`, `for`
   and `probe`: every alternative starts from the same
   entry snapshot; afterwards the entry state is restored
   and each reachable end state is folded in — a binding
   is moved after the join if it was moved at entry or at
   the end of any reachable alternative, moved places
   union the same way, and a borrow invalidated on any
   reachable path stays invalidated.  An alternative that
   always returns (`stmt_always_returns`) never reaches
   the join point and is excluded, so its moves do not
   poison the code after the branch; a missing `else`
   (or a `probe` with no wildcard arm) contributes the
   not-taken entry path, and a loop joins the entry state
   (zero iterations) with the body-end state.

   Two consequences are proved, not assumed.  First, the
   join is exactly the least upper bound of the entry and
   reachable end states in the moved/invalidated/places
   order, so it over-approximates every path and loses
   nothing the order can express.  Second, the entry
   state is part of that bound: a binding already moved
   at entry stays moved after the join even if every
   alternative reinitialises it.  That is the real
   analyser's behaviour (pinned by the linkage table
   row `join:premoveReinitBoth`), a deliberate
   conservatism of restoring the entry state before
   folding the ends in, stated here as a theorem so the
   precision limit is explicit rather than folklore.

   Honest scope: one snapshot of visible bindings
   (moved flag, moved places, borrow-invalidated flag —
   exactly the fields `MovedState` carries; spans and the
   first-move-site choice for the XP3001 message are not
   modelled).  `alwaysReturns` is a boolean input, not a
   proved property of a statement tree: the C++
   `stmt_always_returns` recursion over blocks, `if`,
   `probe` and `panic` calls is not mechanized here.
   Borrow liveness (XP3020's live-after analysis),
   loan origins, scopes and shadowing, and the rest of
   semantic analysis stay in their earlier cores.  The
   linkage table ties twenty generated program shapes to
   the real C++ analyser; that is a corpus differential
   over those shapes, not a refinement proof over all
   programs.  Not a whole-language or Rust-level claim;
   the limitations section stays. -/

/-- One visible binding's join-relevant state: the fields
    `MovedState` snapshots in the C++ analyser (minus the
    spans).  `places` are the partial-move places under
    this root, in the `Place` form of the partial-move
    core. -/
structure JoinEntry where
  moved : Bool
  places : List Place
  invalidated : Bool
  deriving DecidableEq, Repr

/-- A moved-state snapshot over binding ids.  Ids with no
    visible binding are whatever the caller puts there;
    every theorem is quantified over all ids, so no
    finiteness or visibility hypothesis is needed. -/
abbrev JoinSnapshot := Nat → JoinEntry

/-- The analyser's join: restore the entry state, then
    fold in every reachable end state — moved and
    invalidated by disjunction, moved places by union
    (list append; membership is the content, order and
    duplicates are not). -/
def joinMoved (entry : JoinSnapshot)
    (ends : List JoinSnapshot) : JoinSnapshot :=
  fun id =>
    ⟨(entry id).moved ||
        ends.any (fun e => (e id).moved),
     (entry id).places ++
        ends.flatMap (fun e => (e id).places),
     (entry id).invalidated ||
        ends.any (fun e => (e id).invalidated)⟩

/-- Exact characterisation of the joined moved flag: it
    is set exactly when the entry or some end state set
    it — no path is dropped, none is invented. -/
theorem joinMoved_moved_iff {entry : JoinSnapshot}
    {ends : List JoinSnapshot} {id : Nat} :
    (joinMoved entry ends id).moved = true ↔
    (entry id).moved = true ∨
      ∃ e ∈ ends, (e id).moved = true := by
  simp [joinMoved, List.any_eq_true]

/-- The same for the borrow-invalidated flag (XP3008's
    state, joined exactly like moved). -/
theorem joinMoved_invalidated_iff {entry : JoinSnapshot}
    {ends : List JoinSnapshot} {id : Nat} :
    (joinMoved entry ends id).invalidated = true ↔
    (entry id).invalidated = true ∨
      ∃ e ∈ ends, (e id).invalidated = true := by
  simp [joinMoved, List.any_eq_true]

/-- And for moved places: a place is in the joined set
    exactly when the entry or some end state moved it. -/
theorem joinMoved_places_mem {entry : JoinSnapshot}
    {ends : List JoinSnapshot} {id : Nat} {p : Place} :
    p ∈ (joinMoved entry ends id).places ↔
    p ∈ (entry id).places ∨
      ∃ e ∈ ends, p ∈ (e id).places := by
  simp [joinMoved, List.mem_flatMap]

/-- The information order on snapshots: `a ≤ b` when
    every moved/invalidated fact and moved place of `a`
    is present in `b`.  Higher is more conservative:
    more bindings treated as moved. -/
def JoinLe (a b : JoinSnapshot) : Prop :=
  ∀ id, ((a id).moved = true → (b id).moved = true) ∧
    ((a id).invalidated = true →
      (b id).invalidated = true) ∧
    ∀ p ∈ (a id).places, p ∈ (b id).places

theorem JoinLe.refl (a : JoinSnapshot) : JoinLe a a :=
  fun _ => ⟨id, id, fun _ h => h⟩

theorem JoinLe.trans {a b c : JoinSnapshot}
    (hab : JoinLe a b) (hbc : JoinLe b c) :
    JoinLe a c :=
  fun id =>
    ⟨fun h => (hbc id).1 ((hab id).1 h),
     fun h => (hbc id).2.1 ((hab id).2.1 h),
     fun p hp => (hbc id).2.2 p ((hab id).2.2 p hp)⟩

/-- Join equivalence: same moved/invalidated facts and
    same moved-place membership at every id.  List order
    and duplicate places are below this abstraction. -/
def JoinEquiv (a b : JoinSnapshot) : Prop :=
  JoinLe a b ∧ JoinLe b a

theorem JoinEquiv.refl (a : JoinSnapshot) :
    JoinEquiv a a :=
  ⟨JoinLe.refl a, JoinLe.refl a⟩

theorem JoinEquiv.symm {a b : JoinSnapshot}
    (h : JoinEquiv a b) : JoinEquiv b a :=
  ⟨h.2, h.1⟩

theorem JoinEquiv.trans {a b c : JoinSnapshot}
    (hab : JoinEquiv a b) (hbc : JoinEquiv b c) :
    JoinEquiv a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- The entry state is below the join: restoring it
    first means nothing moved before the branch is
    forgotten at the join point. -/
theorem entry_le_joinMoved (entry : JoinSnapshot)
    (ends : List JoinSnapshot) :
    JoinLe entry (joinMoved entry ends) := by
  intro id
  refine ⟨fun h => ?_, fun h => ?_, fun p hp => ?_⟩
  · exact joinMoved_moved_iff.mpr (Or.inl h)
  · exact joinMoved_invalidated_iff.mpr (Or.inl h)
  · exact joinMoved_places_mem.mpr (Or.inl hp)

/-- Every end state is below the join: each path's
    moves survive the merge, which is the soundness
    direction — code after the join is checked against
    a state at least as moved as any real path. -/
theorem end_le_joinMoved {entry : JoinSnapshot}
    {ends : List JoinSnapshot} {e : JoinSnapshot}
    (he : e ∈ ends) :
    JoinLe e (joinMoved entry ends) := by
  intro id
  refine ⟨fun h => ?_, fun h => ?_, fun p hp => ?_⟩
  · exact joinMoved_moved_iff.mpr (Or.inr ⟨e, he, h⟩)
  · exact joinMoved_invalidated_iff.mpr
      (Or.inr ⟨e, he, h⟩)
  · exact joinMoved_places_mem.mpr (Or.inr ⟨e, he, hp⟩)

/-- The join is the *least* upper bound: any snapshot
    above the entry and every end state is above the
    join.  The merge is therefore exact in this order —
    conservative only where a single snapshot cannot
    express "moved on one path, live on another". -/
theorem joinMoved_least {entry bound : JoinSnapshot}
    {ends : List JoinSnapshot}
    (hEntry : JoinLe entry bound)
    (hEnds : ∀ e ∈ ends, JoinLe e bound) :
    JoinLe (joinMoved entry ends) bound := by
  intro id
  refine ⟨fun h => ?_, fun h => ?_, fun p hp => ?_⟩
  · rcases joinMoved_moved_iff.mp h with h | ⟨e, he, h⟩
    · exact (hEntry id).1 h
    · exact (hEnds e he id).1 h
  · rcases joinMoved_invalidated_iff.mp h with
      h | ⟨e, he, h⟩
    · exact (hEntry id).2.1 h
    · exact (hEnds e he id).2.1 h
  · rcases joinMoved_places_mem.mp hp with hp |
      ⟨e, he, hp⟩
    · exact (hEntry id).2.2 p hp
    · exact (hEnds e he id).2.2 p hp

/-- Order of alternatives does not matter: joining the
    same ends in either grouping is the same snapshot
    up to equivalence.  (`elif` chains and arm order
    cannot change the merged state.) -/
theorem joinMoved_append_equiv (entry : JoinSnapshot)
    (xs ys : List JoinSnapshot) :
    JoinEquiv (joinMoved entry (xs ++ ys))
      (joinMoved entry (ys ++ xs)) := by
  constructor
  · apply joinMoved_least (entry_le_joinMoved _ _)
    intro e he
    apply end_le_joinMoved
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append.mpr (Or.inr h)
    · exact List.mem_append.mpr (Or.inl h)
  · apply joinMoved_least (entry_le_joinMoved _ _)
    intro e he
    apply end_le_joinMoved
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append.mpr (Or.inr h)
    · exact List.mem_append.mpr (Or.inl h)

/-- Joining a state with itself changes nothing, and
    joining with no ends is the entry state: the
    degenerate merges are identities. -/
theorem joinMoved_self_equiv (entry : JoinSnapshot) :
    JoinEquiv (joinMoved entry [entry]) entry := by
  constructor
  · apply joinMoved_least (JoinLe.refl entry)
    intro e he
    simp only [List.mem_singleton] at he
    rw [he]
    exact JoinLe.refl entry
  · exact entry_le_joinMoved entry [entry]

theorem joinMoved_nil (entry : JoinSnapshot) :
    joinMoved entry [] = entry := by
  funext id
  cases h : entry id with
  | mk moved places invalidated =>
      simp [joinMoved, h]

/-- Nested joins flatten: an inner branch join fed into
    an outer join is the flat join of all the inner
    ends.  Nesting `if` inside `if` merges exactly the
    leaf paths, nothing more. -/
theorem joinMoved_nested_equiv (entry : JoinSnapshot)
    (ends : List JoinSnapshot) :
    JoinEquiv (joinMoved entry [joinMoved entry ends])
      (joinMoved entry ends) := by
  constructor
  · apply joinMoved_least (entry_le_joinMoved _ _)
    intro e he
    simp only [List.mem_singleton] at he
    rw [he]
    exact JoinLe.refl _
  · apply joinMoved_least (entry_le_joinMoved _ _)
    intro e he
    exact (end_le_joinMoved he).trans
      (end_le_joinMoved (List.mem_singleton_self _))

/-- A place is usable after the join exactly when it
    was usable at entry and at the end of every
    alternative: the partial-move join, generalised
    from `placeUsable_join_iff`'s two arms to the
    analyser's entry-plus-ends merge.  A sibling field
    moved on no path stays usable; the whole root is
    usable after the join only if no path moved any
    part of it. -/
theorem placeUsable_joinMoved_iff {entry : JoinSnapshot}
    {ends : List JoinSnapshot} {id : Nat} {p : Place} :
    placeUsable (joinMoved entry ends id).places p =
        true ↔
    placeUsable (entry id).places p = true ∧
      ∀ e ∈ ends,
        placeUsable (e id).places p = true := by
  have usable_iff : ∀ xs : List Place,
      placeUsable xs p = true ↔
      ∀ m ∈ xs, placeAlias m p = false := by
    intro xs
    unfold placeUsable
    rw [Bool.not_eq_true', List.any_eq_false]
    constructor
    · intro h m hm
      cases h' : placeAlias m p with
      | false => rfl
      | true => exact absurd h' (h m hm)
    · intro h m hm h'
      rw [h m hm] at h'
      cases h'
  rw [usable_iff, usable_iff]
  constructor
  · intro h
    refine ⟨fun m hm => h m
      (joinMoved_places_mem.mpr (Or.inl hm)), ?_⟩
    intro e he
    rw [usable_iff]
    exact fun m hm => h m
      (joinMoved_places_mem.mpr (Or.inr ⟨e, he, hm⟩))
  · rintro ⟨hEntry, hEnds⟩ m hm
    rcases joinMoved_places_mem.mp hm with
        hm | ⟨e, he, hm⟩
    · exact hEntry m hm
    · exact (usable_iff _).mp (hEnds e he) m hm

/- ── Reachable ends: terminator-aware exclusion ── -/

/-- One alternative's end state, with whether that
    alternative always returns (and so never reaches
    the join point).  The boolean is the output of the
    C++ `stmt_always_returns`; that recursion itself is
    not mechanized in this layer. -/
structure BranchEnd where
  state : JoinSnapshot
  alwaysReturns : Bool

/-- The end states that reach the join point. -/
def reachableEnds (ends : List BranchEnd) :
    List JoinSnapshot :=
  (ends.filter (fun b => !b.alwaysReturns)).map
    BranchEnd.state

theorem mem_reachableEnds {ends : List BranchEnd}
    {e : JoinSnapshot} :
    e ∈ reachableEnds ends ↔
    ∃ b ∈ ends, b.alwaysReturns = false ∧
      b.state = e := by
  simp [reachableEnds, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨b, ⟨hb, hRet⟩, rfl⟩
    exact ⟨b, hb, by simpa using hRet, rfl⟩
  · rintro ⟨b, hb, hRet, rfl⟩
    exact ⟨b, ⟨hb, by simp [hRet]⟩, rfl⟩

/-- The `if`/`elif`/`else` join: reachable alternative
    ends, plus the not-taken entry path when there is
    no `else`. -/
def ifJoin (entry : JoinSnapshot) (hasElse : Bool)
    (ends : List BranchEnd) : JoinSnapshot :=
  joinMoved entry
    (reachableEnds ends ++
      if hasElse then [] else [entry])

/-- The `probe` join is the same shape, with a wildcard
    arm playing the role of `else`: without one, the
    no-arm-matched entry path joins too. -/
def probeJoin (entry : JoinSnapshot)
    (hasWildcard : Bool) (ends : List BranchEnd) :
    JoinSnapshot :=
  ifJoin entry hasWildcard ends

/-- The loop join (`while`/`for`): the entry state
    (zero iterations) and the body-end state, unless
    the body always returns, in which case only the
    zero-iteration path falls through.  XP3004 guards
    the move inside the body separately; this is the
    state merge after the loop. -/
def loopJoin (entry bodyEnd : JoinSnapshot)
    (bodyReturns : Bool) : JoinSnapshot :=
  joinMoved entry
    (if bodyReturns then [entry] else [entry, bodyEnd])

/-- Exact moved characterisation of the branch join:
    moved after the `if` exactly when moved at entry or
    at the end of some alternative that can fall
    through.  Whether an `else` exists does not change
    the moved facts, because the not-taken path is the
    entry state, already in the bound. -/
theorem ifJoin_moved_iff {entry : JoinSnapshot}
    {hasElse : Bool} {ends : List BranchEnd}
    {id : Nat} :
    (ifJoin entry hasElse ends id).moved = true ↔
    (entry id).moved = true ∨
      ∃ b ∈ ends, b.alwaysReturns = false ∧
        (b.state id).moved = true := by
  unfold ifJoin
  rw [joinMoved_moved_iff]
  constructor
  · rintro (h | ⟨e, he, h⟩)
    · exact Or.inl h
    · rcases List.mem_append.mp he with he | he
      · rcases mem_reachableEnds.mp he with
            ⟨b, hb, hRet, rfl⟩
        exact Or.inr ⟨b, hb, hRet, h⟩
      · cases hasElse with
        | true =>
            change e ∈ ([] : List JoinSnapshot) at he
            cases he
        | false =>
            change e ∈ [entry] at he
            simp only [List.mem_singleton] at he
            rw [he] at h
            exact Or.inl h
  · rintro (h | ⟨b, hb, hRet, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨b.state, ?_, h⟩
      exact List.mem_append.mpr
        (Or.inl (mem_reachableEnds.mpr
          ⟨b, hb, hRet, rfl⟩))

/-- The same exact characterisation for the
    borrow-invalidated flag across a branch join. -/
theorem ifJoin_invalidated_iff {entry : JoinSnapshot}
    {hasElse : Bool} {ends : List BranchEnd}
    {id : Nat} :
    (ifJoin entry hasElse ends id).invalidated = true ↔
    (entry id).invalidated = true ∨
      ∃ b ∈ ends, b.alwaysReturns = false ∧
        (b.state id).invalidated = true := by
  unfold ifJoin
  rw [joinMoved_invalidated_iff]
  constructor
  · rintro (h | ⟨e, he, h⟩)
    · exact Or.inl h
    · rcases List.mem_append.mp he with he | he
      · rcases mem_reachableEnds.mp he with
            ⟨b, hb, hRet, rfl⟩
        exact Or.inr ⟨b, hb, hRet, h⟩
      · cases hasElse with
        | true =>
            change e ∈ ([] : List JoinSnapshot) at he
            cases he
        | false =>
            change e ∈ [entry] at he
            simp only [List.mem_singleton] at he
            rw [he] at h
            exact Or.inl h
  · rintro (h | ⟨b, hb, hRet, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨b.state, ?_, h⟩
      exact List.mem_append.mpr
        (Or.inl (mem_reachableEnds.mpr
          ⟨b, hb, hRet, rfl⟩))

/-- And for moved places across a branch join. -/
theorem ifJoin_places_mem {entry : JoinSnapshot}
    {hasElse : Bool} {ends : List BranchEnd}
    {id : Nat} {p : Place} :
    p ∈ (ifJoin entry hasElse ends id).places ↔
    p ∈ (entry id).places ∨
      ∃ b ∈ ends, b.alwaysReturns = false ∧
        p ∈ (b.state id).places := by
  unfold ifJoin
  rw [joinMoved_places_mem]
  constructor
  · rintro (h | ⟨e, he, h⟩)
    · exact Or.inl h
    · rcases List.mem_append.mp he with he | he
      · rcases mem_reachableEnds.mp he with
            ⟨b, hb, hRet, rfl⟩
        exact Or.inr ⟨b, hb, hRet, h⟩
      · cases hasElse with
        | true =>
            change e ∈ ([] : List JoinSnapshot) at he
            cases he
        | false =>
            change e ∈ [entry] at he
            simp only [List.mem_singleton] at he
            rw [he] at h
            exact Or.inl h
  · rintro (h | ⟨b, hb, hRet, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨b.state, ?_, h⟩
      exact List.mem_append.mpr
        (Or.inl (mem_reachableEnds.mpr
          ⟨b, hb, hRet, rfl⟩))

/-- Terminator awareness, as a theorem: if every
    alternative always returns, the join is the entry
    state — moves on paths that never fall through do
    not poison the code after the branch. -/
theorem ifJoin_all_return_equiv {entry : JoinSnapshot}
    {hasElse : Bool} {ends : List BranchEnd}
    (hAll : ∀ b ∈ ends, b.alwaysReturns = true) :
    JoinEquiv (ifJoin entry hasElse ends) entry := by
  unfold ifJoin
  constructor
  · apply joinMoved_least (JoinLe.refl entry)
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases mem_reachableEnds.mp he with
          ⟨b, hb, hRet, _⟩
      rw [hAll b hb] at hRet
      cases hRet
    · cases hasElse with
      | true =>
          change e ∈ ([] : List JoinSnapshot) at he
          cases he
      | false =>
          change e ∈ [entry] at he
          simp only [List.mem_singleton] at he
          rw [he]
          exact JoinLe.refl entry
  · exact entry_le_joinMoved entry _

/-- One returning alternative beside a fall-through
    alternative that changes nothing: the join is the
    entry state, whatever the returning alternative
    moved. -/
theorem ifJoin_returning_no_poison
    (entry dead : JoinSnapshot) (hasElse : Bool) :
    JoinEquiv
      (ifJoin entry hasElse
        [⟨dead, true⟩, ⟨entry, false⟩]) entry := by
  unfold ifJoin
  constructor
  · apply joinMoved_least (JoinLe.refl entry)
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases mem_reachableEnds.mp he with
          ⟨b, hb, hRet, rfl⟩
      simp only [List.mem_cons,
        List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simp at hRet
      · exact JoinLe.refl entry
    · cases hasElse with
      | true =>
          change e ∈ ([] : List JoinSnapshot) at he
          cases he
      | false =>
          change e ∈ [entry] at he
          simp only [List.mem_singleton] at he
          rw [he]
          exact JoinLe.refl entry
  · exact entry_le_joinMoved entry _

/-- The loop join, exactly: moved after the loop when
    moved at entry, or moved at the body end of a body
    that can fall through. -/
theorem loopJoin_moved_iff {entry bodyEnd : JoinSnapshot}
    {bodyReturns : Bool} {id : Nat} :
    (loopJoin entry bodyEnd bodyReturns id).moved =
        true ↔
    (entry id).moved = true ∨
      (bodyReturns = false ∧
        (bodyEnd id).moved = true) := by
  unfold loopJoin
  rw [joinMoved_moved_iff]
  cases bodyReturns with
  | true =>
      simp only [↓reduceIte, List.mem_singleton]
      constructor
      · rintro (h | ⟨e, rfl, h⟩)
        · exact Or.inl h
        · exact Or.inl h
      · rintro (h | ⟨hRet, -⟩)
        · exact Or.inl h
        · cases hRet
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte,
        List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro (h | ⟨e, (rfl | rfl), h⟩)
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr ⟨trivial, h⟩
      · rintro (h | ⟨-, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨bodyEnd, Or.inr rfl, h⟩

/-- A returning loop body contributes no fall-through
    path: the join is the entry state. -/
theorem loopJoin_returning_equiv
    (entry bodyEnd : JoinSnapshot) :
    JoinEquiv (loopJoin entry bodyEnd true) entry := by
  unfold loopJoin
  simp only [↓reduceIte]
  exact joinMoved_self_equiv entry

/-- The precision limit, stated plainly: a binding
    moved at entry is moved after every join, even if
    every alternative reinitialises it.  Restoring the
    entry state before folding the ends in makes the
    merge monotone in the entry facts; resurrection
    needs a straight-line reinitialisation after the
    join, which the linkage table pins against the
    real analyser. -/
theorem entry_moved_join_moved {entry : JoinSnapshot}
    {ends : List JoinSnapshot} {id : Nat}
    (h : (entry id).moved = true) :
    (joinMoved entry ends id).moved = true :=
  joinMoved_moved_iff.mpr (Or.inl h)

theorem entry_moved_ifJoin_moved {entry : JoinSnapshot}
    {hasElse : Bool} {ends : List BranchEnd} {id : Nat}
    (h : (entry id).moved = true) :
    (ifJoin entry hasElse ends id).moved = true :=
  ifJoin_moved_iff.mpr (Or.inl h)

/-- The exact live side: a binding live at entry and
    moved on no reachable alternative is live after
    the join.  The join rejects a later use exactly
    when some reachable path (or the entry) moved it —
    no more, no less. -/
theorem ifJoin_live_iff {entry : JoinSnapshot}
    {hasElse : Bool} {ends : List BranchEnd}
    {id : Nat} :
    (ifJoin entry hasElse ends id).moved = false ↔
    (entry id).moved = false ∧
      ∀ b ∈ ends, b.alwaysReturns = false →
        (b.state id).moved = false := by
  constructor
  · intro h
    constructor
    · cases hEntry : (entry id).moved with
      | false => rfl
      | true =>
          rw [entry_moved_ifJoin_moved hEntry] at h
          cases h
    · intro b hb hRet
      cases hEnd : (b.state id).moved with
      | false => rfl
      | true =>
          have hMoved :
              (ifJoin entry hasElse ends id).moved =
                true :=
            ifJoin_moved_iff.mpr
              (Or.inr ⟨b, hb, hRet, hEnd⟩)
          rw [hMoved] at h
          cases h
  · rintro ⟨hEntry, hEnds⟩
    cases hJoin :
        (ifJoin entry hasElse ends id).moved with
    | false => rfl
    | true =>
        rcases ifJoin_moved_iff.mp hJoin with
            h | ⟨b, hb, hRet, h⟩
        · rw [hEntry] at h; cases h
        · rw [hEnds b hb hRet] at h; cases h

/- ── Integration with the diagnostic state machine ── -/

/-- The snapshot a checker state presents to the join:
    moved is not-live.  Places and invalidation are not
    carried by `SemaState` (they are the partial-move
    and XP3008 cores' state), so they join as empty and
    false here; the snapshot-level theorems above cover
    the full `MovedState` fields. -/
def snapshotOf (st : SemaState) : JoinSnapshot :=
  fun id =>
    ⟨match semaLookup st id with
     | some b => !b.live
     | none => false, [], false⟩

theorem snapshotOf_moved {st : SemaState} {id : Nat}
    {b : SemaBinding}
    (hLook : semaLookup st id = some b) :
    (snapshotOf st id).moved = !b.live := by
  simp [snapshotOf, hLook]

/-- The checker state after a branch join: every entry
    binding's liveness is ANDed with not-moved in the
    joined snapshot.  Borrows are the entry borrows —
    borrow scope across a branch is the loan core's,
    not this merge's. -/
def branchJoinState (st : SemaState) (hasElse : Bool)
    (ends : List (SemaState × Bool)) : SemaState :=
  { st with
    bindings := st.bindings.map (fun p =>
      (p.1, { p.2 with
        live := p.2.live &&
          !((ifJoin (snapshotOf st) hasElse
              (ends.map (fun e =>
                ⟨snapshotOf e.1, e.2⟩))) p.1).moved })) }

theorem semaLookup_branchJoinState {st : SemaState}
    {hasElse : Bool} {ends : List (SemaState × Bool)}
    {id : Nat} :
    semaLookup (branchJoinState st hasElse ends) id =
    (semaLookup st id).map (fun b =>
      { b with
        live := b.live &&
          !((ifJoin (snapshotOf st) hasElse
              (ends.map (fun e =>
                ⟨snapshotOf e.1, e.2⟩))) id).moved }) := by
  have aux : ∀ bs : List (Nat × SemaBinding),
      (bs.map (fun p =>
        (p.1, { p.2 with
          live := p.2.live &&
            !((ifJoin (snapshotOf st) hasElse
                (ends.map (fun e : SemaState × Bool =>
                  ⟨snapshotOf e.1, e.2⟩))) p.1).moved }))).lookup
          id =
      (bs.lookup id).map (fun b =>
        { b with
          live := b.live &&
            !((ifJoin (snapshotOf st) hasElse
                (ends.map (fun e : SemaState × Bool =>
                  ⟨snapshotOf e.1, e.2⟩))) id).moved }) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons p rest ih =>
        cases p with
        | mk k b =>
            by_cases h : k = id
            · subst h
              simp
            · have hbeq : (id == k) = false := by
                cases hb : (id == k) with
                | false => rfl
                | true =>
                    simp only [beq_iff_eq] at hb
                    exact absurd hb.symm h
              simp only [List.map_cons, List.lookup_cons,
                hbeq]
              exact ih
  exact aux st.bindings

/-- The headline ∀-theorem: reading a binding after a
    branch join is accepted by the diagnostic machine
    exactly when the binding was live at entry and no
    fall-through alternative moved it.  A move on any
    reachable path — then-arm, else-arm, one `probe`
    arm, a loop body modelled as an end state — makes
    the read XP3001; a move confined to an
    always-returning alternative, or reinitialised
    before that alternative ends, does not. -/
theorem branch_join_read_iff {st : SemaState}
    {hasElse : Bool} {ends : List (SemaState × Bool)}
    {id : Nat} {b : SemaBinding}
    (hLook : semaLookup st id = some b) :
    ownDiagStep (branchJoinState st hasElse ends)
        (.read id) =
      .ok (branchJoinState st hasElse ends) ↔
    b.live = true ∧
      ∀ e ∈ ends, e.2 = false →
        ∀ b' : SemaBinding,
          semaLookup e.1 id = some b' →
            b'.live = true := by
  have hJoinLook :
      semaLookup (branchJoinState st hasElse ends) id =
      some { b with
        live := b.live &&
          !((ifJoin (snapshotOf st) hasElse
              (ends.map (fun e =>
                ⟨snapshotOf e.1, e.2⟩))) id).moved } := by
    rw [semaLookup_branchJoinState, hLook]
    rfl
  have hLiveIff :
      (b.live &&
        !((ifJoin (snapshotOf st) hasElse
            (ends.map (fun e =>
              ⟨snapshotOf e.1, e.2⟩))) id).moved) =
        true ↔
      b.live = true ∧
        ∀ e ∈ ends, e.2 = false →
          ∀ b' : SemaBinding,
            semaLookup e.1 id = some b' →
              b'.live = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hLive, hJoin⟩
      refine ⟨hLive, ?_⟩
      intro e he hRet b' hLook'
      have hLiveJoin := ifJoin_live_iff.mp hJoin
      have hEnd := hLiveJoin.2
        ⟨snapshotOf e.1, e.2⟩
        (List.mem_map.mpr ⟨e, he, rfl⟩) hRet
      simp only [] at hEnd
      rw [snapshotOf_moved hLook'] at hEnd
      cases hB' : b'.live with
      | true => rfl
      | false => simp [hB'] at hEnd
    · rintro ⟨hLive, hEnds⟩
      refine ⟨hLive, ?_⟩
      apply ifJoin_live_iff.mpr
      constructor
      · rw [snapshotOf_moved hLook, hLive]
        rfl
      · intro bEnd hbEnd hRet
        rcases List.mem_map.mp hbEnd with
            ⟨e, he, rfl⟩
        simp only [] at hRet ⊢
        cases hLook' : semaLookup e.1 id with
        | none => simp [snapshotOf, hLook']
        | some b' =>
            rw [snapshotOf_moved hLook',
              hEnds e he hRet b' hLook']
            rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · apply hLiveIff.mp
    cases h' : (b.live &&
        !((ifJoin (snapshotOf st) hasElse
            (ends.map (fun e =>
              ⟨snapshotOf e.1, e.2⟩))) id).moved) with
    | true => rfl
    | false =>
        have hErr :
            ownDiagStep (branchJoinState st hasElse ends)
                (.read id) = .error 3001 := by
          simp [ownDiagStep, hJoinLook, h']
        rw [hErr] at h
        cases h
  · have hTrue := hLiveIff.mpr h
    simp [ownDiagStep, hJoinLook, hTrue]

/-- The rejection side, by name: if any fall-through
    alternative ends with the binding moved, the read
    after the join is XP3001 — for every entry state,
    every alternative list, and every position of the
    moving alternative in it. -/
theorem branch_join_read_moved {st : SemaState}
    {hasElse : Bool} {ends : List (SemaState × Bool)}
    {id : Nat} {b : SemaBinding}
    (hLook : semaLookup st id = some b)
    {e : SemaState × Bool} (he : e ∈ ends)
    (hRet : e.2 = false)
    {b' : SemaBinding}
    (hLook' : semaLookup e.1 id = some b')
    (hMoved : b'.live = false) :
    ownDiagStep (branchJoinState st hasElse ends)
        (.read id) = .error 3001 := by
  have hJoinLook :
      semaLookup (branchJoinState st hasElse ends) id =
      some { b with
        live := b.live &&
          !((ifJoin (snapshotOf st) hasElse
              (ends.map (fun e =>
                ⟨snapshotOf e.1, e.2⟩))) id).moved } := by
    rw [semaLookup_branchJoinState, hLook]
    rfl
  have hJoinMoved :
      (ifJoin (snapshotOf st) hasElse
          (ends.map (fun e =>
            ⟨snapshotOf e.1, e.2⟩)) id).moved = true :=
    ifJoin_moved_iff.mpr
      (Or.inr ⟨⟨snapshotOf e.1, e.2⟩,
        List.mem_map.mpr ⟨e, he, rfl⟩, hRet,
        by rw [snapshotOf_moved hLook', hMoved]; rfl⟩)
  have hFalse :
      (b.live &&
        !((ifJoin (snapshotOf st) hasElse
            (ends.map (fun e =>
              ⟨snapshotOf e.1, e.2⟩))) id).moved) =
        false := by
    rw [hJoinMoved]
    simp
  simp [ownDiagStep, hJoinLook, hFalse]

/-- And the entry-moved side in the machine: a binding
    moved before the branch reads as XP3001 after it,
    whatever the alternatives do — reinitialising on
    every path does not resurrect it at the join. -/
theorem branch_join_read_entry_moved {st : SemaState}
    {hasElse : Bool} {ends : List (SemaState × Bool)}
    {id : Nat} {b : SemaBinding}
    (hLook : semaLookup st id = some b)
    (hMoved : b.live = false) :
    ownDiagStep (branchJoinState st hasElse ends)
        (.read id) = .error 3001 := by
  have hJoinLook :
      semaLookup (branchJoinState st hasElse ends) id =
      some { b with
        live := b.live &&
          !((ifJoin (snapshotOf st) hasElse
              (ends.map (fun e =>
                ⟨snapshotOf e.1, e.2⟩))) id).moved } := by
    rw [semaLookup_branchJoinState, hLook]
    rfl
  simp [ownDiagStep, hJoinLook, hMoved]

/- ── Linkage table: join shapes vs the C++ analyser ──

   One row per generated program shape, checked against
   the real C++ analyser by
   `tests/formal/check_join_linkage.py` in
   `make check-formal`: move in one/both/no arm, with
   and without `else`, reinitialised before the arm
   ends, moved before the branch and reinitialised on
   every path, confined to an always-returning arm,
   `elif` and nested arms, `while`/`for` body ends,
   partial-move places across the join, `probe` arms,
   and a borrow invalidated inside one arm.  Codes are
   the exact diagnostic codes emitted, in order. -/
def joinLinkageTable : List (String × List Nat) := [
  ("join:thenOnly", [3001]),
  ("join:thenElse", [3001]),
  ("join:bothArms", [3001]),
  ("join:noArm", []),
  ("join:thenReinit", []),
  ("join:bothReinit", []),
  ("join:premoveReinitBoth", [3001]),
  ("join:returningArm", []),
  ("join:bothReturn", []),
  ("join:elifMiddle", [3001]),
  ("join:nestedInner", [3001]),
  ("join:whileBody", [3004, 3001]),
  ("join:whileReturnBody", [3004]),
  ("join:forBody", [3004, 3001]),
  ("join:partialSibling", []),
  ("join:partialMoved", [3001]),
  ("join:partialWhole", [3001]),
  ("join:probeOneArm", [3001]),
  ("join:probeReturnArm", []),
  ("join:invalidatedArm", [3020])
]

theorem joinLinkageTable_length :
    joinLinkageTable.length = 20 := by decide

theorem joinLinkageTable_keys_nodup :
    (joinLinkageTable.map Prod.fst).Nodup := by decide

/-- Every code the join shapes emit is an ownership
    code, and the table exercises the join-relevant
    ones: XP3001 (moved at the join), XP3004 (loop
    move), XP3020 (loan invalidated in an arm). -/
theorem joinLinkageTable_codes :
    (∀ row ∈ joinLinkageTable, ∀ code ∈ row.2,
      3001 ≤ code ∧ code ≤ 3021) ∧
    (∃ row ∈ joinLinkageTable, 3001 ∈ row.2) ∧
    (∃ row ∈ joinLinkageTable, 3004 ∈ row.2) ∧
    (∃ row ∈ joinLinkageTable, 3020 ∈ row.2) := by
  decide

/-- The table is a function: each key looks up its own
    row, so the linkage script compares one expectation
    per shape. -/
theorem joinLinkageTable_lookup :
    ∀ row ∈ joinLinkageTable,
      joinLinkageTable.lookup row.1 = some row.2 := by
  decide

/-- Worked example in the machine: declare, move in
    the then-arm only, read after the join is XP3001;
    the same move in a returning arm reads fine. -/
example :
    let st : SemaState :=
      ⟨[(1, ⟨.own, true, false, none⟩)], []⟩
    let movedEnd : SemaState :=
      ⟨[(1, ⟨.own, false, false, none⟩)], []⟩
    ownDiagStep
        (branchJoinState st false [(movedEnd, false)])
        (.read 1) = .error 3001 ∧
    ownDiagStep
        (branchJoinState st false
          [(movedEnd, true), (st, false)])
        (.read 1) =
      .ok (branchJoinState st false
        [(movedEnd, true), (st, false)]) := by
  constructor
  · exact branch_join_read_moved rfl
      (List.mem_singleton_self _) rfl rfl rfl
  · exact branch_join_read_iff rfl |>.mpr
      ⟨rfl, by
        intro e he hRet b' hLook'
        simp only [List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp at hRet
        · simp [semaLookup] at hLook'
          rw [← hLook']⟩

end XPhageCore
