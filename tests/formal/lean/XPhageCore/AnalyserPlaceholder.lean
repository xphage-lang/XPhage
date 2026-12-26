/- XPhage formal core — AnalyserPlaceholder: placeholder
   origins and the XP3021 illegal-subset check.
   New layer module; imports the analyser loan layer
   (XP3020 liveness / origin sets) above it. -/

import XPhageCore.AnalyserLoan

namespace XPhageCore

/- ── Analyser placeholder core: XP3021 ───────────────

   Research grounding (ideas in XPhage's own form, no
   code copied): the Polonius loan analysis
   (rust-lang.github.io/polonius, loan and relation
   rules; Matsakis, "Polonius revisited, part 1",
   2023) — a placeholder origin stands for the unknown
   loans behind a function boundary, and a local loan
   flowing into a placeholder is an illegal subset,
   because the placeholder may outlive the local;
   Matsakis, "Non-lexical lifetimes", Rust RFC 2094
   (2017), for the loan/origin vocabulary the loan
   layer already uses; Jung et al., "RustBelt:
   Securing the Foundations of the Rust Programming
   Language", POPL 2018 — a borrow handed across a
   boundary must remain valid for the boundary's whole
   validity interval, which a borrow of frame-local
   storage cannot; Weiss et al., "Oxide: The Essence
   of Rust", arXiv:1903.00982 — the source-level
   discipline.  Pnueli, Siegel & Singerman, TACAS
   1998, grounds the linkage table below, as in the
   join and loan layers.

   Why this gap, and why it is honestly provable: the
   loan layer left placeholder origins / XP3021 (and
   lambda capture regions) in the C++ solver's front
   half.  Reading `loan_liveness.cpp`, the XP3021
   decision itself is not entangled with name
   resolution or summaries: once the front half has
   built the subset-edge graph and recorded flow
   sites, the check is a pure graph predicate — some
   origin in the subset closure of the flowing value
   is a local, borrowed place — plus two emission
   rules (suppress where XP3005 already reports the
   same line; report each (line, placeholder) pair
   once).  That is exactly the shape mechanized here,
   over the loan layer's `OriginReaches` closure.
   Lambda capture regions, by contrast, are entangled
   with scope walking and capture snapshots in the
   same file, so they stay for a later chunk.

   What this layer adds: origin classification as the
   solver computes it (`classifyOrigin`: local +
   borrowed + named place is the illegal class; a
   direct local place with `borrowed = false` is not
   — returning it is XP3005's report, and XP3021 is
   suppressed on that line); the illegal-flow
   predicate `illegalFlow` (a local-borrowed origin
   reaches the flowing value's origin through subset
   edges); conditional origins into a fresh origin
   (`illegalFlow_fresh_iff`: illegal exactly when one
   branch source is, or the fresh origin already
   was); flow-site recording (`recordFlow`: a value
   adding no subset edge — a plain copy, an unknown
   call — records no site and is never judged); and
   emission `emit3021` with the XP3005 same-line
   suppression and (line, placeholder) dedup.

   Headline facts, proved for every graph and site
   list: placeholder-to-placeholder flow and plain
   copies are legal (no local-borrowed origin
   reachable, no XP3021); a local loan is illegal
   directly, through a reborrow chain, and through a
   conditional origin when any branch is local;
   illegality is monotone in edges and in the
   classification; every emitted site is a recorded,
   illegal, unsuppressed site; emission is complete
   for the first illegal unsuppressed site of each
   (line, placeholder) key; emitted keys are
   duplicate-free; and a fully suppressed or fully
   legal site list emits nothing.

   Honest scope: the subset graph, the classification
   of each origin, which expressions record a flow
   site (return / assignment / store / storing-callee
   summary / self), the XP3005 line set, and the
   boolean illegality oracle fed to emission are
   inputs from the C++ solver's front half — name
   resolution, scopes/shadowing, callee summaries,
   place-suffix construction and lambda capture
   regions are not mechanized here; subset edges are
   body-wide, as in the solver, not per-point as in
   MIR Polonius.  The bridge theorem
   (`mem_emit3021_illegalFlow`) ties emission back to
   the graph predicate whenever the oracle agrees
   with it.  The linkage table ties generated program
   shapes to the real C++ analyser; that is a corpus
   differential over those shapes, not a refinement
   proof over all programs.  Not a whole-language or
   Rust-level claim; the limitations section stays. -/

/-- How the solver classifies an origin for XP3021.
    `localBorrowed` is the illegal class: a place
    rooted at a local binding, reached through a loan
    or a call (`borrowed`), with a display name.
    `placeholder` stands for the unknown loans behind
    a `ref`/`mut_ref` parameter, `self`, or a borrow
    return.  `other` is everything else: a global or
    parameter place, a plain copy of a local place
    (not borrowed), a fresh anonymous origin. -/
inductive OriginClass where
  | localBorrowed | placeholder | other
  deriving DecidableEq, Repr

/-- The solver's classification, from its origin
    flags: `local && borrowed && display` non-empty
    is the illegal class, checked before the
    placeholder flag exactly as in the closure walk
    in `loan_liveness.cpp`. -/
def classifyOrigin (isLocal borrowed hasDisplay
    isPlaceholder : Bool) : OriginClass :=
  if isLocal && borrowed && hasDisplay then
    .localBorrowed
  else if isPlaceholder then .placeholder
  else .other

theorem classifyOrigin_localBorrowed_iff
    {isLocal borrowed hasDisplay isPlaceholder : Bool} :
    classifyOrigin isLocal borrowed hasDisplay
        isPlaceholder = .localBorrowed ↔
      isLocal = true ∧ borrowed = true ∧
        hasDisplay = true := by
  unfold classifyOrigin
  cases isLocal <;> cases borrowed <;>
    cases hasDisplay <;> cases isPlaceholder <;> simp

/-- A direct local place is not the illegal class:
    `record_flow` enters the flowing expression with
    `borrowed = false`, so returning a local place
    itself is XP3005's report, not XP3021's.  The
    same place reached through a loan or a call
    (`borrowed = true`) is the illegal class. -/
theorem classifyOrigin_direct_local
    {hasDisplay isPlaceholder : Bool} :
    classifyOrigin true false hasDisplay
        isPlaceholder ≠ .localBorrowed := by
  intro h
  rw [classifyOrigin_localBorrowed_iff] at h
  simp at h

theorem classifyOrigin_through_loan
    {isPlaceholder : Bool} :
    classifyOrigin true true true isPlaceholder =
      .localBorrowed := by
  rw [classifyOrigin_localBorrowed_iff]
  exact ⟨rfl, rfl, rfl⟩

/-- A placeholder, a global, or a plain copy never
    classifies as the illegal class on its own. -/
theorem classifyOrigin_placeholder
    {borrowed hasDisplay : Bool} :
    classifyOrigin false borrowed hasDisplay true =
      .placeholder := by
  unfold classifyOrigin
  simp

/- ── The illegal-flow predicate ────────────────────── -/

/-- A value flowing into a placeholder is an illegal
    subset when some local-borrowed origin reaches
    the value's origin through subset edges — the
    solver's closure walk from the flow site's fresh
    origin, following edges backwards.  `origin` is
    that fresh origin; the placeholder itself is the
    edge target beyond it and plays no part in the
    predicate, which is why every sink (return,
    assignment, store, storing callee, self) is
    judged by the same rule. -/
def illegalFlow (classOf : Nat → OriginClass)
    (edges : List (Nat × Nat)) (origin : Nat) : Prop :=
  ∃ p, classOf p = .localBorrowed ∧
    OriginReaches edges p origin

/-- A local loan flowing directly: the origin
    itself is local-borrowed. -/
theorem illegalFlow_self {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)} {p : Nat}
    (h : classOf p = .localBorrowed) :
    illegalFlow classOf edges p :=
  ⟨p, h, .refl p⟩

/-- Illegality flows along a subset edge: a reborrow
    of an illegal origin, or a conditional origin
    fed by one, is illegal at the target. -/
theorem illegalFlow_step {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)} {a b : Nat}
    (h : illegalFlow classOf edges a)
    (hedge : (a, b) ∈ edges) :
    illegalFlow classOf edges b := by
  obtain ⟨p, hp, hr⟩ := h
  exact ⟨p, hp, hr.trans (.step hedge (.refl b))⟩

/-- Adding subset edges can only add illegal flows,
    never remove one — the conservative direction of
    the closure. -/
theorem illegalFlow_mono_edges
    {classOf : Nat → OriginClass}
    {edges edges' : List (Nat × Nat)} {origin : Nat}
    (hsub : ∀ e ∈ edges, e ∈ edges')
    (h : illegalFlow classOf edges origin) :
    illegalFlow classOf edges' origin := by
  obtain ⟨p, hp, hr⟩ := h
  exact ⟨p, hp, hr.mono_edges hsub⟩

/-- Reclassifying more origins as local-borrowed can
    only add illegal flows. -/
theorem illegalFlow_mono_class
    {classOf classOf' : Nat → OriginClass}
    {edges : List (Nat × Nat)} {origin : Nat}
    (hmono : ∀ p, classOf p = .localBorrowed →
      classOf' p = .localBorrowed)
    (h : illegalFlow classOf edges origin) :
    illegalFlow classOf' edges origin := by
  obtain ⟨p, hp, hr⟩ := h
  exact ⟨p, hmono p hp, hr⟩

/-- No local-borrowed origin in the closure, no
    XP3021: the exact legality condition. -/
theorem not_illegalFlow_of_no_localBorrowed
    {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)} {origin : Nat}
    (h : ∀ p, OriginReaches edges p origin →
      classOf p ≠ .localBorrowed) :
    ¬ illegalFlow classOf edges origin := by
  rintro ⟨p, hp, hr⟩
  exact h p hr hp

/-- Placeholder-to-placeholder flow is legal: when
    every origin that can reach the flowing value is
    a placeholder (a borrow of one parameter stored
    into another, or returned), nothing is illegal.
    The same holds for plain copies and globals,
    whose origins classify `other`. -/
theorem not_illegalFlow_of_all_placeholder
    {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)} {origin : Nat}
    (h : ∀ p, OriginReaches edges p origin →
      classOf p = .placeholder) :
    ¬ illegalFlow classOf edges origin :=
  not_illegalFlow_of_no_localBorrowed
    (fun p hr hlb => by
      rw [h p hr] at hlb; cases hlb)

theorem not_illegalFlow_of_all_other
    {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)} {origin : Nat}
    (h : ∀ p, OriginReaches edges p origin →
      classOf p = .other) :
    ¬ illegalFlow classOf edges origin :=
  not_illegalFlow_of_no_localBorrowed
    (fun p hr hlb => by
      rw [h p hr] at hlb; cases hlb)

/- ── Conditional origins into a fresh origin ───────── -/

/-- Reachability into a fresh origin fed by one
    subset edge per branch source decomposes: the
    reaching origin already reached a branch source,
    or it already reached the fresh origin.  This is
    the graph fact behind conditional origins
    (`pick(c, r, y)` flowing into a placeholder). -/
theorem originReaches_fresh_sources
    {edges : List (Nat × Nat)} {sources : List Nat}
    {fresh p : Nat}
    (h : OriginReaches
      (edges ++ sources.map (fun s => (s, fresh)))
      p fresh) :
    (∃ s ∈ sources, OriginReaches edges p s) ∨
      OriginReaches edges p fresh := by
  have aux : ∀ {p q : Nat},
      OriginReaches
        (edges ++ sources.map (fun s => (s, fresh)))
        p q → q = fresh →
      (∃ s ∈ sources, OriginReaches edges p s) ∨
        OriginReaches edges p fresh := by
    intro p q h
    induction h with
    | refl =>
        intro hq
        subst hq
        exact Or.inr (.refl _)
    | @step a b _ hedge _ ih =>
        intro hq
        rcases List.mem_append.mp hedge with
          hedge | hedge
        · rcases ih hq with ⟨s, hs, hr⟩ | hr
          · exact Or.inl ⟨s, hs, .step hedge hr⟩
          · exact Or.inr (.step hedge hr)
        · rcases List.mem_map.mp hedge with
            ⟨s, hs, hpair⟩
          have ha : a = s := by
            have := congrArg Prod.fst hpair
            simpa using this.symm
          exact Or.inl ⟨a, by rw [ha]; exact hs,
            .refl a⟩
  exact aux h rfl

/-- Illegality at a set of branch sources: some
    source is already an illegal flow. -/
def illegalFromSeeds (classOf : Nat → OriginClass)
    (edges : List (Nat × Nat)) (seeds : List Nat) :
    Prop :=
  ∃ s ∈ seeds, illegalFlow classOf edges s

theorem illegalFromSeeds_nil
    {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)} :
    ¬ illegalFromSeeds classOf edges [] := by
  rintro ⟨s, hs, _⟩
  cases hs

/-- Conditional origin is union, exactly: seeding
    from two branches is illegal precisely when
    either branch is.  One local branch poisons the
    conditional; two placeholder branches stay legal
    — the `placeholder:condStore*` linkage rows. -/
theorem illegalFromSeeds_append_iff
    {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)} {xs ys : List Nat} :
    illegalFromSeeds classOf edges (xs ++ ys) ↔
    illegalFromSeeds classOf edges xs ∨
      illegalFromSeeds classOf edges ys := by
  constructor
  · rintro ⟨s, hs, h⟩
    rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, List.mem_append.mpr (Or.inl hs), h⟩
    · exact ⟨s, List.mem_append.mpr (Or.inr hs), h⟩

theorem illegalFromSeeds_flatMap_iff
    {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)}
    {branchSeeds : List (List Nat)} :
    illegalFromSeeds classOf edges
        (branchSeeds.flatMap id) ↔
    ∃ bs ∈ branchSeeds,
      illegalFromSeeds classOf edges bs := by
  constructor
  · rintro ⟨s, hs, h⟩
    rcases List.mem_flatMap.mp hs with ⟨bs, hbs, hs⟩
    exact ⟨bs, hbs, s, hs, h⟩
  · rintro ⟨bs, hbs, s, hs, h⟩
    exact ⟨s, List.mem_flatMap.mpr ⟨bs, hbs, hs⟩, h⟩

/-- The fresh-origin rule, exactly: after wiring one
    subset edge per branch source into a fresh origin
    (what `record_flow` plus a conditional-origin
    call builds), flow at the fresh origin is illegal
    precisely when a branch source already was, or
    the fresh origin already was before wiring.  For
    a genuinely fresh origin the second disjunct is
    the direct-local case, excluded by
    `classifyOrigin_direct_local` plus no incoming
    edges, leaving branch union alone. -/
theorem illegalFlow_fresh_iff
    {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)} {sources : List Nat}
    {fresh : Nat} :
    illegalFlow classOf
        (edges ++ sources.map (fun s => (s, fresh)))
        fresh ↔
    illegalFromSeeds classOf edges sources ∨
      illegalFlow classOf edges fresh := by
  constructor
  · rintro ⟨p, hp, hr⟩
    rcases originReaches_fresh_sources hr with
      ⟨s, hs, hrs⟩ | hr
    · exact Or.inl ⟨s, hs, p, hp, hrs⟩
    · exact Or.inr ⟨p, hp, hr⟩
  · rintro (⟨s, hs, h⟩ | h)
    · exact illegalFlow_step
        (illegalFlow_mono_edges
          (fun e he => List.mem_append.mpr (Or.inl he)) h)
        (List.mem_append.mpr (Or.inr
          (List.mem_map.mpr ⟨s, hs, rfl⟩)))
    · exact illegalFlow_mono_edges
        (fun e he => List.mem_append.mpr (Or.inl he)) h

/- ── Flow sites and emission ───────────────────────── -/

/-- Where a value flows into a placeholder: returned
    from a borrow-return pulse, assigned into a
    parameter place, stored through a placeholder
    receiver (`x.push(r)`, `x.held = r`), handed to a
    callee whose summary stores/escapes that
    parameter, or assigned into `self`.  The check
    is the same for every sink; the sink is carried
    for the diagnostic message only. -/
inductive PlaceholderSink where
  | returnSink | assignSink | storeSink | callSink
  | selfSink
  deriving DecidableEq, Repr

/-- One recorded flow into a placeholder: the fresh
    origin of the flowing value, the placeholder it
    flows into, and the site line.  Dedup and XP3005
    suppression are keyed on `(line, placeholder)`,
    as in the solver. -/
structure FlowSite where
  fromOrigin : Nat
  placeholder : Nat
  line : Nat
  sink : PlaceholderSink
  deriving DecidableEq, Repr

/-- The dedup key of a flow site. -/
def FlowSite.key (s : FlowSite) : Nat × Nat :=
  (s.line, s.placeholder)

/-- Recording a flow: `record_flow` only records a
    site when the flowing expression actually added
    a subset edge.  A plain copy or an unknown call
    adds none, records nothing, and is never judged
    — escaping a plain copy stays legal. -/
def recordFlow (hasFlow : Bool) (s : FlowSite) :
    Option FlowSite :=
  if hasFlow then some s else none

theorem recordFlow_no_flow (s : FlowSite) :
    recordFlow false s = none := rfl

theorem recordFlow_flow (s : FlowSite) :
    recordFlow true s = some s := rfl

/-- Emission, as the solver runs it: walk the flow
    sites in order, report a site when its flow is
    illegal, its line is not already reported by
    XP3005 (same file, same line — the line set is
    the front half's input here), and its
    `(line, placeholder)` key was not already
    reported.  `illegal` is the boolean oracle for
    `illegalFlow` at a site's fresh origin, tied
    back to the graph predicate by
    `mem_emit3021_illegalFlow`. -/
def emit3021Go (illegal : Nat → Bool)
    (xp3005Lines : List Nat)
    (reported : List (Nat × Nat)) :
    List FlowSite → List FlowSite
  | [] => []
  | s :: rest =>
      if illegal s.fromOrigin &&
          !xp3005Lines.contains s.line &&
          !reported.contains s.key then
        s :: emit3021Go illegal xp3005Lines
          (s.key :: reported) rest
      else
        emit3021Go illegal xp3005Lines reported rest

/-- Emission from a clean slate. -/
def emit3021 (illegal : Nat → Bool)
    (xp3005Lines : List Nat) (sites : List FlowSite) :
    List FlowSite :=
  emit3021Go illegal xp3005Lines [] sites

private theorem emit3021Go_cond {illegal : Nat → Bool}
    {xp3005Lines : List Nat}
    {reported : List (Nat × Nat)} {s : FlowSite}
    (h : (illegal s.fromOrigin &&
        !xp3005Lines.contains s.line &&
        !reported.contains s.key) = true) :
    illegal s.fromOrigin = true ∧
      s.line ∉ xp3005Lines ∧ s.key ∉ reported := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1,
    by simpa [List.contains_eq_mem] using h.1.2,
    by simpa [List.contains_eq_mem] using h.2⟩

/-- Soundness of emission: every reported site was
    recorded, is illegal, is not XP3005-suppressed,
    and its key was not reported before it. -/
theorem mem_emit3021Go {illegal : Nat → Bool}
    {xp3005Lines : List Nat}
    {reported : List (Nat × Nat)}
    {sites : List FlowSite} {s : FlowSite}
    (h : s ∈ emit3021Go illegal xp3005Lines
      reported sites) :
    s ∈ sites ∧ illegal s.fromOrigin = true ∧
      s.line ∉ xp3005Lines ∧ s.key ∉ reported := by
  induction sites generalizing reported with
  | nil => cases h
  | cons t rest ih =>
      by_cases hcond : (illegal t.fromOrigin &&
          !xp3005Lines.contains t.line &&
          !reported.contains t.key) = true
      · rw [emit3021Go, ite_eq_left hcond] at h
        rcases List.mem_cons.mp h with rfl | h
        · obtain ⟨h1, h2, h3⟩ := emit3021Go_cond hcond
          exact ⟨List.mem_cons_self, h1, h2, h3⟩
        · obtain ⟨hmem, h1, h2, h3⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ hmem, h1, h2,
            fun hk => h3 (List.mem_cons_of_mem _ hk)⟩
      · rw [emit3021Go, ite_eq_right hcond] at h
        obtain ⟨hmem, h1, h2, h3⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hmem, h1, h2, h3⟩

theorem mem_emit3021 {illegal : Nat → Bool}
    {xp3005Lines : List Nat} {sites : List FlowSite}
    {s : FlowSite}
    (h : s ∈ emit3021 illegal xp3005Lines sites) :
    s ∈ sites ∧ illegal s.fromOrigin = true ∧
      s.line ∉ xp3005Lines :=
  let ⟨h1, h2, h3, _⟩ := mem_emit3021Go h
  ⟨h1, h2, h3⟩

/-- The bridge back to the graph predicate: when the
    oracle agrees with `illegalFlow`, every emitted
    site really is an illegal subset — a
    local-borrowed origin reaches its fresh origin. -/
theorem mem_emit3021_illegalFlow
    {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)}
    {illegal : Nat → Bool} {xp3005Lines : List Nat}
    {sites : List FlowSite} {s : FlowSite}
    (horacle : ∀ n, illegal n = true ↔
      illegalFlow classOf edges n)
    (h : s ∈ emit3021 illegal xp3005Lines sites) :
    illegalFlow classOf edges s.fromOrigin ∧
      s.line ∉ xp3005Lines := by
  obtain ⟨_, h1, h2⟩ := mem_emit3021 h
  exact ⟨(horacle _).mp h1, h2⟩

/-- Emitted keys are duplicate-free and disjoint from
    what was already reported: each
    `(line, placeholder)` pair is reported at most
    once, however many illegal sites share it.  Two
    call sites on one line still report twice in the
    solver, because each storing call mints a fresh
    placeholder — different keys, as the linkage
    table pins. -/
theorem emit3021Go_keys_nodup {illegal : Nat → Bool}
    {xp3005Lines : List Nat}
    {reported : List (Nat × Nat)}
    (sites : List FlowSite) :
    ((emit3021Go illegal xp3005Lines reported
        sites).map FlowSite.key).Nodup ∧
    ∀ k ∈ (emit3021Go illegal xp3005Lines reported
        sites).map FlowSite.key, k ∉ reported := by
  induction sites generalizing reported with
  | nil => exact ⟨List.nodup_nil, fun k hk => by cases hk⟩
  | cons t rest ih =>
      by_cases hcond : (illegal t.fromOrigin &&
          !xp3005Lines.contains t.line &&
          !reported.contains t.key) = true
      · rw [emit3021Go, ite_eq_left hcond]
        obtain ⟨hnd, hdisj⟩ := ih (reported :=
          t.key :: reported)
        constructor
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hk => hdisj _ hk
            (List.mem_cons_self), hnd⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact (emit3021Go_cond hcond).2.2
          · exact fun hkr => hdisj k hk
              (List.mem_cons_of_mem _ hkr)
      · rw [emit3021Go, ite_eq_right hcond]
        exact ih

theorem emit3021_keys_nodup {illegal : Nat → Bool}
    {xp3005Lines : List Nat} (sites : List FlowSite) :
    ((emit3021 illegal xp3005Lines sites).map
      FlowSite.key).Nodup :=
  (emit3021Go_keys_nodup sites).1

/-- Completeness of emission: the first illegal,
    unsuppressed site of its key is always reported.
    Earlier sites may share the key only by being
    legal or suppressed themselves. -/
theorem mem_emit3021Go_of_first {illegal : Nat → Bool}
    {xp3005Lines : List Nat} {s : FlowSite}
    (hillegal : illegal s.fromOrigin = true)
    (hunsupp : s.line ∉ xp3005Lines) :
    ∀ (pre : List FlowSite) (post : List FlowSite)
      (reported : List (Nat × Nat)),
      (∀ t ∈ pre, t.key ≠ s.key ∨
        illegal t.fromOrigin = false ∨
        t.line ∈ xp3005Lines) →
      s.key ∉ reported →
      s ∈ emit3021Go illegal xp3005Lines reported
        (pre ++ s :: post) := by
  intro pre
  induction pre with
  | nil =>
      intro post reported _ hkey
      rw [List.nil_append, emit3021Go]
      have hcond : (illegal s.fromOrigin &&
          !xp3005Lines.contains s.line &&
          !reported.contains s.key) = true := by
        simp [hillegal, List.contains_eq_mem, hunsupp,
          hkey]
      rw [ite_eq_left hcond]
      exact List.mem_cons_self
  | cons t pre ih =>
      intro post reported hpre hkey
      rw [List.cons_append, emit3021Go]
      by_cases hcond : (illegal t.fromOrigin &&
          !xp3005Lines.contains t.line &&
          !reported.contains t.key) = true
      · rw [ite_eq_left hcond]
        apply List.mem_cons_of_mem
        apply ih post (t.key :: reported)
        · intro u hu
          exact hpre u (List.mem_cons_of_mem _ hu)
        · obtain ⟨ht1, ht2, -⟩ := emit3021Go_cond hcond
          intro hk
          rcases List.mem_cons.mp hk with hk | hk
          · rcases hpre t (List.mem_cons_self) with
              hne | hfalse | hsupp
            · exact hne hk.symm
            · rw [ht1] at hfalse; cases hfalse
            · exact ht2 hsupp
          · exact hkey hk
      · rw [ite_eq_right hcond]
        apply ih post reported
        · intro u hu
          exact hpre u (List.mem_cons_of_mem _ hu)
        · exact hkey

/-- Completeness from a clean slate, with the oracle
    tied to the graph predicate: a recorded site
    whose flow is an illegal subset, not suppressed
    by XP3005, and first of its key, is reported. -/
theorem mem_emit3021_of_illegalFlow
    {classOf : Nat → OriginClass}
    {edges : List (Nat × Nat)}
    {illegal : Nat → Bool} {xp3005Lines : List Nat}
    {pre post : List FlowSite} {s : FlowSite}
    (horacle : ∀ n, illegal n = true ↔
      illegalFlow classOf edges n)
    (hflow : illegalFlow classOf edges s.fromOrigin)
    (hunsupp : s.line ∉ xp3005Lines)
    (hfirst : ∀ t ∈ pre, t.key ≠ s.key ∨
      ¬ illegalFlow classOf edges t.fromOrigin ∨
      t.line ∈ xp3005Lines) :
    s ∈ emit3021 illegal xp3005Lines
      (pre ++ s :: post) := by
  apply mem_emit3021Go_of_first
    ((horacle _).mpr hflow) hunsupp pre post []
  · intro t ht
    rcases hfirst t ht with h | h | h
    · exact Or.inl h
    · right; left
      cases hbool : illegal t.fromOrigin with
      | false => rfl
      | true => exact absurd ((horacle _).mp hbool) h
    · exact Or.inr (Or.inr h)
  · simp

/-- Suppression is exact: when XP3005 already
    reports every site's line, XP3021 emits nothing,
    however illegal the flows — the return-of-local
    shapes in the linkage table. -/
theorem emit3021Go_eq_nil_of_all_suppressed
    {illegal : Nat → Bool} {xp3005Lines : List Nat}
    {reported : List (Nat × Nat)}
    {sites : List FlowSite}
    (h : ∀ s ∈ sites, s.line ∈ xp3005Lines) :
    emit3021Go illegal xp3005Lines reported sites =
      [] := by
  induction sites generalizing reported with
  | nil => rfl
  | cons t rest ih =>
      rw [emit3021Go]
      have hcond : ¬ (illegal t.fromOrigin &&
          !xp3005Lines.contains t.line &&
          !reported.contains t.key) = true := by
        simp [List.contains_eq_mem,
          h t (List.mem_cons_self)]
      rw [ite_eq_right hcond]
      exact ih (fun s hs =>
        h s (List.mem_cons_of_mem _ hs))

/-- Legality is exact: when no site's flow is
    illegal — placeholder-to-placeholder, plain
    copies — XP3021 emits nothing. -/
theorem emit3021Go_eq_nil_of_all_legal
    {illegal : Nat → Bool} {xp3005Lines : List Nat}
    {reported : List (Nat × Nat)}
    {sites : List FlowSite}
    (h : ∀ s ∈ sites, illegal s.fromOrigin = false) :
    emit3021Go illegal xp3005Lines reported sites =
      [] := by
  induction sites generalizing reported with
  | nil => rfl
  | cons t rest ih =>
      rw [emit3021Go]
      have hcond : ¬ (illegal t.fromOrigin &&
          !xp3005Lines.contains t.line &&
          !reported.contains t.key) = true := by
        simp [h t (List.mem_cons_self)]
      rw [ite_eq_right hcond]
      exact ih (fun s hs =>
        h s (List.mem_cons_of_mem _ hs))

/-- Emission never invents sites: at most one report
    per recorded site. -/
theorem emit3021Go_length_le {illegal : Nat → Bool}
    {xp3005Lines : List Nat}
    {reported : List (Nat × Nat)}
    (sites : List FlowSite) :
    (emit3021Go illegal xp3005Lines reported
      sites).length ≤ sites.length := by
  induction sites generalizing reported with
  | nil => exact Nat.le_refl 0
  | cons t rest ih =>
      rw [emit3021Go]
      by_cases hcond : (illegal t.fromOrigin &&
          !xp3005Lines.contains t.line &&
          !reported.contains t.key) = true
      · rw [ite_eq_left hcond]
        simp only [List.length_cons]
        exact Nat.succ_le_succ ih
      · rw [ite_eq_right hcond]
        simp only [List.length_cons]
        exact Nat.le_succ_of_le ih

/-- Dedup, concretely: two illegal sites with the
    same key report once; the same flow into two
    placeholders on one line reports twice. -/
example :
    emit3021 (fun _ => true) []
        [⟨0, 1, 5, .assignSink⟩,
         ⟨0, 1, 5, .assignSink⟩] =
      [⟨0, 1, 5, .assignSink⟩] ∧
    (emit3021 (fun _ => true) []
        [⟨0, 1, 5, .assignSink⟩,
         ⟨0, 2, 5, .assignSink⟩]).length = 2 ∧
    emit3021 (fun _ => true) [5]
        [⟨0, 1, 5, .returnSink⟩] = [] := by
  decide

/- ── Linkage table: placeholder shapes vs C++ ────────

   One row per generated program shape, checked
   against the real C++ analyser by
   `tests/formal/check_placeholder_linkage.py` in
   `make check-formal`: a local loan, a parameter
   borrow and a plain copy flowing into each sink
   (assignment into a parameter, store into a
   parameter field, storing callee, push through a
   placeholder receiver, `self`, borrow return), a
   reborrow chain, a conditional origin with one
   local branch and with two parameter branches, an
   escaping call between the loan and the sink,
   XP3005 suppression on return shapes, and dedup
   (same line and placeholder once; two lines, two
   placeholders, or two storing calls on one line
   twice).  Codes are the exact diagnostic codes
   emitted, in order. -/
def placeholderLinkageTable :
    List (String × List Nat) := [
  ("placeholder:assignLocal", [3021]),
  ("placeholder:assignParam", []),
  ("placeholder:assignCopy", []),
  ("placeholder:storeFieldLocal", [3021]),
  ("placeholder:storeFieldParam", []),
  ("placeholder:storeFieldCopy", []),
  ("placeholder:callStoreLocal", [3021]),
  ("placeholder:callStoreParam", []),
  ("placeholder:callStoreCopy", []),
  ("placeholder:callReadLocal", []),
  ("placeholder:pushLocal", [3021]),
  ("placeholder:pushParam", []),
  ("placeholder:pushCopy", []),
  ("placeholder:selfLocal", [3021]),
  ("placeholder:selfParam", []),
  ("placeholder:returnLocalLoan", [3005]),
  ("placeholder:returnParam", []),
  ("placeholder:returnLocalPlace", [3005]),
  ("placeholder:returnCondLocalParam", [3005]),
  ("placeholder:returnCondParamParam", []),
  ("placeholder:reborrowStore", [3021]),
  ("placeholder:paramReborrowStore", []),
  ("placeholder:condStoreLocal", [3021]),
  ("placeholder:condStoreParams", []),
  ("placeholder:escapeThroughCallLocal", [3021]),
  ("placeholder:dedupSameLine", [3021]),
  ("placeholder:dedupTwoLines", [3021, 3021]),
  ("placeholder:twoPlaceholdersSameLine",
    [3021, 3021]),
  ("placeholder:twoCallSitesSameLine", [3021, 3021])
]

theorem placeholderLinkageTable_length :
    placeholderLinkageTable.length = 29 := by decide

theorem placeholderLinkageTable_keys_nodup :
    (placeholderLinkageTable.map Prod.fst).Nodup := by
  decide

/-- Every code the placeholder shapes emit is XP3021,
    the XP3005 suppression case, or nothing, and all
    three outcomes occur: the table exercises the
    illegal subset, the legal placeholder-to-
    placeholder and plain-copy flows, and the
    suppressed return. -/
theorem placeholderLinkageTable_codes :
    (∀ row ∈ placeholderLinkageTable,
      ∀ code ∈ row.2, code = 3021 ∨ code = 3005) ∧
    (∃ row ∈ placeholderLinkageTable, 3021 ∈ row.2) ∧
    (∃ row ∈ placeholderLinkageTable, 3005 ∈ row.2) ∧
    (∃ row ∈ placeholderLinkageTable, row.2 = []) := by
  decide

theorem placeholderLinkageTable_lookup :
    ∀ row ∈ placeholderLinkageTable,
      placeholderLinkageTable.lookup row.1 =
        some row.2 := by
  decide

end XPhageCore
