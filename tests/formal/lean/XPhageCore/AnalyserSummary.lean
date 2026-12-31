/- XPhage formal core — AnalyserSummary: callee
   summaries and their fixpoint.
   New layer module; imports the analyser scope
   layer (name resolution) above it. -/

import XPhageCore.AnalyserScope

namespace XPhageCore

/- ── Analyser summary core: callee summaries ────────

   Research grounding (ideas in XPhage's own form, no
   code copied): Sharir & Pnueli, "Two Approaches to
   Interprocedural Data Flow Analysis", in Muchnick
   & Jones (eds.), Program Flow Analysis: Theory and
   Applications, Prentice-Hall, 1981 — the functional
   approach: a procedure is summarised once as a
   relation between entry facts and exit facts, and
   the summary is applied at every call site, which
   is the shape `PulseSummary` takes (return-borrow
   sources, mutated / escaped / stored / moved
   parameters, self effects, allocation and
   unknown-boundary flags, all parameter-indexed so
   one summary serves every caller).  Cousot &
   Cousot, "Abstract Interpretation: A Unified
   Lattice Model for Static Analysis of Programs by
   Construction or Approximation of Fixpoints",
   POPL 1977 — summaries only grow, so iteration
   from the bottom summary ascends to the least
   fixpoint of the summary equations, and that least
   solution is the precise one: a fact is in it
   exactly when some finite chain of body facts and
   call propagations derives it, never merely
   because a cycle could sustain it.  Reps, Horwitz
   & Sagiv, "Precise Interprocedural Dataflow
   Analysis via Graph Reachability", POPL 1995 —
   for finite distributive subset problems the
   summary solution is reachability along
   realizable paths; here each derived summary fact
   is witnessed by a finite derivation through call
   sites, the same finite-witness content in this
   fragment's own form.  Tofte & Talpin, "Region
   Inference in Polymorphic Languages", TOPLAS
   1998 (and Talpin & Jouvelot, JFP 1992), grounds
   the region reading of the store/return facts and
   generalisation over mutually recursive pulses,
   as already cited in `summaries.cpp`.  Pnueli,
   Siegel & Singerman, TACAS 1998, grounds the
   linkage table below, as in the join, loan,
   placeholder and scope layers.

   Why this gap, and why it is honestly provable:
   the scope layer left callee summaries,
   place-suffix construction and lambda capture
   regions unmechanized.  Of those, summaries are
   the next foundation: the loan and placeholder
   layers consume `return_param_sources` and the
   storing-callee facts as inputs, and lambda
   capture regions are themselves summaries
   (`lambda_region_summary`, the closure-return and
   stores-via-closure fields) built on top of the
   pulse summary vocabulary, so mechanizing lambda
   capture first would mechanize a client before
   its interface.  Reading `summaries.cpp`, the
   monotone fragment of `PulseSummary` — the
   parameter-indexed sets and the boolean flags —
   is a pure equation system: each body contributes
   direct facts, each call site propagates callee
   facts to caller facts through the argument
   mapping, an unknown callee (signature-only,
   extern, closure value, thread boundary)
   contributes conservative facts directly, and
   `compute_summaries` iterates from bottom
   summaries to a fixpoint, widening to unknown if
   its iteration cap is hit while summaries are
   still changing.  That equation system is what
   this layer mechanizes.

   What this layer adds: summary facts as data
   (`SumFact`, parameter-indexed exactly as the
   `PulseSummary` sets are); argument sources
   (`ArgSource`: a caller parameter, `self`, a
   global, a local, or unprovable) and argument
   modes (`SumArgMode`, the qualifier gating mutation
   propagation); call sites with their argument
   mapping, receiver source, whether the result is
   returned, and whether the callee is unknown;
   the propagation rules (`propagate`) as
   `compute_one` applies them — return sources
   through the argument mapping, store/escape
   through `note_escape` (a stored parameter is
   always also an escaped parameter), mutation
   only through a `mut_ref` argument, allocation
   propagating to the caller, `calls_unknown` not
   propagating from a known callee because the
   store facts already crossed; the conservative
   facts of an unknown call (`unknownConclusions`:
   it may store and mutate its arguments, may
   forward any borrow argument as its result, and
   marks the caller `calls_unknown`); the least
   solution as an inductive derivation
   (`SumDerives`); Jacobi-style iteration from the
   seed facts (`sumIter`), the executable form of
   the C++ loop; and widening (`widenFacts`), the
   unknown markers a still-changing summary is
   widened to at the iteration cap.

   Headline facts, proved for every program of
   direct facts and call sites: the derived facts
   are the least closed set containing the direct
   and unknown-call facts and closed under
   propagation (`sumDerives_least`), so nothing is
   derived without a finite derivation
   (`sumDerives_iff` is the fixpoint equation);
   iteration is ascending, every iterated fact is
   derived, and every derived fact appears at some
   finite iteration (`mem_sumIter_of_derives`), so
   a stable iteration is exactly the fixpoint
   (`sumDerives_iff_mem_of_stable`); derivation is
   monotone in the program and independent of
   declaration order (`sumDerives_perm`), which is
   why a caller may precede its callee; with no
   direct or unknown-call facts nothing is derived
   however cyclic the call graph
   (`not_derives_of_no_seed`) — pure recursion
   summarises to bottom, not to unknown, the
   bottom-start discipline `summaries.cpp`
   comments on; return sources compose through
   call chains with the argument mapping applied at
   each hop, including swapped parameters
   (`derives_retParam_chain`); a stored parameter
   derived through a call is always also escaped
   (`escapes_of_stores_propagate`); and widening
   only adds the unknown markers
   (`mem_widenFacts`).

   Honest scope: the direct facts of each body and
   the call-site list are inputs — the body walk
   that classifies expressions (`classify`,
   `note_escape`, `note_mutation_of`), type and
   qualifier inference, method/realm/alias
   resolution of callees, and which calls are
   unknown are the C++ front half's, as name
   resolution was the scope layer's input.  The
   non-monotone summary fields are not modelled:
   the closure-return, parameter-field,
   self-field and returned-receiver summaries and
   `stores_params_into` / `stores_params_via_closure`
   can replace rather than grow a value during
   iteration, and they belong with the lambda
   capture layer that consumes them; `thread_share`
   (a max, not a set) and the region-source fields
   (`return_region_*`, the aggregate-return twin of
   the borrow-return sources modelled here) are
   likewise left out.  The C++ loop is Gauss-Seidel
   (in-place, declaration order) with a cap of 100
   iterations and widening of still-changing
   summaries; the iteration here is Jacobi-style
   and uncapped, and the two agree on the least
   fixpoint whenever the C++ loop converges — the
   cap itself is modelled only as widening, and
   the linkage table pins a chain deeper than the
   cap against the real analyser.  Place-suffix
   construction and lambda capture regions remain
   unmechanized.  The linkage is a corpus
   differential over generated shapes, not a
   refinement proof over all programs.  Not a
   whole-language or Rust-level claim; the
   limitations section stays. -/

/-- One monotone fact of a pulse summary, in the
    vocabulary of `PulseSummary`: the
    parameter-indexed sets (`return_param_sources`,
    `mutates_params`, `escapes_params`,
    `stores_params`, `moves_params`) and the boolean
    flags (`return_self`, `return_global`,
    `return_local`, `return_unknown`,
    `mutates_self`, `stores_self`,
    `allocates_aggregate`, `calls_unknown`).  The
    first index is the pulse the fact is about, the
    second, where present, a parameter index of
    that pulse — a summary is polymorphic in its
    callers exactly because its facts name
    parameters, not caller variables. -/
inductive SumFact where
  | retParam (pulse param : Nat)
  | retSelf (pulse : Nat)
  | retGlobal (pulse : Nat)
  | retLocal (pulse : Nat)
  | retUnknown (pulse : Nat)
  | mutatesParam (pulse param : Nat)
  | escapesParam (pulse param : Nat)
  | storesParam (pulse param : Nat)
  | movesParam (pulse param : Nat)
  | mutatesSelf (pulse : Nat)
  | storesSelf (pulse : Nat)
  | allocates (pulse : Nat)
  | callsUnknown (pulse : Nat)
  deriving DecidableEq, Repr

/-- The pulse a summary fact is about. -/
def sumFactPulse : SumFact → Nat
  | .retParam p _ => p
  | .retSelf p => p
  | .retGlobal p => p
  | .retLocal p => p
  | .retUnknown p => p
  | .mutatesParam p _ => p
  | .escapesParam p _ => p
  | .storesParam p _ => p
  | .movesParam p _ => p
  | .mutatesSelf p => p
  | .storesSelf p => p
  | .allocates p => p
  | .callsUnknown p => p

/-- Where a call argument's value comes from, in
    the caller's terms — the `LysSources`
    classification of the argument expression,
    reduced to the one source a summary fact needs:
    a caller parameter, the caller's `self`, a
    global, a caller local, or unprovable. -/
inductive ArgSource where
  | param (i : Nat)
  | self
  | global
  | local
  | unknown
  deriving DecidableEq, Repr

/-- The qualifier an argument is passed with.
    Mutation propagates only through a `mut_ref`
    argument (`note_mutation_of` checks the root
    binding's qualifier); storing and return
    forwarding are qualifier-blind in the solver. -/
inductive SumArgMode where
  | borrow
  | mutBorrow
  | own
  | value
  deriving DecidableEq, Repr

/-- One call site as the summary equations see it:
    caller and callee pulses, the argument mapping
    (callee parameter index, source, mode), the
    receiver source for a method call, whether the
    call's result is returned by the caller (so
    return sources flow through), and whether the
    callee is an unknown boundary (signature-only,
    extern, closure value, thread spawn) with no
    summary to propagate from. -/
structure SumCall where
  caller : Nat
  callee : Nat
  args : List (Nat × ArgSource × SumArgMode)
  receiver : Option ArgSource
  returns : Bool
  unknown : Bool
  deriving DecidableEq, Repr

/-- A program for the summary equations: the direct
    facts each body contributes on its own (returning
    a parameter, storing into a global, mutating a
    `mut_ref` parameter, allocating, …) and every
    call site.  Both are inputs from the C++ body
    walk; the equations over them are the model. -/
structure SumProg where
  direct : List SumFact
  calls : List SumCall
  deriving DecidableEq, Repr

/-- The argument supplied for callee parameter `j`,
    if the site supplies one.  A summary source
    naming a parameter the site does not supply
    contributes nothing, as `classify` skips an
    out-of-range index. -/
def lookupArg (args : List (Nat × ArgSource × SumArgMode))
    (j : Nat) : Option (ArgSource × SumArgMode) :=
  match args with
  | [] => none
  | (k, src, mode) :: rest =>
      if k = j then some (src, mode) else lookupArg rest j

theorem lookupArg_cons_self {src : ArgSource}
    {mode : SumArgMode}
    {rest : List (Nat × ArgSource × SumArgMode)}
    {j : Nat} :
    lookupArg ((j, src, mode) :: rest) j =
      some (src, mode) := by
  simp [lookupArg]

theorem lookupArg_cons_ne {k j : Nat} (h : k ≠ j)
    {src : ArgSource} {mode : SumArgMode}
    {rest : List (Nat × ArgSource × SumArgMode)} :
    lookupArg ((k, src, mode) :: rest) j =
      lookupArg rest j := by
  simp [lookupArg, h]

/-- The caller return-source fact for a forwarded
    value from `src`: returning a call whose result
    borrows the supplied argument makes the caller's
    result borrow whatever that argument borrows. -/
def retFactOf (caller : Nat) : ArgSource → SumFact
  | .param i => .retParam caller i
  | .self => .retSelf caller
  | .global => .retGlobal caller
  | .local => .retLocal caller
  | .unknown => .retUnknown caller

theorem sumFactPulse_retFactOf (caller : Nat)
    (src : ArgSource) :
    sumFactPulse (retFactOf caller src) = caller := by
  cases src <;> rfl

/-- The caller facts `note_escape` records when a
    value from `src` is stored beyond the call: a
    parameter is both stored and escaped, `self`
    is stored, and a global, local or unprovable
    source records no parameter fact (only the
    thread-share class, not modelled here). -/
def noteEscapeFacts (caller : Nat) :
    ArgSource → List SumFact
  | .param i =>
      [.storesParam caller i, .escapesParam caller i]
  | .self => [.storesSelf caller]
  | .global => []
  | .local => []
  | .unknown => []

/-- A stored parameter is always also escaped, and
    conversely, in `note_escape`'s recording. -/
theorem mem_noteEscapeFacts_stores_iff_escapes
    {caller i : Nat} {src : ArgSource} :
    SumFact.storesParam caller i ∈
        noteEscapeFacts caller src ↔
      SumFact.escapesParam caller i ∈
        noteEscapeFacts caller src := by
  cases src <;> simp [noteEscapeFacts]

theorem mem_noteEscapeFacts_pulse {caller : Nat}
    {src : ArgSource} {f : SumFact}
    (h : f ∈ noteEscapeFacts caller src) :
    sumFactPulse f = caller := by
  cases src <;> simp [noteEscapeFacts] at h <;>
    rcases h with rfl | rfl <;> rfl

/-- The caller fact `note_mutation_of` records when
    a value from `src` is mutated through a call. -/
def mutateFactsOf (caller : Nat) :
    ArgSource → List SumFact
  | .param i => [.mutatesParam caller i]
  | .self => [.mutatesSelf caller]
  | .global => []
  | .local => []
  | .unknown => []

theorem mem_mutateFactsOf_pulse {caller : Nat}
    {src : ArgSource} {f : SumFact}
    (h : f ∈ mutateFactsOf caller src) :
    sumFactPulse f = caller := by
  cases src <;> simp [mutateFactsOf] at h <;>
    subst h <;> rfl

/-- Propagation of one callee fact across one call
    site, as `compute_one` applies the callee
    summary: return sources flow only when the
    caller returns the result, through the argument
    mapping (a `retSelf` through the receiver);
    a stored or escaped parameter is stored by the
    caller from the supplied argument; mutation
    flows only through a `mut_ref` argument;
    allocation in the callee allocates in the
    caller.  A known callee's `calls_unknown` does
    not propagate — the store facts it caused
    already crossed as `storesParam` — and a moved
    parameter is the caller's own direct fact (an
    `own` argument), not a propagated one. -/
def propagateKnown (site : SumCall) :
    SumFact → List SumFact
  | .retParam _ j =>
      if site.returns then
        match lookupArg site.args j with
        | some (src, _) => [retFactOf site.caller src]
        | none => []
      else []
  | .retSelf _ =>
      if site.returns then
        match site.receiver with
        | some src => [retFactOf site.caller src]
        | none => []
      else []
  | .retGlobal _ =>
      if site.returns then [.retGlobal site.caller]
      else []
  | .retLocal _ =>
      if site.returns then [.retLocal site.caller]
      else []
  | .retUnknown _ =>
      if site.returns then [.retUnknown site.caller]
      else []
  | .mutatesParam _ j =>
      match lookupArg site.args j with
      | some (src, .mutBorrow) =>
          mutateFactsOf site.caller src
      | _ => []
  | .escapesParam _ j =>
      match lookupArg site.args j with
      | some (src, _) => noteEscapeFacts site.caller src
      | none => []
  | .storesParam _ j =>
      match lookupArg site.args j with
      | some (src, _) => noteEscapeFacts site.caller src
      | none => []
  | .movesParam _ _ => []
  | .mutatesSelf _ =>
      match site.receiver with
      | some src => mutateFactsOf site.caller src
      | none => []
  | .storesSelf _ =>
      match site.receiver with
      | some src => noteEscapeFacts site.caller src
      | none => []
  | .allocates _ => [.allocates site.caller]
  | .callsUnknown _ => []

/-- Propagation, guarded to facts about the callee:
    a summary fact crosses only call sites of its
    own pulse. -/
def propagate (site : SumCall) (fact : SumFact) :
    List SumFact :=
  if sumFactPulse fact = site.callee then
    propagateKnown site fact
  else []

theorem propagate_of_pulse_ne {site : SumCall}
    {fact : SumFact}
    (h : sumFactPulse fact ≠ site.callee) :
    propagate site fact = [] := by
  simp [propagate, h]

/-- Every propagated fact is about the caller. -/
theorem mem_propagateKnown_pulse {site : SumCall}
    {g f : SumFact} (h : f ∈ propagateKnown site g) :
    sumFactPulse f = site.caller := by
  cases g with
  | retParam p j =>
      simp only [propagateKnown] at h
      by_cases hr : site.returns = true
      · rw [if_pos hr] at h
        cases harg : lookupArg site.args j with
        | none => simp [harg] at h
        | some a =>
            obtain ⟨src, mode⟩ := a
            simp [harg] at h
            subst h
            exact sumFactPulse_retFactOf _ _
      · rw [if_neg hr] at h
        simp at h
  | retSelf p =>
      simp only [propagateKnown] at h
      by_cases hr : site.returns = true
      · rw [if_pos hr] at h
        cases hrecv : site.receiver with
        | none => simp [hrecv] at h
        | some src =>
            simp [hrecv] at h
            subst h
            exact sumFactPulse_retFactOf _ _
      · rw [if_neg hr] at h
        simp at h
  | retGlobal p =>
      simp only [propagateKnown] at h
      by_cases hr : site.returns = true
      · rw [if_pos hr] at h
        simp at h
        subst h
        rfl
      · rw [if_neg hr] at h
        simp at h
  | retLocal p =>
      simp only [propagateKnown] at h
      by_cases hr : site.returns = true
      · rw [if_pos hr] at h
        simp at h
        subst h
        rfl
      · rw [if_neg hr] at h
        simp at h
  | retUnknown p =>
      simp only [propagateKnown] at h
      by_cases hr : site.returns = true
      · rw [if_pos hr] at h
        simp at h
        subst h
        rfl
      · rw [if_neg hr] at h
        simp at h
  | mutatesParam p j =>
      simp only [propagateKnown] at h
      cases harg : lookupArg site.args j with
      | none => simp [harg] at h
      | some a =>
          obtain ⟨src, mode⟩ := a
          cases mode <;> simp [harg] at h
          exact mem_mutateFactsOf_pulse h
  | escapesParam p j =>
      simp only [propagateKnown] at h
      cases harg : lookupArg site.args j with
      | none => simp [harg] at h
      | some a =>
          obtain ⟨src, mode⟩ := a
          simp [harg] at h
          exact mem_noteEscapeFacts_pulse h
  | storesParam p j =>
      simp only [propagateKnown] at h
      cases harg : lookupArg site.args j with
      | none => simp [harg] at h
      | some a =>
          obtain ⟨src, mode⟩ := a
          simp [harg] at h
          exact mem_noteEscapeFacts_pulse h
  | movesParam p j =>
      simp [propagateKnown] at h
  | mutatesSelf p =>
      simp only [propagateKnown] at h
      cases hrecv : site.receiver with
      | none => simp [hrecv] at h
      | some src =>
          simp [hrecv] at h
          exact mem_mutateFactsOf_pulse h
  | storesSelf p =>
      simp only [propagateKnown] at h
      cases hrecv : site.receiver with
      | none => simp [hrecv] at h
      | some src =>
          simp [hrecv] at h
          exact mem_noteEscapeFacts_pulse h
  | allocates p =>
      simp [propagateKnown] at h
      subst h
      rfl
  | callsUnknown p =>
      simp [propagateKnown] at h

theorem mem_propagate_pulse {site : SumCall}
    {g f : SumFact} (h : f ∈ propagate site g) :
    sumFactPulse f = site.caller := by
  unfold propagate at h
  split at h
  · exact mem_propagateKnown_pulse h
  · simp at h

/-- The conservative facts of a call to an unknown
    callee: the caller calls unknown, the callee
    may store every supplied argument beyond the
    call and mutate every `mut_ref` argument, and
    a returned result may borrow any supplied
    argument.  This is the summary-side form of
    "callers stay conservative": a signature-only
    or extern borrow return is never guessed to
    borrow nothing. -/
def unknownConclusions (site : SumCall) :
    List SumFact :=
  .callsUnknown site.caller ::
    ((site.args.flatMap (fun a =>
      noteEscapeFacts site.caller a.2.1 ++
        (if a.2.2 = .mutBorrow then
           mutateFactsOf site.caller a.2.1
         else []))) ++
    (if site.returns then
       site.args.map (fun a =>
         retFactOf site.caller a.2.1)
     else []))

theorem callsUnknown_mem_unknownConclusions
    (site : SumCall) :
    SumFact.callsUnknown site.caller ∈
      unknownConclusions site := by
  simp [unknownConclusions]

theorem mem_unknownConclusions_pulse
    {site : SumCall} {f : SumFact}
    (h : f ∈ unknownConclusions site) :
    sumFactPulse f = site.caller := by
  unfold unknownConclusions at h
  simp only [List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_map] at h
  rcases h with rfl | h | h
  · rfl
  · obtain ⟨a, _, ha⟩ := h
    rcases ha with ha | ha
    · exact mem_noteEscapeFacts_pulse ha
    · split at ha
      · exact mem_mutateFactsOf_pulse ha
      · simp at ha
  · split at h
    · rw [List.mem_map] at h
      obtain ⟨a, _, rfl⟩ := h
      exact sumFactPulse_retFactOf _ _
    · simp at h

/- ── The least solution ───────────────────────────── -/

/-- A summary fact holds when it has a finite
    derivation: it is a direct body fact, a
    conservative fact of an unknown call, or it
    propagates across a call site from a derived
    callee fact.  This inductive predicate is the
    least fixpoint of the summary equations — the
    Cousot–Cousot least solution, in derivation
    form. -/
inductive SumDerives (prog : SumProg) :
    SumFact → Prop where
  | direct {f : SumFact} (h : f ∈ prog.direct) :
      SumDerives prog f
  | unknownCall {site : SumCall} {f : SumFact}
      (hs : site ∈ prog.calls)
      (hu : site.unknown = true)
      (hf : f ∈ unknownConclusions site) :
      SumDerives prog f
  | step {site : SumCall} {g f : SumFact}
      (hs : site ∈ prog.calls)
      (hu : site.unknown = false)
      (hg : SumDerives prog g)
      (hf : f ∈ propagate site g) :
      SumDerives prog f

/-- A predicate on facts is a closed summary
    assignment when it contains the direct and
    unknown-call facts and is closed under
    propagation — a pre-fixpoint of the equations. -/
def SumClosed (prog : SumProg)
    (P : SumFact → Prop) : Prop :=
  (∀ f ∈ prog.direct, P f) ∧
  (∀ site ∈ prog.calls, site.unknown = true →
    ∀ f ∈ unknownConclusions site, P f) ∧
  (∀ site ∈ prog.calls, site.unknown = false →
    ∀ g, P g → ∀ f ∈ propagate site g, P f)

/-- Leastness: every derived fact holds in every
    closed assignment.  The derived summary is the
    least pre-fixpoint, so it contains no fact a
    cycle alone would sustain and no fact the
    equations do not force. -/
theorem sumDerives_least {prog : SumProg}
    {P : SumFact → Prop} (hclosed : SumClosed prog P)
    {f : SumFact} (h : SumDerives prog f) : P f := by
  induction h with
  | direct hf => exact hclosed.1 _ hf
  | unknownCall hs hu hf =>
      exact hclosed.2.1 _ hs hu _ hf
  | step hs hu _ hf ih =>
      exact hclosed.2.2 _ hs hu _ ih _ hf

/-- The fixpoint equation: a fact is derived
    exactly when it is direct, an unknown-call
    fact, or propagates from a derived fact. -/
theorem sumDerives_iff {prog : SumProg}
    {f : SumFact} :
    SumDerives prog f ↔
      f ∈ prog.direct ∨
      (∃ site ∈ prog.calls, site.unknown = true ∧
        f ∈ unknownConclusions site) ∨
      (∃ site ∈ prog.calls, site.unknown = false ∧
        ∃ g, SumDerives prog g ∧
          f ∈ propagate site g) := by
  constructor
  · intro h
    cases h with
    | direct hf => exact Or.inl hf
    | unknownCall hs hu hf =>
        exact Or.inr (Or.inl ⟨_, hs, hu, hf⟩)
    | step hs hu hg hf =>
        exact Or.inr (Or.inr ⟨_, hs, hu, _, hg, hf⟩)
  · rintro (hf | ⟨site, hs, hu, hf⟩ |
      ⟨site, hs, hu, g, hg, hf⟩)
    · exact .direct hf
    · exact .unknownCall hs hu hf
    · exact .step hs hu hg hf

/-- Monotonicity in the program: adding direct
    facts or call sites only grows summaries.
    This is why iteration from bottom is sound —
    a callee summary learned later can only add
    caller facts, never retract one. -/
theorem sumDerives_mono {prog prog' : SumProg}
    (hdirect : ∀ f ∈ prog.direct, f ∈ prog'.direct)
    (hcalls : ∀ s ∈ prog.calls, s ∈ prog'.calls)
    {f : SumFact} (h : SumDerives prog f) :
    SumDerives prog' f := by
  induction h with
  | direct hf => exact .direct (hdirect _ hf)
  | unknownCall hs hu hf =>
      exact .unknownCall (hcalls _ hs) hu hf
  | step hs hu _ hf ih =>
      exact .step (hcalls _ hs) hu ih hf

/-- Declaration order does not matter: permuting
    the direct facts or the call sites derives the
    same summaries.  A caller written before its
    callee summarises exactly as if written after —
    summaries are computed over the whole program
    before any body is checked. -/
theorem sumDerives_perm {prog prog' : SumProg}
    (hdirect : prog.direct.Perm prog'.direct)
    (hcalls : prog.calls.Perm prog'.calls)
    {f : SumFact} :
    SumDerives prog f ↔ SumDerives prog' f := by
  constructor
  · exact sumDerives_mono
      (fun f hf => hdirect.mem_iff.mp hf)
      (fun s hs => hcalls.mem_iff.mp hs)
  · exact sumDerives_mono
      (fun f hf => hdirect.symm.mem_iff.mp hf)
      (fun s hs => hcalls.symm.mem_iff.mp hs)

/-- With no direct facts and no unknown call,
    nothing is derived, however cyclic the call
    graph: pure recursion summarises to the bottom
    summary.  This is the bottom-start discipline —
    a not-yet-computed recursive callee contributes
    nothing instead of polluting the cycle with
    unknown, which grow-only iteration could never
    clear. -/
theorem not_derives_of_no_seed {prog : SumProg}
    (hdirect : prog.direct = [])
    (hknown : ∀ site ∈ prog.calls,
      site.unknown = false)
    (f : SumFact) : ¬ SumDerives prog f := by
  intro h
  exact sumDerives_least (P := fun _ => False)
    ⟨by simp [hdirect],
     fun site hs hu => by
       rw [hknown site hs] at hu
       simp at hu,
     fun _ _ _ _ hP _ _ => hP⟩ h

/- ── Iteration ────────────────────────────────────── -/

/-- The seed facts: direct facts plus the
    conservative facts of unknown calls — iteration
    zero, the bottom summaries filled with what
    each body says on its own. -/
def sumSeed (prog : SumProg) : List SumFact :=
  prog.direct ++ prog.calls.flatMap (fun site =>
    if site.unknown then unknownConclusions site
    else [])

/-- One Jacobi-style iteration step: keep every
    fact and add everything propagation across a
    known call site derives from the current
    facts.  The C++ loop is Gauss-Seidel (in-place,
    declaration order); both ascend to the same
    least fixpoint, Gauss-Seidel merely sooner. -/
def sumStep (prog : SumProg) (facts : List SumFact) :
    List SumFact :=
  facts ++ prog.calls.flatMap (fun site =>
    if site.unknown then []
    else facts.flatMap (propagate site))

/-- Iteration from the seed. -/
def sumIter (prog : SumProg) : Nat → List SumFact
  | 0 => sumSeed prog
  | n + 1 => sumStep prog (sumIter prog n)

theorem mem_sumSeed_of_direct {prog : SumProg}
    {f : SumFact} (h : f ∈ prog.direct) :
    f ∈ sumSeed prog := by
  simp [sumSeed, h]

theorem mem_sumSeed_of_unknown {prog : SumProg}
    {site : SumCall} {f : SumFact}
    (hs : site ∈ prog.calls)
    (hu : site.unknown = true)
    (hf : f ∈ unknownConclusions site) :
    f ∈ sumSeed prog := by
  simp only [sumSeed, List.mem_append,
    List.mem_flatMap]
  exact Or.inr ⟨site, hs, by simp [hu, hf]⟩

theorem mem_sumStep_self {prog : SumProg}
    {facts : List SumFact} {f : SumFact}
    (h : f ∈ facts) : f ∈ sumStep prog facts := by
  simp [sumStep, h]

theorem mem_sumStep_of_propagate {prog : SumProg}
    {facts : List SumFact} {site : SumCall}
    {g f : SumFact}
    (hs : site ∈ prog.calls)
    (hu : site.unknown = false)
    (hg : g ∈ facts)
    (hf : f ∈ propagate site g) :
    f ∈ sumStep prog facts := by
  simp only [sumStep, List.mem_append,
    List.mem_flatMap]
  refine Or.inr ⟨site, hs, ?_⟩
  simp only [hu, Bool.false_eq_true, if_false,
    List.mem_flatMap]
  exact ⟨g, hg, hf⟩

/-- Iteration ascends: facts are never retracted. -/
theorem mem_sumIter_succ {prog : SumProg}
    {n : Nat} {f : SumFact}
    (h : f ∈ sumIter prog n) :
    f ∈ sumIter prog (n + 1) :=
  mem_sumStep_self h

theorem mem_sumIter_mono {prog : SumProg}
    {m n : Nat} (h : m ≤ n) {f : SumFact}
    (hf : f ∈ sumIter prog m) :
    f ∈ sumIter prog n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  induction k with
  | zero => simpa using hf
  | succ k ih =>
      exact mem_sumIter_succ (ih (by omega))

/-- Every iterated fact is derived: iteration is
    sound at every step, converged or not. -/
theorem derives_of_mem_sumIter {prog : SumProg} :
    ∀ {n : Nat} {f : SumFact},
      f ∈ sumIter prog n → SumDerives prog f := by
  intro n
  induction n with
  | zero =>
      intro f hf
      simp only [sumIter, sumSeed, List.mem_append,
        List.mem_flatMap] at hf
      rcases hf with hf | ⟨site, hs, hf⟩
      · exact .direct hf
      · by_cases hu : site.unknown = true
        · simp [hu] at hf
          exact .unknownCall hs hu hf
        · simp [hu] at hf
  | succ n ih =>
      intro f hf
      simp only [sumIter, sumStep, List.mem_append,
        List.mem_flatMap] at hf
      rcases hf with hf | ⟨site, hs, hf⟩
      · exact ih hf
      · by_cases hu : site.unknown = false
        · simp [hu, List.mem_flatMap] at hf
          obtain ⟨g, hg, hfg⟩ := hf
          exact .step hs hu (ih hg) hfg
        · simp [hu] at hf

/-- Every derived fact appears at some finite
    iteration: iteration is complete in the limit,
    and each fact's derivation depth bounds the
    iteration that finds it.  This finite-witness
    property is what a cap can cut off — a fact
    whose shortest derivation is deeper than the
    cap is exactly a still-changing summary. -/
theorem mem_sumIter_of_derives {prog : SumProg}
    {f : SumFact} (h : SumDerives prog f) :
    ∃ n, f ∈ sumIter prog n := by
  induction h with
  | direct hf =>
      exact ⟨0, mem_sumSeed_of_direct hf⟩
  | unknownCall hs hu hf =>
      exact ⟨0, mem_sumSeed_of_unknown hs hu hf⟩
  | step hs hu _ hf ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1,
        mem_sumStep_of_propagate hs hu hn hf⟩

/-- A stable iteration is the fixpoint: when one
    more step adds nothing, the iterated facts are
    exactly the derived facts.  This is the C++
    loop's convergence test (`lys_summary_equal`
    on every declaration) in equation form.  The
    iterated set is a closed assignment, so
    leastness gives the forward direction. -/
theorem sumDerives_iff_mem_of_stable
    {prog : SumProg} {n : Nat}
    (hstable : ∀ f ∈ sumIter prog (n + 1),
      f ∈ sumIter prog n)
    {f : SumFact} :
    SumDerives prog f ↔ f ∈ sumIter prog n := by
  constructor
  · intro h
    apply sumDerives_least _ h
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact mem_sumIter_mono (Nat.zero_le n)
        (mem_sumSeed_of_direct hg)
    · intro site hs hu g hg
      exact mem_sumIter_mono (Nat.zero_le n)
        (mem_sumSeed_of_unknown hs hu hg)
    · intro site hs hu g hg f hf
      exact hstable f
        (mem_sumStep_of_propagate hs hu hg hf)
  · exact derives_of_mem_sumIter

/-- Widening a summary that is still changing at
    the iteration cap: add the unknown markers.
    Widening only adds facts, so a widened summary
    stays conservative for every caller — the
    return may borrow anything, the call may store
    anything — at the price of precision. -/
def widenFacts (pulse : Nat) (facts : List SumFact) :
    List SumFact :=
  facts ++ [.retUnknown pulse, .callsUnknown pulse]

theorem mem_widenFacts_of_mem {pulse : Nat}
    {facts : List SumFact} {f : SumFact}
    (h : f ∈ facts) : f ∈ widenFacts pulse facts := by
  simp [widenFacts, h]

theorem retUnknown_mem_widenFacts (pulse : Nat)
    (facts : List SumFact) :
    SumFact.retUnknown pulse ∈
      widenFacts pulse facts := by
  simp [widenFacts]

theorem callsUnknown_mem_widenFacts (pulse : Nat)
    (facts : List SumFact) :
    SumFact.callsUnknown pulse ∈
      widenFacts pulse facts := by
  simp [widenFacts]

/- ── The propagation rules, read back ─────────────── -/

/-- Return-source propagation through the argument
    mapping: the callee returns a borrow of its
    parameter `j`, the caller supplies its own
    parameter `i` there and returns the result, so
    the caller returns a borrow of `i`.  The mapping
    is applied, not the index copied — a swapped
    call swaps the source. -/
theorem propagate_retParam_param {site : SumCall}
    {j i : Nat} {mode : SumArgMode}
    (hret : site.returns = true)
    (harg : lookupArg site.args j =
      some (.param i, mode)) :
    propagate site (.retParam site.callee j) =
      [.retParam site.caller i] := by
  simp [propagate, propagateKnown, sumFactPulse,
    hret, harg, retFactOf]

/-- A supplied local makes the caller's result
    borrow a local — the fact XP3005 reports when
    the caller returns it. -/
theorem propagate_retParam_local {site : SumCall}
    {j : Nat} {mode : SumArgMode}
    (hret : site.returns = true)
    (harg : lookupArg site.args j =
      some (.local, mode)) :
    propagate site (.retParam site.callee j) =
      [.retLocal site.caller] := by
  simp [propagate, propagateKnown, sumFactPulse,
    hret, harg, retFactOf]

/-- Return sources do not flow through a call
    whose result is not returned. -/
theorem propagate_retParam_not_returned
    {site : SumCall} {j : Nat}
    (hret : site.returns = false) :
    propagate site (.retParam site.callee j) = [] := by
  simp [propagate, propagateKnown, sumFactPulse,
    hret]

/-- A method returning a borrow of `self` returns
    a borrow of whatever the receiver borrows. -/
theorem propagate_retSelf_receiver {site : SumCall}
    {src : ArgSource}
    (hret : site.returns = true)
    (hrecv : site.receiver = some src) :
    propagate site (.retSelf site.callee) =
      [retFactOf site.caller src] := by
  simp [propagate, propagateKnown, sumFactPulse,
    hret, hrecv]

/-- A global return source crosses a returned call
    unchanged: returning a borrow of a global is
    legal at every hop. -/
theorem propagate_retGlobal {site : SumCall}
    (hret : site.returns = true) :
    propagate site (.retGlobal site.callee) =
      [.retGlobal site.caller] := by
  simp [propagate, propagateKnown, sumFactPulse,
    hret]

/-- An unknown return source stays unknown through
    a returned call; precision is never invented. -/
theorem propagate_retUnknown {site : SumCall}
    (hret : site.returns = true) :
    propagate site (.retUnknown site.callee) =
      [.retUnknown site.caller] := by
  simp [propagate, propagateKnown, sumFactPulse,
    hret]

/-- Store propagation: the callee stores its
    parameter `j`, the caller supplies its
    parameter `i` there, so the caller stores `i`
    — and escapes it, the `note_escape` companion. -/
theorem propagate_storesParam_param {site : SumCall}
    {j i : Nat} {mode : SumArgMode}
    (harg : lookupArg site.args j =
      some (.param i, mode)) :
    propagate site (.storesParam site.callee j) =
      [.storesParam site.caller i,
       .escapesParam site.caller i] := by
  simp [propagate, propagateKnown, sumFactPulse,
    harg, noteEscapeFacts]

/-- A stored parameter derived through a call is
    always also an escaped parameter of the same
    caller, whichever callee fact derived it. -/
theorem escapes_of_stores_propagate {site : SumCall}
    {g : SumFact} {i : Nat}
    (h : SumFact.storesParam site.caller i ∈
      propagate site g) :
    SumFact.escapesParam site.caller i ∈
      propagate site g := by
  unfold propagate at h ⊢
  split at h
  · rename_i hpulse
    rw [if_pos hpulse]
    cases g with
    | retParam p j =>
        simp only [propagateKnown] at h ⊢
        by_cases hr : site.returns = true
        · rw [if_pos hr] at h ⊢
          cases harg : lookupArg site.args j with
          | none => simp [harg] at h
          | some a =>
              obtain ⟨src, mode⟩ := a
              simp [harg] at h
              cases src <;> simp [retFactOf] at h
        · rw [if_neg hr] at h
          simp at h
    | retSelf p =>
        simp only [propagateKnown] at h ⊢
        by_cases hr : site.returns = true
        · rw [if_pos hr] at h ⊢
          cases hrecv : site.receiver with
          | none => simp [hrecv] at h
          | some src =>
              simp [hrecv] at h
              cases src <;> simp [retFactOf] at h
        · rw [if_neg hr] at h
          simp at h
    | retGlobal p =>
        simp only [propagateKnown] at h
        by_cases hr : site.returns = true
        · rw [if_pos hr] at h
          simp at h
        · rw [if_neg hr] at h
          simp at h
    | retLocal p =>
        simp only [propagateKnown] at h
        by_cases hr : site.returns = true
        · rw [if_pos hr] at h
          simp at h
        · rw [if_neg hr] at h
          simp at h
    | retUnknown p =>
        simp only [propagateKnown] at h
        by_cases hr : site.returns = true
        · rw [if_pos hr] at h
          simp at h
        · rw [if_neg hr] at h
          simp at h
    | mutatesParam p j =>
        simp only [propagateKnown] at h
        cases harg : lookupArg site.args j with
        | none => simp [harg] at h
        | some a =>
            obtain ⟨src, mode⟩ := a
            cases mode <;> simp [harg] at h
            cases src <;> simp [mutateFactsOf] at h
    | escapesParam p j =>
        simp only [propagateKnown] at h ⊢
        cases harg : lookupArg site.args j with
        | none => simp [harg] at h
        | some a =>
            obtain ⟨src, mode⟩ := a
            simp [harg] at h ⊢
            exact mem_noteEscapeFacts_stores_iff_escapes.mp h
    | storesParam p j =>
        simp only [propagateKnown] at h ⊢
        cases harg : lookupArg site.args j with
        | none => simp [harg] at h
        | some a =>
            obtain ⟨src, mode⟩ := a
            simp [harg] at h ⊢
            exact mem_noteEscapeFacts_stores_iff_escapes.mp h
    | movesParam p j =>
        simp [propagateKnown] at h
    | mutatesSelf p =>
        simp only [propagateKnown] at h
        cases hrecv : site.receiver with
        | none => simp [hrecv] at h
        | some src =>
            simp [hrecv] at h
            cases src <;> simp [mutateFactsOf] at h
    | storesSelf p =>
        simp only [propagateKnown] at h ⊢
        cases hrecv : site.receiver with
        | none => simp [hrecv] at h
        | some src =>
            simp [hrecv] at h ⊢
            exact mem_noteEscapeFacts_stores_iff_escapes.mp h
    | allocates p =>
        simp [propagateKnown] at h
    | callsUnknown p =>
        simp [propagateKnown] at h
  · simp at h

/-- Mutation propagates only through a `mut_ref`
    argument: a callee mutating its parameter does
    not mutate a caller parameter supplied by
    shared borrow. -/
theorem propagate_mutatesParam_mutBorrow
    {site : SumCall} {j i : Nat}
    (harg : lookupArg site.args j =
      some (.param i, .mutBorrow)) :
    propagate site (.mutatesParam site.callee j) =
      [.mutatesParam site.caller i] := by
  simp [propagate, propagateKnown, sumFactPulse,
    harg, mutateFactsOf]

theorem propagate_mutatesParam_borrow
    {site : SumCall} {j i : Nat}
    (harg : lookupArg site.args j =
      some (.param i, .borrow)) :
    propagate site (.mutatesParam site.callee j) =
      [] := by
  simp [propagate, propagateKnown, sumFactPulse,
    harg]

/-- Allocation propagates: a caller of an
    allocating callee allocates in its caller's
    region. -/
theorem propagate_allocates {site : SumCall} :
    propagate site (.allocates site.callee) =
      [.allocates site.caller] := by
  simp [propagate, propagateKnown, sumFactPulse]

/-- A known callee's `calls_unknown` does not
    propagate: what the unknown boundary inside it
    may store already crossed as store facts, so
    marking every transitive caller unknown would
    lose precision the equations keep. -/
theorem propagate_callsUnknown {site : SumCall} :
    propagate site (.callsUnknown site.callee) =
      [] := by
  simp [propagate, propagateKnown, sumFactPulse]

/-- A moved parameter does not propagate: moving
    is the caller's own `own`-argument fact. -/
theorem propagate_movesParam {site : SumCall}
    {j : Nat} :
    propagate site (.movesParam site.callee j) =
      [] := by
  simp [propagate, propagateKnown, sumFactPulse]

/-- Return sources compose through a chain of
    calls, the argument mapping applied at each
    hop: if the innermost callee returns a borrow
    of its parameter and each caller forwards its
    own parameter into that position and returns
    the result, the outermost caller returns a
    borrow of its parameter.  Two hops stated;
    longer chains are the same step iterated, and
    `mem_sumIter_of_derives` bounds the iteration
    that finds the outermost fact by the chain
    length. -/
theorem derives_retParam_chain {prog : SumProg}
    {inner mid : SumCall} {j k i : Nat}
    {mode₁ mode₂ : SumArgMode}
    (hinner : inner ∈ prog.calls)
    (hmid : mid ∈ prog.calls)
    (hinnerKnown : inner.unknown = false)
    (hmidKnown : mid.unknown = false)
    (hlink : mid.callee = inner.caller)
    (hinnerRet : inner.returns = true)
    (hmidRet : mid.returns = true)
    (hinnerArg : lookupArg inner.args j =
      some (.param k, mode₁))
    (hmidArg : lookupArg mid.args k =
      some (.param i, mode₂))
    (hbase : SumDerives prog
      (.retParam inner.callee j)) :
    SumDerives prog (.retParam mid.caller i) := by
  have h1 : SumDerives prog
      (.retParam inner.caller k) := by
    apply SumDerives.step hinner hinnerKnown hbase
    rw [propagate_retParam_param hinnerRet hinnerArg]
    simp
  have h1' : SumDerives prog
      (.retParam mid.callee k) := by
    rw [hlink]
    exact h1
  apply SumDerives.step hmid hmidKnown h1'
  rw [propagate_retParam_param hmidRet hmidArg]
  simp

/-- Conditional return sources union: a callee
    that may return a borrow of either parameter
    (the `pick` shape) gives the caller both
    sources, so a local supplied in either position
    is reported.  Summaries are may-facts; branches
    join by union, never by intersection. -/
theorem derives_retParam_conditional {prog : SumProg}
    {site : SumCall} {i : Nat} {mode : SumArgMode}
    (hs : site ∈ prog.calls)
    (hknown : site.unknown = false)
    (hret : site.returns = true)
    (harg : lookupArg site.args 0 =
      some (.param i, mode))
    (hbase : SumDerives prog
      (.retParam site.callee 0)) :
    SumDerives prog (.retParam site.caller i) := by
  apply SumDerives.step hs hknown hbase
  rw [propagate_retParam_param hret harg]
  simp

/-- An unknown call stores its parameter
    arguments: the caller of a signature-only,
    extern or closure callee is summarised as
    storing what it passes, so a capsule argument
    to it escapes. -/
theorem derives_stores_of_unknown {prog : SumProg}
    {site : SumCall} {j i : Nat} {mode : SumArgMode}
    (hs : site ∈ prog.calls)
    (hu : site.unknown = true)
    (harg : (j, ArgSource.param i, mode) ∈ site.args) :
    SumDerives prog (.storesParam site.caller i) := by
  apply SumDerives.unknownCall hs hu
  simp only [unknownConclusions, List.mem_cons,
    List.mem_append, List.mem_flatMap]
  refine Or.inr (Or.inl ⟨(j, .param i, mode), harg, ?_⟩)
  simp [noteEscapeFacts]

/-- An unknown call may forward any borrow
    argument as its result: a local supplied to a
    signature-only borrow-returning callee is a
    local return source of the caller. -/
theorem derives_retLocal_of_unknown {prog : SumProg}
    {site : SumCall} {j : Nat} {mode : SumArgMode}
    (hs : site ∈ prog.calls)
    (hu : site.unknown = true)
    (hret : site.returns = true)
    (harg : (j, ArgSource.local, mode) ∈ site.args) :
    SumDerives prog (.retLocal site.caller) := by
  apply SumDerives.unknownCall hs hu
  simp only [unknownConclusions, List.mem_cons,
    List.mem_append, List.mem_map]
  refine Or.inr (Or.inr ?_)
  rw [if_pos hret, List.mem_map]
  exact ⟨(j, .local, mode), harg, rfl⟩

/- ── Concrete shapes ──────────────────────────────── -/

/-- The `pick` shape: pulse 1 returns a borrow of
    its first parameter, pulse 0 forwards its
    parameter 0 there and returns the result, so
    pulse 0 returns a borrow of its parameter 0 —
    and not of a parameter it supplied elsewhere. -/
def pickProg : SumProg where
  direct := [.retParam 1 0]
  calls := [{ caller := 0, callee := 1,
              args := [(0, .param 0, .borrow),
                       (1, .local, .borrow)],
              receiver := none, returns := true,
              unknown := false }]

theorem pickProg_derives :
    SumDerives pickProg (.retParam 0 0) := by
  apply derives_retParam_conditional
    (site := pickProg.calls[0]) (i := 0)
    (mode := .borrow)
  · simp [pickProg]
  · rfl
  · rfl
  · rfl
  · exact .direct (by simp [pickProg])

/-- A read-only callee derives no store fact for
    its caller: precision is kept, not merely
    soundness.  Proved by leastness against the
    two-fact closed assignment. -/
theorem pickProg_not_stores :
    ¬ SumDerives pickProg (.storesParam 0 0) := by
  intro h
  have hclosed : SumClosed pickProg
      (fun f => f = .retParam 1 0 ∨
        f = .retParam 0 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      simp [pickProg] at hf
      exact Or.inl hf
    · intro site hs hu
      simp [pickProg] at hs
      subst hs
      simp at hu
    · intro site hs _ g hg f hf
      simp [pickProg] at hs
      subst hs
      rcases hg with rfl | rfl
      · simp [propagate, propagateKnown,
          sumFactPulse, lookupArg, retFactOf] at hf
        exact Or.inr hf
      · have hempty :
            propagate
              { caller := 0, callee := 1,
                args := [(0, .param 0, .borrow),
                         (1, .local, .borrow)],
                receiver := none, returns := true,
                unknown := false }
              (.retParam 0 0) = [] :=
          propagate_of_pulse_ne (by decide)
        simp [hempty] at hf
  have := sumDerives_least hclosed h
  simp at this

/-- Pure recursion, concretely: pulse 0 calls
    itself and returns the result, with no direct
    fact, and derives nothing at all. -/
def pureRecursionProg : SumProg where
  direct := []
  calls := [{ caller := 0, callee := 0,
              args := [(0, .param 0, .borrow)],
              receiver := none, returns := true,
              unknown := false }]

theorem pureRecursionProg_derives_nothing
    (f : SumFact) :
    ¬ SumDerives pureRecursionProg f :=
  not_derives_of_no_seed rfl
    (by intro site hs; simp [pureRecursionProg] at hs;
        subst hs; rfl) f

/-- Mutual recursion with a base fact derives
    through the cycle: pulse 1 returns its
    parameter on one branch and forwards pulse 2's
    result on the other, pulse 2 forwards pulse
    1's, so both return a borrow of parameter 0. -/
def mutualProg : SumProg where
  direct := [.retParam 1 0]
  calls :=
    [{ caller := 1, callee := 2,
       args := [(0, .param 0, .borrow)],
       receiver := none, returns := true,
       unknown := false },
     { caller := 2, callee := 1,
       args := [(0, .param 0, .borrow)],
       receiver := none, returns := true,
       unknown := false }]

theorem mutualProg_derives :
    SumDerives mutualProg (.retParam 2 0) ∧
    SumDerives mutualProg (.retParam 1 0) := by
  constructor
  · apply derives_retParam_conditional
      (site := mutualProg.calls[1]) (i := 0)
      (mode := .borrow)
    · simp [mutualProg]
    · rfl
    · rfl
    · rfl
    · exact .direct (by simp [mutualProg])
  · exact .direct (by simp [mutualProg])

/-- Iteration finds the mutual-recursion fact at a
    finite step, by computation. -/
theorem mutualProg_iter :
    SumFact.retParam 2 0 ∈ sumIter mutualProg 1 := by
  decide

/- ── Linkage table ──────────────────────────────────

   Generated program shapes pinned against the real
   C++ analyser by
   `tests/formal/check_summary_linkage.py`: return
   sources through one, two and swapped call hops,
   conditional (either-parameter) sources,
   recursion and mutual recursion with and without
   a base fact, a global source, a signature-only
   (unknown) callee, a caller written before its
   callee, method `self` sources, store propagation
   through chains, diamonds, one branch, recursion
   and mutual recursion, a read-only callee, the
   stored parameter's index, stores into a
   parameter container inside and outside the
   capsule, an unknown closure callee in a capsule,
   a store chain deeper than the iteration cap
   (widening), mutation through a call while a loan
   is live, placeholder flow through a storing
   callee and a chain of them, a moved parameter
   through a chain, and a double borrow through a
   forwarding pulse.  Codes are the exact
   diagnostic codes emitted, in order. -/
def summaryLinkageTable :
    List (String × List Nat) := [
  ("summary:retLocalViaCallee", [3005]),
  ("summary:retChain2", [3005]),
  ("summary:retParamOk", []),
  ("summary:retPickFirstLocal", [3005]),
  ("summary:retPickSecondOk", []),
  ("summary:retSwapHit", [3005]),
  ("summary:retSwapMiss", []),
  ("summary:retCondLocal", [3005]),
  ("summary:retRecursiveLocal", [3005]),
  ("summary:retMutualLocal", [3005]),
  ("summary:retMutualParamOk", []),
  ("summary:retPureRecursion", []),
  ("summary:retGlobalViaCallee", []),
  ("summary:retSigOnlyLocal", [3005]),
  ("summary:retForwardOrder", [3005]),
  ("summary:methodRetSelfLocal", [3005]),
  ("summary:methodRetSelfParamOk", []),
  ("summary:storeDirect", [3009]),
  ("summary:storeChain", [3009]),
  ("summary:storeChain3", [3009]),
  ("summary:storeReadOnlyOk", []),
  ("summary:storeSecondMiss", []),
  ("summary:storeSecondHit", [3009]),
  ("summary:storeRecursive", [3009]),
  ("summary:storeMutual", [3009]),
  ("summary:storePureRecursion", []),
  ("summary:storeDiamond", [3009]),
  ("summary:storeOneBranch", [3009]),
  ("summary:storeIntoParamOutside", [3009]),
  ("summary:storeIntoCapsuleBoxOk", []),
  ("summary:unknownClosureCapsule", [3009]),
  ("summary:storeChainBeyondCap", [3009]),
  ("summary:mutateDirectLoan", [3020]),
  ("summary:mutateChainLoan", [3020]),
  ("summary:readChainLoanOk", []),
  ("summary:mutateSelfLoan", [3020]),
  ("summary:placeholderStoreCallee", [3021]),
  ("summary:placeholderChain", [3021]),
  ("summary:moveChain", [3001]),
  ("summary:doubleBorrowChain", [3002])
]

theorem summaryLinkageTable_length :
    summaryLinkageTable.length = 40 := by decide

theorem summaryLinkageTable_keys_nodup :
    (summaryLinkageTable.map Prod.fst).Nodup := by
  decide

/-- Every code the summary shapes emit is one of
    the six summary-driven codes, and all six
    occur: the table exercises return-borrow,
    capsule-escape, loan-invalidation,
    placeholder, use-after-move and double-borrow
    decisions that read a callee summary. -/
theorem summaryLinkageTable_codes :
    (∀ row ∈ summaryLinkageTable,
      ∀ code ∈ row.2,
        code = 3001 ∨ code = 3002 ∨ code = 3005 ∨
          code = 3009 ∨ code = 3020 ∨
          code = 3021) ∧
    (∃ row ∈ summaryLinkageTable, 3001 ∈ row.2) ∧
    (∃ row ∈ summaryLinkageTable, 3002 ∈ row.2) ∧
    (∃ row ∈ summaryLinkageTable, 3005 ∈ row.2) ∧
    (∃ row ∈ summaryLinkageTable, 3009 ∈ row.2) ∧
    (∃ row ∈ summaryLinkageTable, 3020 ∈ row.2) ∧
    (∃ row ∈ summaryLinkageTable, 3021 ∈ row.2) ∧
    (∃ row ∈ summaryLinkageTable, row.2 = []) := by
  decide


end XPhageCore
