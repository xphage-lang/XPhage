/- XPhage formal core — Ownership: loan liveness, trust zones, ownership checker, collections.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.Core

namespace XPhageCore

/- ── Loan liveness (XP3020), mechanized core ──────────────
   Events on one loan along a path: the loan is used, its
   origin is mutated, or the loan is killed (reassigned).
   `liveAfter` is backward liveness on a straight-line path;
   `invalidated` is the checker's error condition.  Branch
   joins take the union, which is the location-sensitive
   part: mutation on a branch where the loan is not used
   afterwards is not an invalidation. -/

inductive Event where
  | use | mutate | kill | other
  deriving DecidableEq, Repr

/-- Loan is live at the head of the path: used before killed. -/
def liveAfter : List Event → Bool
  | [] => false
  | .use :: _ => true
  | .kill :: _ => false
  | _ :: rest => liveAfter rest

/-- Some mutation happens while the loan is live afterwards. -/
def invalidated : List Event → Bool
  | [] => false
  | .mutate :: rest => liveAfter rest || invalidated rest
  | .kill :: _ => false
  | _ :: rest => invalidated rest

theorem liveAfter_spec {evs : List Event} :
    liveAfter evs = true ↔
    ∃ pre post, evs = pre ++ .use :: post ∧ .kill ∉ pre := by
  induction evs with
  | nil => simp [liveAfter]
  | cons e rest ih =>
      cases e with
      | use =>
          constructor
          · intro _
            exact ⟨[], rest, rfl, by simp⟩
          · intro _
            rfl
      | kill =>
          constructor
          · intro h
            simp [liveAfter] at h
          · rintro ⟨pre, post, hpre, hkill⟩
            cases pre with
            | nil => simp at hpre
            | cons p ps =>
                simp only [List.cons_append, List.cons.injEq] at hpre
                obtain ⟨rfl, -⟩ := hpre
                simp at hkill
      | mutate =>
          simp only [liveAfter]
          rw [ih]
          constructor
          · rintro ⟨pre, post, rfl, hkill⟩
            exact ⟨.mutate :: pre, post, rfl, by
              simp only [List.mem_cons, not_or]
              exact ⟨by decide, hkill⟩⟩
          · rintro ⟨pre, post, hpre, hkill⟩
            cases pre with
            | nil => simp at hpre
            | cons p ps =>
                simp only [List.cons_append, List.cons.injEq] at hpre
                obtain ⟨rfl, rfl⟩ := hpre
                exact ⟨ps, post, rfl, by
                  intro hmem
                  exact hkill (List.mem_cons_of_mem _ hmem)⟩
      | other =>
          simp only [liveAfter]
          rw [ih]
          constructor
          · rintro ⟨pre, post, rfl, hkill⟩
            exact ⟨.other :: pre, post, rfl, by
              simp only [List.mem_cons, not_or]
              exact ⟨by decide, hkill⟩⟩
          · rintro ⟨pre, post, hpre, hkill⟩
            cases pre with
            | nil => simp at hpre
            | cons p ps =>
                simp only [List.cons_append, List.cons.injEq] at hpre
                obtain ⟨rfl, rfl⟩ := hpre
                exact ⟨ps, post, rfl, by
                  intro hmem
                  exact hkill (List.mem_cons_of_mem _ hmem)⟩

/-- Soundness of the invalidation check: if it fires, there
    really is a mutation with a use of the loan after it and
    no kill in between. -/
theorem invalidated_sound {evs : List Event}
    (h : invalidated evs = true) :
    ∃ pre mid post, evs = pre ++ .mutate :: mid ++ .use :: post ∧
      .kill ∉ pre ∧ .kill ∉ mid := by
  induction evs with
  | nil => simp [invalidated] at h
  | cons e rest ih =>
      cases e with
      | use =>
          simp only [invalidated] at h
          obtain ⟨pre, mid, post, rfl, hk1, hk2⟩ := ih h
          exact ⟨.use :: pre, mid, post, rfl, by
            simp only [List.mem_cons, not_or]
            exact ⟨by decide, hk1⟩, hk2⟩
      | kill => simp [invalidated] at h
      | other =>
          simp only [invalidated] at h
          obtain ⟨pre, mid, post, rfl, hk1, hk2⟩ := ih h
          exact ⟨.other :: pre, mid, post, rfl, by
            simp only [List.mem_cons, not_or]
            exact ⟨by decide, hk1⟩, hk2⟩
      | mutate =>
          simp only [invalidated, Bool.or_eq_true] at h
          cases h with
          | inl hla =>
              obtain ⟨mid, post, hrest, hk⟩ :=
                liveAfter_spec.mp hla
              exact ⟨[], mid, post, by simp [hrest], by simp, hk⟩
          | inr hinv =>
              obtain ⟨pre, mid, post, rfl, hk1, hk2⟩ := ih hinv
              exact ⟨.mutate :: pre, mid, post, rfl, by
                simp only [List.mem_cons, not_or]
                exact ⟨by decide, hk1⟩, hk2⟩

/-- Completeness on a path: a mutation followed by a use
    with no kill in between is always caught. -/
theorem invalidated_complete {pre mid post : List Event}
    (hk1 : .kill ∉ pre) (hk2 : .kill ∉ mid) :
    invalidated (pre ++ .mutate :: mid ++ .use :: post) = true := by
  induction pre with
  | nil =>
      have hla : liveAfter (mid ++ .use :: post) = true :=
        liveAfter_spec.mpr ⟨mid, post, rfl, hk2⟩
      show invalidated (.mutate :: (mid ++ .use :: post)) = true
      simp [invalidated, hla]
  | cons e rest ih =>
      have hk1' : .kill ∉ rest := fun h =>
        hk1 (List.mem_cons_of_mem _ h)
      have hne : e ≠ .kill := fun h => hk1 (by simp [h])
      cases e with
      | kill => exact absurd rfl hne
      | use =>
          simp only [List.cons_append, invalidated]
          exact ih hk1'
      | other =>
          simp only [List.cons_append, invalidated]
          exact ih hk1'
      | mutate =>
          simp only [List.cons_append, invalidated, Bool.or_eq_true]
          right
          exact ih hk1'

/-- Branch join is union: a loan live after either branch is
    live before the join, and dead after both means dead. -/
theorem liveAfter_branch_join (a b : List Event) :
    (liveAfter a || liveAfter b) = true ↔
    liveAfter a = true ∨ liveAfter b = true := by
  simp [Bool.or_eq_true]

/- ── Trust zones and FFI boundary (XP3010–XP3014,
   XP3017/XP3018), mechanized core ─────────────────────
   A file extension is a capability zone (the sphere of
   protection of Dennis & Van Horn, "Programming
   Semantics for Multiprogrammed Computations", CACM
   1966: authority is what a computation's capability
   list grants, nothing else).  Logic (`.xh`) and UI
   (`.xui`) hold no FFI, unsafe/raw-pointer or ambient
   capability; Engine (`.xp0`) holds all of them behind
   safe pulse signatures; Beginner (`.xp`) keeps every
   capability in one file.  Data crosses a zone boundary
   by value copy, `own` transfer, immutable `ref` share,
   generational handle or an Engine FFI capsule — never
   by a mutable alias (XP3014).  The checker below is
   the decidable core of that rule: soundness says a
   program it accepts uses no capability outside its
   zone, completeness says a forbidden use is caught.

   The FFI half models the declared boundary, not the
   foreign implementation: a contract (nonnull, length,
   thread, callback terms) plus the call-site facts the
   compiler can prove, in the spirit of VeriFFI
   (Korkut, Stark & Appel, POPL 2025), where the
   interface specification is what the two sides are
   checked against — here only the XPhage side and the
   runtime callback guard are mechanized.  A pointer or
   callback extern with no contract is the XP3018 warn
   case, kept distinct from a violated contract
   (XP3017).  The callback guard is `ffi_callback_*`:
   alive runs the work, revoked returns -1 without
   touching it, freed is the panic case (`none` here);
   revoke is a one-way boundary, no transition
   resurrects a revoked or freed guard.  Foreign code
   that ignores the contract, a lying contract, and a
   call already running when revoke lands are outside
   this fragment, as on the surface. -/

inductive Zone where
  | logic | ui | engine | beginner
  deriving DecidableEq, Repr

/-- Capabilities a zone may hold.  `mutAlias` is the
    XP3014 crossing (a `mut_ref` returned from Logic/UI
    or passed into UI); a declared `mut_ref` lend into
    Logic is not a crossing and is not modelled here. -/
inductive Cap where
  | ffi | unsafePtr | ambient | mutAlias
  deriving DecidableEq, Repr

/-- The capability list of each zone (XP3010–XP3012,
    XP3014): restricted zones hold none of these,
    Engine and Beginner hold the implementation
    capabilities, and no zone may export a mutable
    alias across its boundary. -/
def zoneAllows : Zone → Cap → Bool
  | .engine, .mutAlias => false
  | .beginner, .mutAlias => false
  | .engine, _ => true
  | .beginner, _ => true
  | _, _ => false

theorem restricted_no_cap {z : Zone} {c : Cap}
    (hz : z = .logic ∨ z = .ui) :
    zoneAllows z c = false := by
  cases hz with
  | inl h => subst h; cases c <;> rfl
  | inr h => subst h; cases c <;> rfl

theorem mutAlias_never_allowed (z : Zone) :
    zoneAllows z .mutAlias = false := by
  cases z <;> rfl

theorem engine_holds_impl_caps {c : Cap}
    (hc : c ≠ .mutAlias) :
    zoneAllows .engine c = true ∧
      zoneAllows .beginner c = true := by
  cases c with
  | mutAlias => exact absurd rfl hc
  | _ => exact ⟨rfl, rfl⟩

/-- How data crosses a zone boundary. -/
inductive Cross where
  | byValue | ownTransfer | refShare | handle
  | ffiCapsule | mutAlias
  deriving DecidableEq, Repr

/-- Every crossing form is legal except the mutable
    alias: copy, transfer, immutable share, handle and
    the Engine FFI capsule are the declared routes. -/
def crossAllowed : Cross → Bool
  | .mutAlias => false
  | _ => true

theorem crossAllowed_iff {x : Cross} :
    crossAllowed x = true ↔ x ≠ .mutAlias := by
  cases x <;> simp [crossAllowed]

/-- One capability use at a site in some zone. -/
structure Use where
  zone : Zone
  cap : Cap
  deriving DecidableEq, Repr

/-- The zone checker core: every use in the program
    must be granted by its zone. -/
def zoneCheck (prog : List Use) : Bool :=
  prog.all fun u => zoneAllows u.zone u.cap

/-- Checker soundness: an accepted program contains
    no use outside its zone's capability list — in
    particular no FFI/unsafe/ambient use in Logic or
    UI and no mutable-alias crossing anywhere. -/
theorem zoneCheck_sound {prog : List Use}
    (h : zoneCheck prog = true) {u : Use}
    (hu : u ∈ prog) :
    zoneAllows u.zone u.cap = true := by
  unfold zoneCheck at h
  exact List.all_eq_true.mp h u hu

theorem zoneCheck_no_restricted_cap {prog : List Use}
    (h : zoneCheck prog = true) {u : Use}
    (hu : u ∈ prog)
    (hz : u.zone = .logic ∨ u.zone = .ui) : False := by
  have h1 := zoneCheck_sound h hu
  rw [restricted_no_cap hz] at h1
  exact Bool.false_ne_true h1

/-- Checker completeness: a single forbidden use
    anywhere in the program makes the check fail, so
    the XP3010–XP3014 finding is never silently
    dropped. -/
theorem zoneCheck_complete {prog : List Use} {u : Use}
    (hu : u ∈ prog)
    (hbad : zoneAllows u.zone u.cap = false) :
    zoneCheck prog = false := by
  unfold zoneCheck
  rw [List.all_eq_false]
  exact ⟨u, hu, by simp [hbad]⟩

/-- The declared FFI boundary terms the compiler
    checks (XP3017): pointer nonnull, buffer length,
    thread term and callback term.  Owner/free and
    encoding terms are auditable declarations with no
    provable call-site fact, so they are not modelled. -/
structure Contract where
  nonnull : Bool
  length : Bool
  threadSafe : Bool
  callbackScoped : Bool
  deriving DecidableEq, Repr

/-- Call-site facts the compiler can prove: a literal
    null, a negative length, a call from a child task,
    a stored callback. -/
structure CallSite where
  literalNull : Bool
  negativeLen : Bool
  fromChild : Bool
  storesCallback : Bool
  deriving DecidableEq, Repr

/-- A provable contract violation (XP3017): the site
    contradicts a declared term. -/
def contractViolated (c : Contract) (s : CallSite) :
    Bool :=
  (c.nonnull && s.literalNull) ||
  (c.length && s.negativeLen) ||
  (!c.threadSafe && s.fromChild) ||
  (c.callbackScoped && s.storesCallback)

/-- A site that respects every declared term is never
    flagged: no false XP3017 on a conforming call. -/
theorem contract_conforming_ok {c : Contract}
    {s : CallSite}
    (h1 : c.nonnull = true → s.literalNull = false)
    (h2 : c.length = true → s.negativeLen = false)
    (h3 : s.fromChild = true → c.threadSafe = true)
    (h4 : c.callbackScoped = true →
      s.storesCallback = false) :
    contractViolated c s = false := by
  unfold contractViolated
  cases hn : c.nonnull <;> cases hl : s.literalNull <;>
    cases hg : c.length <;> cases hd : s.negativeLen <;>
    cases ht : c.threadSafe <;> cases hc : s.fromChild <;>
    cases hk : c.callbackScoped <;>
    cases hs : s.storesCallback <;>
    simp_all

theorem contract_null_violation {c : Contract}
    {s : CallSite} (hc : c.nonnull = true)
    (hs : s.literalNull = true) :
    contractViolated c s = true := by
  simp [contractViolated, hc, hs]

theorem contract_length_violation {c : Contract}
    {s : CallSite} (hc : c.length = true)
    (hs : s.negativeLen = true) :
    contractViolated c s = true := by
  simp [contractViolated, hc, hs]

theorem contract_thread_violation {c : Contract}
    {s : CallSite} (hc : c.threadSafe = false)
    (hs : s.fromChild = true) :
    contractViolated c s = true := by
  simp [contractViolated, hc, hs]

theorem contract_callback_violation {c : Contract}
    {s : CallSite} (hc : c.callbackScoped = true)
    (hs : s.storesCallback = true) :
    contractViolated c s = true := by
  simp [contractViolated, hc, hs]

/-- XP3018 is a warning class of its own: a pointer or
    callback extern with no contract at all.  It is
    not a violation — there is no declared term to
    contradict — so existing bindings keep building. -/
def contractMissing (hasPtrOrCb : Bool)
    (c : Option Contract) : Bool :=
  hasPtrOrCb && c.isNone

theorem contractMissing_not_violation :
    contractMissing true none = true ∧
      ∀ c : Contract,
        contractMissing true (some c) = false := by
  refine ⟨rfl, fun c => ?_⟩
  simp [contractMissing]

/-- The runtime callback guard (`ffi_callback_*`). -/
inductive CbState where
  | alive | revoked | freed
  deriving DecidableEq, Repr

/-- Calling through the guard: alive runs the work,
    revoked returns -1 without touching it, freed is
    the named panic (`none` in this total form). -/
def cbCall (st : CbState) (work : Int) : Option Int :=
  match st with
  | .alive => some work
  | .revoked => some (-1)
  | .freed => none

theorem cbCall_alive (work : Int) :
    cbCall .alive work = some work := rfl

/-- The lifetime boundary: after revoke, no work
    value — whatever the captures held — is ever
    produced by a late call. -/
theorem cbCall_revoked (work : Int) :
    cbCall .revoked work = some (-1) := rfl

theorem cbCall_freed (work : Int) :
    cbCall .freed work = none := rfl

/-- Guard transitions: revoke closes an alive guard
    (and is idempotent, matching the surface CAS
    returning false when already revoked), free
    releases any guard, and nothing resurrects. -/
inductive CbAction where
  | revoke | free
  deriving DecidableEq, Repr

def cbStep : CbState → CbAction → CbState
  | .alive, .revoke => .revoked
  | .revoked, .revoke => .revoked
  | _, .free => .freed
  | .freed, .revoke => .freed

theorem cbStep_revoke_idempotent (st : CbState) :
    cbStep (cbStep st .revoke) .revoke =
      cbStep st .revoke := by
  cases st <;> rfl

/-- No resurrection: once revoked or freed, no action
    sequence step returns the guard to alive, so a
    late call can never run the work again. -/
theorem cbStep_no_resurrect {st : CbState}
    (h : st ≠ .alive) (a : CbAction) :
    cbStep st a ≠ .alive := by
  cases st with
  | alive => exact absurd rfl h
  | revoked => cases a <;> decide
  | freed => cases a <;> decide

/-- Revoke-then-call, the surface sequence: whatever
    the work would have returned, the guarded call
    after revoke is -1. -/
theorem cb_revoke_then_call (work : Int) :
    cbCall (cbStep .alive .revoke) work = some (-1) :=
  rfl

/-- The guard example, mirroring
    `tests/golden/task/ffi_callback_guard.xp`: alive
    call yields the work result, revoke, late call
    yields -1, second revoke changes nothing. -/
theorem cb_guard_example :
    cbCall .alive 42 = some 42 ∧
    cbCall (cbStep .alive .revoke) 42 = some (-1) ∧
    cbStep (cbStep .alive .revoke) .revoke = .revoked :=
  ⟨rfl, rfl, rfl⟩

/- ── Tri-modular assembly and flux (XP2021, XP3015),
   mechanized core ──────────────────────────────────
   The tri-modular split (.xh Logic declarations, .xui
   UI, .xp0 Engine bodies) assembles only when every
   body matches a declared signature exactly (XP2021:
   "signature does not match its definition") and when
   sibling layers merge without a name collision.  The
   two decidable checkers below are that assembly core:
   soundness says an accepted assembly has no unmatched
   body and no colliding sibling name, completeness
   says one unmatched body is caught.  Which file a
   declaration came from, layer detection by extension
   and the validate_layer warnings are not modelled.

   `flux` is the language's only module-level mutable
   state: a cell store read and written by copy, with
   the compiler dependency observer re-rendering exactly
   the flux-bound Vision nodes whose flux changed.  A
   flux cell is a behaviour in the sense of Elliott &
   Hudak, "Functional Reactive Animation" (ICFP 1997):
   a time-varying reactive value, here sampled at
   assignment points rather than continuously; the
   observer is the demanded-dependency walk of Hammer,
   Phang, Hicks & Foster, "Adapton: Composable,
   Demand-Driven Incremental Computation" (PLDI 2014),
   reduced to its one-step core — a write dirties
   exactly the nodes whose recorded dependency set
   contains the written cell, no more (nothing
   unrelated re-renders) and no less (every bound node
   does).  A node whose render respects its dependency
   set (stores agreeing on the deps render alike) is
   proved unchanged by a write outside its deps, which
   is what makes skipping its re-render sound.  A
   batch of writes (`fluxBatch`) lands in full before
   the batch observer re-renders exactly the nodes
   depending on a written cell, so no node renders a
   half-updated store — the glitch of Cooper &
   Krishnamurthi (ESOP 2006); batch composition,
   last-write-wins, unwritten cells untouched and
   disjoint batches commuting are proved.  An
   Echo/task child touching flux is XP3015 — flux is
   unsynchronized shared mutable state — modelled as
   the same checker shape as the zone core: snapshot,
   channel and atomic touches cross into a child, a
   flux touch never does.  Real rendering, the Fusion
   engine, emit/absorb handler order and thread
   scheduling are not modelled. -/

/-- One declared pulse signature: name, arity and a
    return-type tag.  Parameter modes and types beyond
    arity are the surface checker's, not this core's. -/
structure Sig where
  name : String
  arity : Nat
  ret : Nat
  deriving DecidableEq, Repr

/-- Tri-modular assembly check (XP2021 core): every
    body signature must be declared. -/
def assemblyCheck (sigs bodies : List Sig) : Bool :=
  bodies.all fun b => decide (b ∈ sigs)

/-- Assembly soundness: an accepted assembly has no
    body without a matching declaration. -/
theorem assemblyCheck_sound {sigs bodies : List Sig}
    (h : assemblyCheck sigs bodies = true) {b : Sig}
    (hb : b ∈ bodies) : b ∈ sigs := by
  unfold assemblyCheck at h
  have := List.all_eq_true.mp h b hb
  exact of_decide_eq_true this

/-- Assembly completeness: one unmatched body fails
    the check, so XP2021 is never silently dropped. -/
theorem assemblyCheck_complete {sigs bodies : List Sig}
    {b : Sig} (hb : b ∈ bodies) (hbad : b ∉ sigs) :
    assemblyCheck sigs bodies = false := by
  unfold assemblyCheck
  rw [List.all_eq_false]
  exact ⟨b, hb, by simp [hbad]⟩

/-- Sibling-layer merge check: no name declared in one
    layer is declared again in the sibling layer. -/
def mergeCheck (a b : List Sig) : Bool :=
  a.all fun s => decide (s.name ∉ b.map Sig.name)

/-- Merge soundness: in an accepted merge, no two
    declarations from opposite layers share a name, so
    the merged program has no ambiguous symbol. -/
theorem mergeCheck_sound {a b : List Sig}
    (h : mergeCheck a b = true) {s t : Sig}
    (hs : s ∈ a) (ht : t ∈ b) : s.name ≠ t.name := by
  unfold mergeCheck at h
  have h1 := of_decide_eq_true
    (List.all_eq_true.mp h s hs)
  intro hname
  apply h1
  rw [hname]
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

/-- The flux cell store: module-level cells by index,
    values read and written by copy. -/
abbrev FluxStore := List Int

def fluxGet (s : FluxStore) (i : Nat) : Option Int :=
  s[i]?

/-- Assignment to a flux cell.  Writing past the last
    declared cell is the identity in this total form;
    the surface has no such cell to name. -/
def fluxSet : FluxStore → Nat → Int → FluxStore
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: fluxSet xs i v

theorem fluxSet_length (s : FluxStore) (i : Nat)
    (v : Int) : (fluxSet s i v).length = s.length := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [fluxSet, ih]

/-- Read-over-write, same cell: after assignment the
    cell reads back the assigned value. -/
theorem fluxSet_get_same {s : FluxStore} {i : Nat}
    (hi : i < s.length) (v : Int) :
    fluxGet (fluxSet s i v) i = some v := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [fluxSet, fluxGet, List.getElem?_cons_succ]
      exact ih (by simpa using hi)

/-- Read-over-write, other cell: assignment never
    disturbs a different flux cell. -/
theorem fluxSet_get_other {s : FluxStore} {i j : Nat}
    (hij : i ≠ j) (v : Int) :
    fluxGet (fluxSet s i v) j = fluxGet s j := by
  induction s generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [fluxSet, fluxGet,
          List.getElem?_cons_succ]
        exact ih (fun h => hij (by rw [h]))

/-- Last assignment wins on the same cell. -/
theorem fluxSet_set_same (s : FluxStore) (i : Nat)
    (v w : Int) :
    fluxSet (fluxSet s i v) i w = fluxSet s i w := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [fluxSet, ih]

/-- Assignments to distinct cells commute: the final
    store does not depend on their order. -/
theorem fluxSet_comm {s : FluxStore} {i j : Nat}
    (hij : i ≠ j) (v w : Int) :
    fluxSet (fluxSet s i v) j w =
      fluxSet (fluxSet s j w) i v := by
  induction s generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [fluxSet]
        rw [ih (fun h => hij (by rw [h]))]

/-- A flux-bound Vision node: the flux cells its
    template reads, and its render as a function of
    the store. -/
structure VisionNode where
  deps : List Nat
  render : FluxStore → Int

/-- The dependency observer: exactly the bound nodes
    whose dependency set contains the changed cell
    re-render. -/
def observerRerender (nodes : List VisionNode)
    (changed : Nat) : List VisionNode :=
  nodes.filter fun n => changed ∈ n.deps

/-- Observer exactness: a node re-renders after a
    write iff it is bound and depends on the written
    cell — nothing unrelated, nothing bound missed. -/
theorem mem_observerRerender {nodes : List VisionNode}
    {changed : Nat} {n : VisionNode} :
    n ∈ observerRerender nodes changed ↔
      n ∈ nodes ∧ changed ∈ n.deps := by
  simp [observerRerender]

/-- A render respects its dependency set when stores
    agreeing on every dependency render alike — the
    property the compiler's dependency recording
    gives a flux-bound template. -/
def DepRespect (n : VisionNode) : Prop :=
  ∀ s t : FluxStore,
    (∀ i ∈ n.deps, fluxGet s i = fluxGet t i) →
    n.render s = n.render t

/-- Skipping is sound: a dependency-respecting node
    that does not depend on the written cell renders
    the same after the write, so the observer leaving
    it alone cannot show stale output. -/
theorem render_unchanged_of_not_dep {n : VisionNode}
    (hr : DepRespect n) {changed : Nat}
    (hnd : changed ∉ n.deps) (s : FluxStore)
    (v : Int) :
    n.render (fluxSet s changed v) = n.render s := by
  apply hr
  intro i hi
  exact fluxSet_get_other
    (fun h => hnd (by rw [h]; exact hi)) v


/-- Writing past the last declared cell changes
    nothing observable. -/
theorem fluxSet_get_oob {s : FluxStore} {i : Nat}
    (hi : ¬ i < s.length) (v : Int) :
    fluxGet (fluxSet s i v) i = fluxGet s i := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [fluxSet, fluxGet,
        List.getElem?_cons_succ]
      exact ih (by simpa using hi)

/-- Bound nodes see the new value: a node depending
    on the written cell is re-rendered, and its render
    is taken from the updated store. -/
theorem bound_node_rerenders {nodes : List VisionNode}
    {n : VisionNode} (hn : n ∈ nodes) {changed : Nat}
    (hd : changed ∈ n.deps) (s : FluxStore) (v : Int) :
    n ∈ observerRerender nodes changed ∧
      fluxGet (fluxSet s changed v) changed =
        if changed < s.length then some v
        else fluxGet s changed := by
  refine ⟨mem_observerRerender.mpr ⟨hn, hd⟩, ?_⟩
  by_cases h : changed < s.length
  · simp only [h, ↓reduceIte]; exact fluxSet_get_same h v
  · simp only [h, ↓reduceIte]; exact fluxSet_get_oob h v

/-- A batch of flux writes applied as one step: every
    assignment lands before the observer re-renders, so
    a node depending on two written cells renders once
    from the final store and never from a half-updated
    one.  That half-updated render is the glitch of
    Cooper & Krishnamurthi, "Embedding Dynamic Dataflow
    in a Call-by-Value Language" (ESOP 2006) — a signal
    recomputed before all of its inputs are up to date;
    applying the writes first and notifying once is
    this fragment's glitch-free core, in its own form.
    Writes apply left to right, so a later write to a
    cell wins over an earlier one in the same batch. -/
def fluxBatch (s : FluxStore)
    (ws : List (Nat × Int)) : FluxStore :=
  ws.foldl (fun t w => fluxSet t w.1 w.2) s

theorem fluxBatch_nil (s : FluxStore) :
    fluxBatch s [] = s := rfl

theorem fluxBatch_cons (s : FluxStore) (w : Nat × Int)
    (ws : List (Nat × Int)) :
    fluxBatch s (w :: ws) =
      fluxBatch (fluxSet s w.1 w.2) ws := rfl

theorem fluxBatch_singleton (s : FluxStore) (i : Nat)
    (v : Int) :
    fluxBatch s [(i, v)] = fluxSet s i v := rfl

/-- Batches compose: two batches in sequence are one
    concatenated batch, so grouping writes cannot
    change the final store. -/
theorem fluxBatch_append (s : FluxStore)
    (ws us : List (Nat × Int)) :
    fluxBatch s (ws ++ us) =
      fluxBatch (fluxBatch s ws) us := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append, fluxBatch_cons]
    exact ih _

theorem fluxBatch_length (s : FluxStore)
    (ws : List (Nat × Int)) :
    (fluxBatch s ws).length = s.length := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [fluxBatch_cons, ih, fluxSet_length]

/-- A cell no write in the batch names reads exactly
    as before the batch. -/
theorem fluxBatch_get_of_not_mem {s : FluxStore}
    {ws : List (Nat × Int)} {i : Nat}
    (hi : i ∉ ws.map Prod.fst) :
    fluxGet (fluxBatch s ws) i = fluxGet s i := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [fluxBatch_cons,
      ih (fun h => hi (List.mem_cons_of_mem _ h)),
      fluxSet_get_other
        (fun h => hi (by simp [← h]))]

/-- The last write to a cell in a batch is the value
    read back: earlier writes to it are overwritten
    before any observer runs. -/
theorem fluxBatch_get_append_last {s : FluxStore}
    {ws : List (Nat × Int)} {i : Nat} {v : Int}
    (hi : i < s.length) :
    fluxGet (fluxBatch s (ws ++ [(i, v)])) i =
      some v := by
  rw [fluxBatch_append, fluxBatch_singleton]
  exact fluxSet_get_same
    (by rw [fluxBatch_length]; exact hi) v

/-- A write to a cell outside a batch commutes with
    the whole batch. -/
theorem fluxSet_fluxBatch_comm {s : FluxStore}
    {ws : List (Nat × Int)} {i : Nat} {v : Int}
    (hi : i ∉ ws.map Prod.fst) :
    fluxSet (fluxBatch s ws) i v =
      fluxBatch (fluxSet s i v) ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    have hwi : w.1 ≠ i :=
      fun h => hi (by simp [← h])
    rw [fluxBatch_cons,
      ih (fun h => hi (List.mem_cons_of_mem _ h)),
      fluxBatch_cons, fluxSet_comm hwi]

/-- Batches writing disjoint cells commute: their
    relative order cannot change the final store. -/
theorem fluxBatch_comm_of_disjoint {s : FluxStore}
    {ws us : List (Nat × Int)}
    (hdisj : ∀ w ∈ ws, ∀ u ∈ us, w.1 ≠ u.1) :
    fluxBatch (fluxBatch s ws) us =
      fluxBatch (fluxBatch s us) ws := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih =>
    have hu : u.1 ∉ ws.map Prod.fst := by
      intro h
      obtain ⟨w, hw, hwu⟩ := List.mem_map.mp h
      exact hdisj w hw u List.mem_cons_self
        (by rw [hwu])
    rw [fluxBatch_cons, fluxBatch_cons,
      fluxSet_fluxBatch_comm hu,
      ih (fun w hw u' hu' =>
        hdisj w hw u' (List.mem_cons_of_mem _ hu'))]

/-- The batch observer: exactly the bound nodes
    depending on at least one written cell re-render,
    once, after every write has landed. -/
def observerBatchRerender (nodes : List VisionNode)
    (ws : List (Nat × Int)) : List VisionNode :=
  nodes.filter fun n =>
    decide (∃ w ∈ ws, w.1 ∈ n.deps)

/-- Batch observer exactness: a node re-renders after
    a batch iff it is bound and depends on a written
    cell — nothing unrelated, nothing bound missed. -/
theorem mem_observerBatchRerender
    {nodes : List VisionNode} {ws : List (Nat × Int)}
    {n : VisionNode} :
    n ∈ observerBatchRerender nodes ws ↔
      n ∈ nodes ∧ ∃ w ∈ ws, w.1 ∈ n.deps := by
  simp [observerBatchRerender]

/-- Skipping is sound for a batch: a
    dependency-respecting node depending on no written
    cell renders the same after the batch, so leaving
    it alone cannot show stale output. -/
theorem render_unchanged_of_batch_not_dep
    {n : VisionNode} (hr : DepRespect n)
    {ws : List (Nat × Int)}
    (hnd : ∀ w ∈ ws, w.1 ∉ n.deps) (s : FluxStore) :
    n.render (fluxBatch s ws) = n.render s := by
  apply hr
  intro i hi
  apply fluxBatch_get_of_not_mem
  intro hmem
  obtain ⟨w, hw, hwi⟩ := List.mem_map.mp hmem
  exact hnd w hw (by rw [hwi]; exact hi)

/-- The batch example: a node bound to both written
    cells re-renders and renders from the final store
    (both new values, never a half-updated pair),
    while a node bound elsewhere is left alone. -/
theorem flux_batch_example :
    let both : VisionNode :=
      ⟨[0, 1], fun s =>
        (fluxGet s 0).getD 0 + (fluxGet s 1).getD 0⟩
    let other : VisionNode :=
      ⟨[2], fun s => (fluxGet s 2).getD 0⟩
    both ∈ observerBatchRerender [both, other]
        [(0, 1), (1, 20)] ∧
    other ∉ observerBatchRerender [both, other]
        [(0, 1), (1, 20)] ∧
    both.render (fluxBatch [0, 10, 7]
        [(0, 1), (1, 20)]) = 21 ∧
    other.render (fluxBatch [0, 10, 7]
        [(0, 1), (1, 20)]) = 7 :=
  ⟨by simp [observerBatchRerender],
   by simp [observerBatchRerender], rfl, rfl⟩

/-- What an Echo/task child may touch (XP3015):
    snapshot captures, channels and atomics cross;
    flux — unsynchronized shared mutable state —
    never does. -/
inductive ChildTouch where
  | fluxTouch | snapshot | channel | atomic
  deriving DecidableEq, Repr

def childTouchAllowed : ChildTouch → Bool
  | .fluxTouch => false
  | _ => true

/-- The XP3015 checker core over a child's touches. -/
def childCheck (touches : List ChildTouch) : Bool :=
  touches.all childTouchAllowed

/-- Checker soundness: an accepted child touches no
    flux, so no unsynchronized shared mutable state
    is reached from a child task. -/
theorem childCheck_no_flux {touches : List ChildTouch}
    (h : childCheck touches = true)
    (ht : ChildTouch.fluxTouch ∈ touches) : False := by
  unfold childCheck at h
  have := List.all_eq_true.mp h _ ht
  simp [childTouchAllowed] at this

/-- Checker completeness: one flux touch anywhere in
    the child fails the check. -/
theorem childCheck_complete
    {touches : List ChildTouch}
    (ht : ChildTouch.fluxTouch ∈ touches) :
    childCheck touches = false := by
  unfold childCheck
  rw [List.all_eq_false]
  exact ⟨_, ht, by decide⟩

/-- The flux example: two cells, a counter node bound
    to cell 0 and a label node bound to cell 1.
    Writing cell 0 re-renders only the counter node,
    which then renders the new value, while the label
    node's render is unchanged. -/
theorem flux_observer_example :
    let counter : VisionNode :=
      ⟨[0], fun s => (fluxGet s 0).getD 0⟩
    let label : VisionNode :=
      ⟨[1], fun s => (fluxGet s 1).getD 0⟩
    counter ∈ observerRerender [counter, label] 0 ∧
    label ∉ observerRerender [counter, label] 0 ∧
    counter.render (fluxSet [0, 10] 0 1) = 1 ∧
    label.render (fluxSet [0, 10] 0 1) = 10 :=
  ⟨by simp [observerRerender], by simp [observerRerender],
    rfl, rfl⟩



/- ── Send/Sync structural summary core (XP3016/XP3019) ──
   The compiler derives a two-bit summary for every type
   with no annotation written: fields, collection
   elements and generic arguments recurse and combine by
   conjunction, a raw pointer or `flux` anywhere inside
   poisons both bits, a closure type is Send but never
   Sync (its snapshot environment may mutate captures),
   `ref T` is Send exactly when `T` is Sync, `mut_ref T`
   is Send exactly when `T` is Send and never Sync, and
   `own T` is `T`'s summary — the auto-trait derivation
   of the Rust Reference / Rustonomicon ("Send and
   Sync": a type composed entirely of Send/Sync types
   is Send/Sync; raw pointers are neither), in this
   fragment's own form.  Recursive types are the
   compiler's coinductive visiting-set case and generic
   parameters its trusted leaves; neither is modelled
   here, and no thread semantics is claimed — this is
   the summary algebra the XP3016/XP3019 judgement
   reads. -/

/-- The type shapes the summary recurses over.  `pair`
    is the two-field aggregate / tuple core; wider
    aggregates are nested pairs, and `generic` is a
    one-argument container (`Vec<T>`, `Set<T>`,
    `Option<T>`) whose summary is its element's. -/
inductive SType where
  | scalar
  | rawPtr
  | flux
  | closure
  /-- Channel, atomic, mutex, generational handle:
      synchronized leaves that cross freely. -/
  | syncLeaf
  | ref (inner : SType)
  | mutRef (inner : SType)
  | own (inner : SType)
  | generic (inner : SType)
  | pair (a b : SType)
  deriving DecidableEq, Repr

/-- The two-bit summary: `(send, sync)`. -/
def sendSync : SType → Bool × Bool
  | .scalar => (true, true)
  | .rawPtr => (false, false)
  | .flux => (false, false)
  | .closure => (true, false)
  | .syncLeaf => (true, true)
  | .ref inner => ((sendSync inner).2, (sendSync inner).2)
  | .mutRef inner => ((sendSync inner).1, false)
  | .own inner => sendSync inner
  | .generic inner => sendSync inner
  | .pair a b =>
      ((sendSync a).1 && (sendSync b).1,
       (sendSync a).2 && (sendSync b).2)

def isSend (t : SType) : Bool := (sendSync t).1
def isSync (t : SType) : Bool := (sendSync t).2

/-- Aggregate Send is exactly both parts Send: the
    conjunction the field/element recursion computes. -/
theorem pair_send_iff {a b : SType} :
    isSend (.pair a b) = true ↔
    isSend a = true ∧ isSend b = true := by
  simp [isSend, sendSync]

theorem pair_sync_iff {a b : SType} :
    isSync (.pair a b) = true ↔
    isSync a = true ∧ isSync b = true := by
  simp [isSync, sendSync]

/-- `ref T` crosses exactly when `T` may be shared:
    Send of a borrow is Sync of the referent. -/
theorem ref_send_iff_sync {t : SType} :
    isSend (.ref t) = isSync t := rfl

theorem ref_sync_iff_sync {t : SType} :
    isSync (.ref t) = isSync t := rfl

/-- Exclusive access is never Sync, whatever it
    borrows; its Send bit is the referent's. -/
theorem mutRef_never_sync (t : SType) :
    isSync (.mutRef t) = false := rfl

theorem mutRef_send {t : SType} :
    isSend (.mutRef t) = isSend t := rfl

/-- A closure value may move to one child (Send) but
    may not be shared between tasks (not Sync): the
    XP3019 closure-field case. -/
theorem closure_send_not_sync :
    isSend .closure = true ∧ isSync .closure = false :=
  ⟨rfl, rfl⟩

/-- Does a raw pointer occur anywhere inside? -/
def containsRaw : SType → Bool
  | .rawPtr => true
  | .ref inner => containsRaw inner
  | .mutRef inner => containsRaw inner
  | .own inner => containsRaw inner
  | .generic inner => containsRaw inner
  | .pair a b => containsRaw a || containsRaw b
  | _ => false

/-- A raw pointer anywhere inside poisons both bits:
    the XP3016 judgement never has to look past the
    summary to find it. -/
theorem containsRaw_poisons {t : SType}
    (h : containsRaw t = true) :
    isSend t = false ∧ isSync t = false := by
  induction t with
  | scalar => simp [containsRaw] at h
  | rawPtr => exact ⟨rfl, rfl⟩
  | flux => simp [containsRaw] at h
  | closure => simp [containsRaw] at h
  | syncLeaf => simp [containsRaw] at h
  | ref inner ih =>
      have := ih h
      have h2 : (sendSync inner).2 = false := this.2
      exact ⟨by simp [isSend, sendSync, h2],
             by simp [isSync, sendSync, h2]⟩
  | mutRef inner ih =>
      have := ih h
      have h1 : (sendSync inner).1 = false := this.1
      exact ⟨by simp [isSend, sendSync, h1], rfl⟩
  | own inner ih => exact ih h
  | generic inner ih => exact ih h
  | pair a b iha ihb =>
      simp only [containsRaw, Bool.or_eq_true] at h
      rcases h with h | h
      · have := iha h
        have h1 : (sendSync a).1 = false := this.1
        have h2 : (sendSync a).2 = false := this.2
        exact ⟨by simp [isSend, sendSync, h1],
               by simp [isSync, sendSync, h2]⟩
      · have := ihb h
        have h1 : (sendSync b).1 = false := this.1
        have h2 : (sendSync b).2 = false := this.2
        exact ⟨by simp [isSend, sendSync, h1],
               by simp [isSync, sendSync, h2]⟩

/-- Does unsynchronized shared mutable state (`flux`)
    occur anywhere inside? -/
def containsFlux : SType → Bool
  | .flux => true
  | .ref inner => containsFlux inner
  | .mutRef inner => containsFlux inner
  | .own inner => containsFlux inner
  | .generic inner => containsFlux inner
  | .pair a b => containsFlux a || containsFlux b
  | _ => false

theorem containsFlux_poisons {t : SType}
    (h : containsFlux t = true) :
    isSend t = false ∧ isSync t = false := by
  induction t with
  | scalar => simp [containsFlux] at h
  | rawPtr => simp [containsFlux] at h
  | flux => exact ⟨rfl, rfl⟩
  | closure => simp [containsFlux] at h
  | syncLeaf => simp [containsFlux] at h
  | ref inner ih =>
      have := ih h
      have h2 : (sendSync inner).2 = false := this.2
      exact ⟨by simp [isSend, sendSync, h2],
             by simp [isSync, sendSync, h2]⟩
  | mutRef inner ih =>
      have := ih h
      have h1 : (sendSync inner).1 = false := this.1
      exact ⟨by simp [isSend, sendSync, h1], rfl⟩
  | own inner ih => exact ih h
  | generic inner ih => exact ih h
  | pair a b iha ihb =>
      simp only [containsFlux, Bool.or_eq_true] at h
      rcases h with h | h
      · have := iha h
        have h1 : (sendSync a).1 = false := this.1
        have h2 : (sendSync a).2 = false := this.2
        exact ⟨by simp [isSend, sendSync, h1],
               by simp [isSync, sendSync, h2]⟩
      · have := ihb h
        have h1 : (sendSync b).1 = false := this.1
        have h2 : (sendSync b).2 = false := this.2
        exact ⟨by simp [isSend, sendSync, h1],
               by simp [isSync, sendSync, h2]⟩

/-- The capture judgement in core form: a value
    capture crosses into a child exactly when it is
    both Send (XP3016) and Sync (XP3019); a `ref` /
    `mut_ref` alias capture is rejected outright,
    whatever its summary, because the child may
    outlive the borrowed frame. -/
inductive Capture where
  | value (t : SType)
  | aliasRef (t : SType)
  | aliasMutRef (t : SType)
  deriving DecidableEq, Repr

def captureOk : Capture → Bool
  | .value t => isSend t && isSync t
  | .aliasRef _ => false
  | .aliasMutRef _ => false

theorem captureOk_value_iff {t : SType} :
    captureOk (.value t) = true ↔
    isSend t = true ∧ isSync t = true := by
  simp [captureOk]

theorem alias_capture_never_ok (t : SType) :
    captureOk (.aliasRef t) = false ∧
    captureOk (.aliasMutRef t) = false :=
  ⟨rfl, rfl⟩

/-- The summary example: a forge holding a channel
    and a `Vec<int>` crosses freely; the same forge
    with a raw-pointer field, or a closure field
    shared between tasks, does not. -/
theorem send_sync_example :
    captureOk (.value (.pair .syncLeaf
      (.generic .scalar))) = true ∧
    captureOk (.value (.pair .syncLeaf
      .rawPtr)) = false ∧
    isSend (.pair .scalar .closure) = true ∧
    isSync (.pair .scalar .closure) = false :=
  ⟨rfl, rfl, rfl, rfl⟩



/- ── Probe exhaustiveness / usefulness core ──
   A probe guarantees some arm runs when it is
   exhaustive: a wildcard arm, or every variant of
   the enum named — the constructor-coverage case the
   loan solver's join kill reads.  Both exhaustiveness
   and arm redundancy are the one usefulness question
   (Maranget, "Warnings for pattern matching", JFP
   2007): a pattern is useful against the arms above
   it when some value matches it and none of them; a
   probe is exhaustive exactly when the wildcard is
   not useful against all its arms, and an arm is
   redundant exactly when it is not useful against
   the arms above it.  This core is the flat
   constructor case (variant tags plus wildcard, no
   nested patterns, no guards — the surface has none
   that can make an arm fail); nested-pattern
   usefulness and witness printing are not modelled. -/

/-- One probe arm pattern: a variant tag, or the
    wildcard. -/
inductive Pat where
  | tag (n : Nat)
  | wild
  deriving DecidableEq, Repr

def patMatches : Pat → Nat → Bool
  | .tag n, v => n == v
  | .wild, _ => true

/-- Is some arm matching this variant? -/
def coveredBy (arms : List Pat) (v : Nat) : Bool :=
  arms.any (fun p => patMatches p v)

/-- Exhaustive over a closed variant set: every
    variant is covered by some arm. -/
def exhaustive (variants : List Nat)
    (arms : List Pat) : Bool :=
  variants.all (coveredBy arms)

/-- Maranget usefulness, flat case: the candidate
    matches some variant no earlier arm matches. -/
def useful (variants : List Nat) (before : List Pat)
    (cand : Pat) : Bool :=
  variants.any (fun v =>
    patMatches cand v && !coveredBy before v)

/-- Exhaustiveness is the wildcard not being useful:
    the one-question form of the check. -/
theorem exhaustive_iff_wild_not_useful
    {variants : List Nat} {arms : List Pat} :
    exhaustive variants arms = true ↔
    useful variants arms .wild = false := by
  unfold exhaustive useful coveredBy patMatches
  simp [List.all_eq_true, List.any_eq_true]

/-- A wildcard arm makes any probe exhaustive over
    any variant set. -/
theorem wild_arm_exhaustive {variants : List Nat}
    {arms : List Pat} (h : Pat.wild ∈ arms) :
    exhaustive variants arms = true := by
  unfold exhaustive coveredBy
  rw [List.all_eq_true]
  intro v _
  rw [List.any_eq_true]
  exact ⟨.wild, h, rfl⟩

/-- Naming every variant is exhaustive, with no
    wildcard needed: constructor coverage. -/
theorem all_variants_named_exhaustive
    {variants : List Nat}
    (arms : List Pat)
    (h : ∀ v ∈ variants, Pat.tag v ∈ arms) :
    exhaustive variants arms = true := by
  unfold exhaustive coveredBy
  rw [List.all_eq_true]
  intro v hv
  rw [List.any_eq_true]
  exact ⟨.tag v, h v hv, by simp [patMatches]⟩

/-- A missing variant is a witness against
    exhaustiveness: the value no arm accepts. -/
theorem missing_variant_not_exhaustive
    {variants : List Nat} {arms : List Pat}
    {v : Nat} (hv : v ∈ variants)
    (h : coveredBy arms v = false) :
    exhaustive variants arms = false := by
  unfold exhaustive
  rw [List.all_eq_false]
  exact ⟨v, hv, by simp [h]⟩

/-- An arm after a wildcard is redundant: not useful
    against the arms above it, whatever it names. -/
theorem arm_after_wild_not_useful
    {variants : List Nat} {before : List Pat}
    (h : Pat.wild ∈ before) (cand : Pat) :
    useful variants before cand = false := by
  unfold useful coveredBy
  rw [List.any_eq_false]
  intro v _
  have hcov : (before.any
      (fun p => patMatches p v)) = true := by
    rw [List.any_eq_true]
    exact ⟨.wild, h, rfl⟩
  simp [hcov]

/-- A duplicated tag arm is redundant: the first arm
    already covers everything the second could. -/
theorem duplicate_tag_not_useful
    {variants : List Nat} {before : List Pat}
    {n : Nat} (h : Pat.tag n ∈ before) :
    useful variants before (.tag n) = false := by
  unfold useful coveredBy
  rw [List.any_eq_false]
  intro v _
  by_cases hv : n = v
  · subst hv
    have hcov : (before.any
        (fun p => patMatches p n)) = true := by
      rw [List.any_eq_true]
      exact ⟨.tag n, h, by simp [patMatches]⟩
    simp [hcov]
  · simp [patMatches, hv]

/-- A tag arm naming an uncovered variant is useful:
    redundancy is decided, not guessed. -/
theorem uncovered_tag_useful
    {variants : List Nat} {before : List Pat}
    {n : Nat} (hn : n ∈ variants)
    (h : coveredBy before n = false) :
    useful variants before (.tag n) = true := by
  unfold useful
  rw [List.any_eq_true]
  exact ⟨n, hn, by simp [patMatches, h]⟩

/-- The exhaustiveness example: `Option`-shaped
    variants 0/1 need both arms or a wildcard; one
    arm alone leaves variant 1 as the witness, and
    repeating an arm adds nothing. -/
theorem exhaustiveness_example :
    exhaustive [0, 1] [.tag 0, .tag 1] = true ∧
    exhaustive [0, 1] [.tag 0] = false ∧
    exhaustive [0, 1] [.tag 0, .wild] = true ∧
    useful [0, 1] [.tag 0] (.tag 0) = false ∧
    useful [0, 1] [.tag 0] (.tag 1) = true :=
  ⟨by decide, by decide, by decide, by decide,
   by decide⟩



/- ── Ownership checker core (XP3001/XP3002/XP3004) ──
   The flow-sensitive live/moved discipline of the
   formal core, as a checker over operation sequences:
   reading or moving a moved binding is XP3001,
   reinitialising it makes it live again, a call's
   argument modes obey aliasing-XOR-mutability within
   the call (a `mut_ref` argument excludes every other
   argument naming the same variable, and a variable
   appears at most once among `own`/`mut_ref`
   arguments — XP3002), a branch join keeps a binding
   live exactly when both arms do, and a loop body
   that moves an outer binding is XP3004 because the
   second iteration would read a moved value.  The
   affine discipline (a value used at most once as
   owner) is Girard's linear logic read through
   Rust's ownership rules; partial moves, field
   places and the loan solver's per-point liveness
   are the compiler's finer analyses, not modelled
   here. -/

/-- Live/moved state per binding. -/
abbrev OwnState := List (String × Bool)

def liveOf : OwnState → String → Bool
  | [], _ => false
  | (y, b) :: rest, x => if y = x then b else liveOf rest x

def setLive : OwnState → String → Bool → OwnState
  | [], x, b => [(x, b)]
  | (y, b') :: rest, x, b =>
      if y = x then (y, b) :: rest
      else (y, b') :: setLive rest x b

theorem liveOf_setLive_same (st : OwnState)
    (x : String) (b : Bool) :
    liveOf (setLive st x b) x = b := by
  induction st with
  | nil => simp [setLive, liveOf]
  | cons hd rest ih =>
      obtain ⟨y, b'⟩ := hd
      by_cases h : y = x
      · subst h; simp [setLive, liveOf]
      · simp [setLive, liveOf, h, ih]

theorem liveOf_setLive_other {st : OwnState}
    {x y : String} (h : y ≠ x) (b : Bool) :
    liveOf (setLive st x b) y = liveOf st y := by
  induction st with
  | nil => simp [setLive, liveOf, Ne.symm h]
  | cons hd rest ih =>
      obtain ⟨z, b'⟩ := hd
      by_cases hz : z = x
      · subst hz
        simp [setLive, liveOf, show z ≠ y from fun e => h e.symm]
      · by_cases hy : z = y
        · subst hy; simp [setLive, liveOf, hz]
        · simp [setLive, liveOf, hz, hy, ih]

/-- One ownership operation on a binding. -/
inductive OwnOp where
  | read (x : String)
  | move (x : String)
  | reinit (x : String)
  deriving DecidableEq, Repr

/-- The checker step: `none` is the diagnostic
    (XP3001 for a read/move of a moved binding). -/
def ownStep (st : OwnState) : OwnOp → Option OwnState
  | .read x => if liveOf st x then some st else none
  | .move x =>
      if liveOf st x then some (setLive st x false)
      else none
  | .reinit x => some (setLive st x true)

def ownRun (st : OwnState) : List OwnOp → Option OwnState
  | [] => some st
  | op :: ops =>
      match ownStep st op with
      | some st' => ownRun st' ops
      | none => none

/-- Use after move is rejected, whatever follows. -/
theorem move_then_read_rejected {st : OwnState}
    {x : String} (h : liveOf st x = true)
    (ops : List OwnOp) :
    ownRun st (.move x :: .read x :: ops) = none := by
  simp [ownRun, ownStep, h, liveOf_setLive_same]

/-- Double move is rejected the same way. -/
theorem double_move_rejected {st : OwnState}
    {x : String} (h : liveOf st x = true)
    (ops : List OwnOp) :
    ownRun st (.move x :: .move x :: ops) = none := by
  simp [ownRun, ownStep, h, liveOf_setLive_same]

/-- Reinitialising a moved binding makes it readable
    again, and touches no other binding. -/
theorem reinit_restores {st : OwnState} {x y : String}
    (h : y ≠ x) :
    ownRun st [.move x, .reinit x, .read x] =
      (if liveOf st x then
        some (setLive (setLive st x false) x true)
      else none) ∧
    liveOf (setLive st x true) y = liveOf st y := by
  constructor
  · by_cases hx : liveOf st x = true
    · simp [ownRun, ownStep, hx, liveOf_setLive_same]
    · simp [ownRun, ownStep, hx]
  · exact liveOf_setLive_other h true

/-- Branch join: live after the join exactly when
    live at the end of every arm. -/
def joinLive (a b : OwnState) (x : String) : Bool :=
  liveOf a x && liveOf b x

theorem joinLive_iff {a b : OwnState} {x : String} :
    joinLive a b x = true ↔
    liveOf a x = true ∧ liveOf b x = true := by
  simp [joinLive]

/-- Loop rule (XP3004) in core form: a body that
    moves an outer binding leaves it moved at body
    exit, so the join with the entry state kills it —
    the second iteration would read a moved value,
    which is why the checker rejects the shape. -/
theorem loop_move_kills_at_join {st : OwnState}
    {x : String} (h : liveOf st x = true) :
    joinLive st (setLive st x false) x = false := by
  simp [joinLive, h, liveOf_setLive_same]

/-- One call argument: binding plus mode. -/
inductive ArgMode where
  | plain | own | ref | mutRef
  deriving DecidableEq, Repr

/-- XP3002 conflict between two arguments of one
    call: same binding, and at least one side is
    `mut_ref` or both sides move/borrow mutably
    (`own`/`mut_ref` at most once).  Shared `ref`
    arguments never conflict with each other. -/
def argConflict (a b : String × ArgMode) : Bool :=
  a.1 == b.1 &&
  (a.2 == .mutRef || b.2 == .mutRef ||
   (a.2 == .own && b.2 == .own))

def callOk (args : List (String × ArgMode)) : Bool :=
  args.all (fun a =>
    (args.filter (fun b => argConflict a b)).length ≤ 1 &&
    !(args.any (fun b =>
      a.1 == b.1 && a.2 == .mutRef &&
      !(b.2 == .mutRef))))

/-- Two shared borrows of one binding in a call are
    fine; a `mut_ref` beside anything naming the
    same binding is not. -/
theorem borrow_conflict_example :
    argConflict ("x", .ref) ("x", .ref) = false ∧
    argConflict ("x", .mutRef) ("x", .ref) = true ∧
    argConflict ("x", .own) ("x", .own) = true ∧
    argConflict ("x", .mutRef) ("y", .ref) = false :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The ownership example: move, reinitialise, read
    passes; move then read fails. -/
theorem ownership_example :
    ownRun [("x", true)]
      [.move "x", .reinit "x", .read "x"] =
        some [("x", true)] ∧
    ownRun [("x", true)] [.move "x", .read "x"] =
      none :=
  ⟨by decide, by decide⟩




/- ── Partial-move / field-place core (XP3001) ──
   The compiler tracks moved places under a root
   (`moved_places`, keyed by path: `h.items`, `vv[0]`):
   moving one field or element leaves the remaining
   places usable, using the whole root or a moved place
   (or a sub-place of one, or an ancestor containing
   one) is XP3001, and assigning the place a fresh
   value clears its entry.  That is the place discipline
   of the Rust Reference ("Moved and copied types":
   fields of a place that can be moved out of are
   themselves movable places, and moving out
   deinitialises that location until reinitialised;
   a partially moved value cannot be used as a whole),
   in this fragment's own form: a place is a field
   path (`[]` the whole root, `[0]` its first field,
   `[0, 1]` a field of that field), two places alias
   exactly when one path is a prefix of the other
   (the compiler's `lys_paths_alias`), and the moved
   set is the list of places moved out so far.  Index
   places with a runtime index, `Drop`-like cleanup
   order and borrow invalidation (XP3008) are not
   modelled here. -/

/-- A place under one root: a field path.  `[]` is the
    whole root value. -/
abbrev Place := List Nat

/-- Is the first path a prefix of the second? -/
def placePrefix : Place → Place → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && placePrefix as bs

theorem placePrefix_refl (p : Place) :
    placePrefix p p = true := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [placePrefix, ih]

theorem placePrefix_nil (p : Place) :
    placePrefix [] p = true := rfl

theorem placePrefix_cons_iff {a b : Nat}
    {as bs : Place} :
    placePrefix (a :: as) (b :: bs) = true ↔
    a = b ∧ placePrefix as bs = true := by
  simp [placePrefix]

/-- Prefix is transitive: a sub-place of a sub-place
    is a sub-place. -/
theorem placePrefix_trans {p q r : Place}
    (hpq : placePrefix p q = true)
    (hqr : placePrefix q r = true) :
    placePrefix p r = true := by
  induction p generalizing q r with
  | nil => rfl
  | cons a as ih =>
      cases q with
      | nil => simp [placePrefix] at hpq
      | cons b bs =>
          cases r with
          | nil => simp [placePrefix] at hqr
          | cons c cs =>
              rw [placePrefix_cons_iff] at hpq hqr ⊢
              exact ⟨hpq.1.trans hqr.1, ih hpq.2 hqr.2⟩

/-- Two places alias when one contains the other:
    the compiler's `lys_paths_alias`.  Sibling fields
    do not alias; a field and its sub-field do. -/
def placeAlias (p q : Place) : Bool :=
  placePrefix p q || placePrefix q p

theorem placeAlias_refl (p : Place) :
    placeAlias p p = true := by
  simp [placeAlias, placePrefix_refl]

theorem placeAlias_symm (p q : Place) :
    placeAlias p q = placeAlias q p := by
  simp [placeAlias, Bool.or_comm]

theorem placeAlias_nil (p : Place) :
    placeAlias [] p = true := rfl

theorem placeAlias_nil_right (p : Place) :
    placeAlias p [] = true := by
  rw [placeAlias_symm]; exact placeAlias_nil p

theorem sibling_fields_not_alias {a b : Nat}
    (h : a ≠ b) (as bs : Place) :
    placeAlias (a :: as) (b :: bs) = false := by
  simp [placeAlias, placePrefix, h, Ne.symm h]

/-- A place is usable when no moved place aliases it:
    neither it nor anything containing or contained
    in it was moved out. -/
def placeUsable (moved : List Place) (p : Place) :
    Bool :=
  !(moved.any (fun m => placeAlias m p))

/-- The whole root is usable exactly when nothing was
    moved out of it: any partial move makes the whole
    value incomplete (XP3001 whole-value use). -/
theorem whole_usable_iff {moved : List Place} :
    placeUsable moved [] = true ↔ moved = [] := by
  cases moved with
  | nil => simp [placeUsable]
  | cons m rest =>
      simp [placeUsable, placeAlias_nil_right]

theorem placeUsable_nil (p : Place) :
    placeUsable [] p = true := rfl

/-- After moving one place out, a second place is
    usable exactly when it does not alias the first:
    siblings stay usable, the moved place, its
    sub-places and its ancestors do not. -/
theorem usable_after_one_move {p q : Place} :
    placeUsable [p] q = true ↔
    placeAlias p q = false := by
  simp [placeUsable]

/-- One partial-move operation on a root. -/
inductive PlaceOp where
  | read (p : Place)
  | move (p : Place)
  | reinit (p : Place)
  deriving DecidableEq, Repr

/-- The checker step over the moved set: `none` is
    the XP3001 diagnostic.  Reinitialising a place
    clears every moved entry aliasing it, exactly
    the compiler's assignment clearing. -/
def placeStep (moved : List Place) :
    PlaceOp → Option (List Place)
  | .read p =>
      if placeUsable moved p then some moved else none
  | .move p =>
      if placeUsable moved p then some (p :: moved)
      else none
  | .reinit p =>
      some (moved.filter (fun m => !placeAlias m p))

def placeRun (moved : List Place) :
    List PlaceOp → Option (List Place)
  | [] => some moved
  | op :: ops =>
      match placeStep moved op with
      | some moved' => placeRun moved' ops
      | none => none

/-- Moving a field out, then reading it, its
    sub-place, its ancestor or the whole root, is
    XP3001; reading a sibling field is fine. -/
theorem partial_move_rejections {p : Place}
    (ops : List PlaceOp) :
    placeRun [] (.move p :: .read p :: ops) = none ∧
    placeRun [] (.move p :: .read [] :: ops) = none := by
  constructor <;>
    simp [placeRun, placeStep, placeUsable,
      placeAlias_refl, placeAlias_nil_right]

theorem partial_move_sibling_ok {a b : Nat}
    (h : a ≠ b) (as bs : Place) :
    placeRun [] [.move (a :: as), .read (b :: bs)] =
      some [a :: as] := by
  simp [placeRun, placeStep, placeUsable,
    sibling_fields_not_alias h]

theorem partial_move_subplace_rejected
    {p q : Place} (h : placePrefix p q = true)
    (ops : List PlaceOp) :
    placeRun [] (.move p :: .read q :: ops) = none := by
  simp [placeRun, placeStep, placeUsable, placeAlias, h]

theorem partial_move_ancestor_rejected
    {p q : Place} (h : placePrefix q p = true)
    (ops : List PlaceOp) :
    placeRun [] (.move p :: .read q :: ops) = none := by
  simp [placeRun, placeStep, placeUsable, placeAlias, h]

/-- Double partial move of one place is XP3001, like
    the whole-value double move. -/
theorem double_partial_move_rejected {p : Place}
    (ops : List PlaceOp) :
    placeRun [] (.move p :: .move p :: ops) = none := by
  simp [placeRun, placeStep, placeUsable,
    placeAlias_refl]

/-- Reinitialising a place makes it usable again,
    whatever else was moved: assignment clears every
    aliasing moved entry. -/
theorem reinit_place_usable (moved : List Place)
    (p : Place) :
    placeUsable
      (moved.filter (fun m => !placeAlias m p)) p =
        true := by
  have h : (moved.filter
      (fun m => !placeAlias m p)).any
      (fun m => placeAlias m p) = false := by
    rw [List.any_eq_false]
    intro m hm
    rw [List.mem_filter] at hm
    simpa using hm.2
  simp [placeUsable, h]

/-- Reinitialising the only moved field restores the
    whole root; reinitialising one of two moved
    fields does not. -/
theorem reinit_restores_whole {p q : Place}
    (h : placeAlias p q = false) :
    placeRun [] [.move p, .reinit p, .read []] =
        some [] ∧
    placeRun []
        [.move p, .move q, .reinit p, .read []] =
        none := by
  constructor
  · simp [placeRun, placeStep, placeUsable,
      placeAlias_refl]
  · have hq : placeUsable [p] q = true :=
      usable_after_one_move.mpr h
    have h' : placeAlias q p = false := by
      rw [placeAlias_symm]; exact h
    have hfilter : ([q, p].filter
        (fun m => !placeAlias m p)) = [q] := by
      simp [h', placeAlias_refl]
    have step1 : placeRun []
        [.move p, .move q, .reinit p, .read []] =
        placeRun [q, p] [.reinit p, .read []] := by
      simp [placeRun, placeStep, placeUsable, h]
    rw [step1]
    simp [placeRun, placeStep, hfilter, placeUsable,
      placeAlias_nil_right]

/-- Branch join for partial moves is union of the
    moved sets (the compiler's moved-state snapshot
    join): a place is usable after the join exactly
    when it was usable at the end of both arms. -/
theorem placeUsable_join_iff
    {a b : List Place} {p : Place} :
    placeUsable (a ++ b) p = true ↔
    placeUsable a p = true ∧
    placeUsable b p = true := by
  simp [placeUsable, List.any_append]

/-- Moving every field out is a full move in pieces:
    afterwards no field and not the whole root is
    usable, until a field is reinitialised — and
    even then only that field. -/
theorem partial_move_example :
    placeRun [] [.move [0], .read [1], .move [1],
        .read [0]] = none ∧
    placeRun [] [.move [0], .read [1], .reinit [0],
        .read [], .read [0]] = some [] ∧
    placeRun [] [.move [0, 1], .read [0]] = none ∧
    placeRun [] [.move [0, 1], .read [0, 2],
        .read [1]] = some [[0, 1]] :=
  ⟨by decide, by decide, by decide, by decide⟩




/- ── Borrow/iteration invalidation core (XP3008) ──
   The partial-move core above models moved places;
   XP3008 is the invalidation discipline beside it.
   A borrow remembers its origin place; moving a
   place that aliases the origin (the place itself,
   a sub-place, or an ancestor containing it —
   `lys_paths_alias`) invalidates the borrow, and
   using an invalidated borrow is XP3008.  Iterating
   a container pushes its place on a frame stack;
   mutating, moving or assigning a place aliasing
   any iterated place inside the loop is XP3008,
   because changing a container during iteration
   invalidates the iteration.  Sibling fields alias
   neither, so they stay usable in both disciplines.
   Invalidation is monotone and joins by union at a
   branch merge: invalidated on either arm is
   invalidated after.  Modelled over one root's
   places; runtime-index places, provenance through
   calls and reborrow chains are not modelled. -/

/-- Checker state for invalidation: live borrows
    with their origin place and invalidated flag,
    and the stack of iterated places, innermost
    last in the compiler, head here. -/
structure InvState where
  borrows : List (Place × Bool)
  iters : List Place
  deriving DecidableEq, Repr

inductive InvOp where
  | borrow (origin : Place)
  | useBorrow (i : Nat)
  | movePlace (p : Place)
  | mutatePlace (p : Place)
  | iterBegin (p : Place)
  | iterEnd
  deriving DecidableEq, Repr

/-- Does `p` alias any iterated place? -/
def iterConflict (iters : List Place) (p : Place) :
    Bool :=
  iters.any (fun q => placeAlias q p)

/-- One checker step; `none` is the XP3008
    diagnostic.  Moving a place invalidates every
    borrow whose origin aliases it; mutating or
    moving a place aliasing an iterated place is
    rejected outright. -/
def invStep (st : InvState) : InvOp → Option InvState
  | .borrow origin =>
      some ⟨(origin, false) :: st.borrows, st.iters⟩
  | .useBorrow i =>
      match st.borrows[i]? with
      | some (_, false) => some st
      | _ => none
  | .movePlace p =>
      if iterConflict st.iters p then none
      else some ⟨st.borrows.map (fun b =>
        if placeAlias b.1 p then (b.1, true) else b),
        st.iters⟩
  | .mutatePlace p =>
      if iterConflict st.iters p then none
      else some st
  | .iterBegin p => some ⟨st.borrows, p :: st.iters⟩
  | .iterEnd =>
      match st.iters with
      | _ :: rest => some ⟨st.borrows, rest⟩
      | [] => none

def invRun (st : InvState) :
    List InvOp → Option InvState
  | [] => some st
  | op :: ops =>
      match invStep st op with
      | some st' => invRun st' ops
      | none => none

/-- Moving a borrow's origin, then using the borrow,
    is XP3008. -/
theorem move_origin_invalidates (origin : Place)
    (ops : List InvOp) :
    invRun ⟨[], []⟩
      (.borrow origin :: .movePlace origin ::
        .useBorrow 0 :: ops) = none := by
  simp [invRun, invStep, iterConflict,
    placeAlias_refl]

/-- Moving a sibling field leaves the borrow usable:
    siblings do not alias. -/
theorem move_sibling_keeps_borrow {a b : Nat}
    (h : a ≠ b) (as bs : Place) :
    invRun ⟨[], []⟩
      [.borrow (a :: as), .movePlace (b :: bs),
        .useBorrow 0] =
      some ⟨[(a :: as, false)], []⟩ := by
  simp [invRun, invStep, iterConflict,
    sibling_fields_not_alias h]

/-- Mutating the iterated container inside the loop
    is XP3008; mutating a sibling field is fine, and
    after the loop the container may change again. -/
theorem mutate_iterated_rejected (p : Place)
    (ops : List InvOp) :
    invRun ⟨[], []⟩
      (.iterBegin p :: .mutatePlace p :: ops) =
        none := by
  simp [invRun, invStep, iterConflict,
    placeAlias_refl]

theorem mutate_sibling_during_iter_ok {a b : Nat}
    (h : a ≠ b) (as bs : Place) :
    invRun ⟨[], []⟩
      [.iterBegin (a :: as), .mutatePlace (b :: bs),
        .iterEnd, .mutatePlace (a :: as)] =
      some ⟨[], []⟩ := by
  simp [invRun, invStep, iterConflict,
    sibling_fields_not_alias h]

/-- Nested iteration: a place aliasing the outer
    frame is rejected even inside the inner loop. -/
theorem mutate_outer_iter_rejected (p q : Place)
    (ops : List InvOp) :
    invRun ⟨[], []⟩
      (.iterBegin p :: .iterBegin q ::
        .mutatePlace p :: ops) = none := by
  simp [invRun, invStep, iterConflict,
    placeAlias_refl]

/-- Invalidation is monotone: once invalidated, a
    borrow stays invalidated through any further
    moves — there is no resurrection short of a new
    borrow. -/
theorem invalidated_stays (origin p : Place)
    (borrows : List (Place × Bool))
    (iters : List Place)
    (h : iterConflict iters p = false) :
    (match invStep ⟨(origin, true) :: borrows, iters⟩
        (.movePlace p) with
     | some st' => st'.borrows[0]? = some (origin, true)
     | none => True) := by
  simp [invStep, h]

/-- Branch join is union: a borrow invalidated on
    either arm is invalidated after the join — the
    compiler's merge of `borrow_invalidated`. -/
def joinInvalidated (a b : Bool) : Bool := a || b

theorem join_invalidated_iff {a b : Bool} :
    joinInvalidated a b = true ↔
    a = true ∨ b = true := by
  cases a <;> cases b <;> simp [joinInvalidated]

/- ── Nested-pattern usefulness core ──
   The flat exhaustiveness core above answers
   Maranget's usefulness question for variant tags.
   Real probe arms nest: a variant payload is itself
   matched (`Some(Some(x))`, a forge field that is an
   enum), and usefulness must recurse into the
   payload — Maranget's algorithm ("Warnings for
   pattern matching", JFP 2007) does this by
   specialization: to ask whether a pattern is
   useful against the arms above it, split the
   matrix by the head constructor and recurse on
   the specialized sub-matrix of payload patterns.
   This core is that recursion in the fragment's own
   form: patterns and values are two-field trees
   (scalar leaves, pairs, tagged variants with one
   payload — wider constructors are nested pairs),
   matching is structural, and specialization on a
   variant tag keeps exactly the arms that can match
   that tag, replacing each by its payload pattern
   (a wildcard arm specializes to a wildcard payload
   pattern).  Proved: specialization is exact (a
   variant value is covered by the arms exactly when
   its payload is covered by the specialized arms),
   so nested usefulness and nested exhaustiveness
   reduce to the payload question, an arm already
   present is redundant at any nesting depth, and a
   nested witness lifts to a witness for the whole
   probe.  Or-patterns, guards, range patterns and
   witness printing are not modelled. -/

/-- A nested pattern: wildcard, scalar literal, a
    two-field (pair/forge) pattern, or a variant
    pattern whose payload is itself a pattern. -/
inductive NPat where
  | wild
  | lit (n : Nat)
  | pair (a b : NPat)
  | variant (tag : Nat) (payload : NPat)
  deriving DecidableEq, Repr

/-- A nested value of the same shape. -/
inductive NVal where
  | scalar (n : Nat)
  | pair (a b : NVal)
  | variant (tag : Nat) (payload : NVal)
  deriving DecidableEq, Repr

/-- Structural matching: constructors must agree,
    then payloads match recursively. -/
def nMatches : NPat → NVal → Bool
  | .wild, _ => true
  | .lit n, .scalar m => n == m
  | .pair a b, .pair x y => nMatches a x && nMatches b y
  | .variant t p, .variant s v =>
      t == s && nMatches p v
  | _, _ => false

theorem nMatches_wild (v : NVal) :
    nMatches .wild v = true := rfl

theorem nMatches_pair_iff {a b : NPat}
    {x y : NVal} :
    nMatches (.pair a b) (.pair x y) = true ↔
    nMatches a x = true ∧ nMatches b y = true := by
  simp [nMatches]

theorem nMatches_variant_iff {t s : Nat}
    {p : NPat} {v : NVal} :
    nMatches (.variant t p) (.variant s v) = true ↔
    t = s ∧ nMatches p v = true := by
  simp [nMatches]

/-- Constructor mismatch never matches, whatever the
    payload pattern: the head constructor decides
    first, which is what specialization exploits. -/
theorem nMatches_variant_tag_ne {t s : Nat}
    (h : t ≠ s) (p : NPat) (v : NVal) :
    nMatches (.variant t p) (.variant s v) = false := by
  simp [nMatches, h]

theorem nMatches_shape_mismatch (n : Nat) (a b : NPat) :
    nMatches (.lit n) (.pair (NVal.scalar n)
      (NVal.scalar n)) = false ∧
    nMatches (.pair a b) (.scalar n) = false :=
  ⟨rfl, rfl⟩

/-- Is some arm matching this nested value? -/
def nCoveredBy (arms : List NPat) (v : NVal) : Bool :=
  arms.any (fun p => nMatches p v)

/-- Exhaustive over a finite value universe: every
    value is covered.  (The universe is the closed
    constructor set of the scrutinee type, listed.) -/
def nExhaustive (vals : List NVal)
    (arms : List NPat) : Bool :=
  vals.all (nCoveredBy arms)

/-- Maranget usefulness, nested form: the candidate
    matches some value no earlier arm matches. -/
def nUseful (vals : List NVal) (before : List NPat)
    (cand : NPat) : Bool :=
  vals.any (fun v =>
    nMatches cand v && !nCoveredBy before v)

theorem nExhaustive_iff_wild_not_useful
    {vals : List NVal} {arms : List NPat} :
    nExhaustive vals arms = true ↔
    nUseful vals arms .wild = false := by
  unfold nExhaustive nUseful nCoveredBy nMatches
  simp [List.all_eq_true, List.any_eq_true]

/-- An arm already present is redundant at any
    nesting depth: everything it matches, its earlier
    copy already covered. -/
theorem nDuplicate_not_useful {vals : List NVal}
    {before : List NPat} {cand : NPat}
    (h : cand ∈ before) :
    nUseful vals before cand = false := by
  unfold nUseful nCoveredBy
  rw [List.any_eq_false]
  intro v _
  by_cases hm : nMatches cand v = true
  · have hcov : (before.any
        (fun p => nMatches p v)) = true := by
      rw [List.any_eq_true]
      exact ⟨cand, h, hm⟩
    simp [hcov]
  · simp [hm]

theorem nArm_after_wild_not_useful {vals : List NVal}
    {before : List NPat} (h : NPat.wild ∈ before)
    (cand : NPat) :
    nUseful vals before cand = false := by
  unfold nUseful nCoveredBy
  rw [List.any_eq_false]
  intro v _
  have hcov : (before.any
      (fun p => nMatches p v)) = true := by
    rw [List.any_eq_true]
    exact ⟨.wild, h, rfl⟩
  simp [hcov]

/-- Specialization on a variant tag (Maranget's
    `S(c, P)`): keep the arms that can match this
    tag — variant arms with this tag contribute their
    payload pattern, a wildcard arm contributes a
    wildcard payload pattern, every other arm is
    dropped. -/
def nSpec (tag : Nat) : List NPat → List NPat
  | [] => []
  | .wild :: rest => .wild :: nSpec tag rest
  | .variant t p :: rest =>
      if t = tag then p :: nSpec tag rest
      else nSpec tag rest
  | _ :: rest => nSpec tag rest

/-- Specialization is exact: a variant value is
    covered by the arms exactly when its payload is
    covered by the specialized arms.  This is the
    recursion step that makes nested usefulness a
    payload question. -/
theorem nCoveredBy_variant_spec (tag : Nat)
    (arms : List NPat) (v : NVal) :
    nCoveredBy arms (.variant tag v) =
    nCoveredBy (nSpec tag arms) v := by
  induction arms with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | wild =>
          simp [nCoveredBy, nSpec, nMatches]
      | lit n =>
          simp only [nCoveredBy, List.any_cons, nSpec,
            nMatches, Bool.false_or]
          exact ih
      | pair a b =>
          simp only [nCoveredBy, List.any_cons, nSpec,
            nMatches, Bool.false_or]
          exact ih
      | variant t q =>
          by_cases ht : t = tag
          · subst ht
            have ih' : (rest.any (fun p =>
                nMatches p (.variant t v))) =
                (nSpec t rest).any (fun p =>
                nMatches p v) := ih
            simp [nCoveredBy, nSpec, nMatches, ih']
          · have ih' : (rest.any (fun p =>
                nMatches p (.variant tag v))) =
                (nSpec tag rest).any (fun p =>
                nMatches p v) := ih
            simp only [nCoveredBy, List.any_cons, nSpec,
              nMatches]
            simp [ht, ih']

/-- A nested witness lifts: if the payload value is
    covered by no specialized arm, the whole variant
    value is covered by no arm — the missing nested
    case the diagnostic names. -/
theorem nNested_witness {tag : Nat}
    {arms : List NPat} {v : NVal}
    (h : nCoveredBy (nSpec tag arms) v = false) :
    nCoveredBy arms (.variant tag v) = false := by
  rw [nCoveredBy_variant_spec]; exact h

/-- Nested exhaustiveness reduces to payload
    exhaustiveness per tag: if every payload value
    in the universe is covered by the specialized
    arms, every variant value over that universe is
    covered by the arms. -/
theorem nExhaustive_variant_of_spec {tag : Nat}
    {arms : List NPat} {vals : List NVal}
    (h : nExhaustive vals (nSpec tag arms) = true) :
    nExhaustive (vals.map (.variant tag)) arms =
      true := by
  unfold nExhaustive at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro w hw
  rw [List.mem_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [nCoveredBy_variant_spec]
  exact h v hv

/-- Two levels of nesting: `Some(Some(_))` against
    `Some(None)` and `None` — specialization twice
    decides it, and the doubly-nested arm is useful
    exactly because the inner payload case is
    missing.  Tags: 0 = None, 1 = Some. -/
theorem nested_pattern_example :
    let someSome : NPat := .variant 1 (.variant 1 .wild)
    let someNone : NPat := .variant 1 (.variant 0 .wild)
    let none : NPat := .variant 0 .wild
    let vals : List NVal :=
      [.variant 0 (.scalar 0),
       .variant 1 (.variant 0 (.scalar 0)),
       .variant 1 (.variant 1 (.scalar 0))]
    nExhaustive vals [someNone, none] = false ∧
    nExhaustive vals [someSome, someNone, none] =
      true ∧
    nUseful vals [someNone, none] someSome = true ∧
    nUseful vals [someSome, someNone, none]
      someSome = false ∧
    nSpec 1 [someSome, someNone, none] =
      [.variant 1 .wild, .variant 0 .wild] :=
  ⟨by decide, by decide, by decide, by decide,
   by decide⟩




/- ── Recursive-type core ──
   A forge may contain itself through a container
   (`forge Node { next: Vec<Node> }`, an enum payload
   of its own type), so the Send/Sync summary cannot
   recurse structurally on the type: the compiler
   summarizes coinductively, with a visiting set —
   re-entering a type already being summarized
   contributes the optimistic `(true, true)` and the
   conjunction over the fields decides (a raw pointer
   or `flux` field anywhere in the unfolding still
   poisons both bits).  That is the greatest-fixed-
   point reading of the summary equations, the same
   step-indexed / coinductive treatment recursive
   types need in RustBelt (Jung et al., POPL 2018:
   recursive types are where the semantic model
   needs step-indexing; Appel & McAllester, TOPLAS
   2001), in this fragment's own form: `mu` binds a
   type variable, the summary is computed with fuel
   (one unfolding per fuel step, the visiting-set
   hypothesis `(true, true)` for the bound variable),
   and poison is proved for every fuel and every
   hypothesis environment, so no unfolding depth can
   hide a raw pointer.  Recursive values are the
   linked-list shape: finite, built by constructors,
   with map/fold/append laws by structural induction
   — a recursive value is always a finite tree, which
   is why the summary equations are the only
   coinductive part.  Mutually recursive forges,
   recursive generic arguments beyond one container
   layer and layout/size computation are not
   modelled. -/

/-- A type shape that may recurse: `mu body` binds
    `var 0` in `body` (de Bruijn), wider aggregates
    are nested pairs, `generic` is one container
    layer (`Vec<T>`, `Option<T>`). -/
inductive RType where
  | scalar
  | rawPtr
  | flux
  | closure
  | syncLeaf
  | var (i : Nat)
  | ref (inner : RType)
  | mutRef (inner : RType)
  | generic (inner : RType)
  | pair (a b : RType)
  | mu (body : RType)
  deriving DecidableEq, Repr

/-- The two-bit summary: unfolding a `mu` binds its
    variable to the coinductive hypothesis
    `(true, true)` — the compiler's visiting-set
    entry — and summarizes the body once.  The
    recursion is structural on the type (the bound
    variable is a leaf), so the summary always
    terminates; the coinduction is in the hypothesis,
    not in an infinite unfolding. -/
def rSummary : List (Bool × Bool) → RType →
    Bool × Bool
  | _, .scalar => (true, true)
  | _, .rawPtr => (false, false)
  | _, .flux => (false, false)
  | _, .closure => (true, false)
  | _, .syncLeaf => (true, true)
  | env, .var i => env.getD i (true, true)
  | env, .ref inner =>
      ((rSummary env inner).2, (rSummary env inner).2)
  | env, .mutRef inner =>
      ((rSummary env inner).1, false)
  | env, .generic inner => rSummary env inner
  | env, .pair a b =>
      ((rSummary env a).1 && (rSummary env b).1,
       (rSummary env a).2 && (rSummary env b).2)
  | env, .mu body =>
      rSummary ((true, true) :: env) body

/-- Unfolding a recursive type once is its summary
    equation: the body summarized with the bound
    variable at the coinductive hypothesis. -/
theorem rSummary_mu_unfold
    (env : List (Bool × Bool)) (body : RType) :
    rSummary env (.mu body) =
    rSummary ((true, true) :: env) body := rfl

/-- The pure cycle `mu (var 0)` — a type that is only
    itself — summarizes optimistically: the
    coinductive hypothesis is the answer, exactly
    the compiler's visiting-set hit. -/
theorem rSummary_pure_cycle
    (env : List (Bool × Bool)) :
    rSummary env (.mu (.var 0)) = (true, true) := rfl

/-- Does a raw pointer occur in the type, outside
    the bound variable?  (Occurrences under `mu` are
    in the body; the variable itself is not a raw
    pointer.) -/
def rContainsRaw : RType → Bool
  | .rawPtr => true
  | .ref inner => rContainsRaw inner
  | .mutRef inner => rContainsRaw inner
  | .generic inner => rContainsRaw inner
  | .pair a b => rContainsRaw a || rContainsRaw b
  | .mu body => rContainsRaw body
  | _ => false

/-- A raw pointer anywhere in a recursive type
    poisons both bits under every hypothesis
    environment: coinduction cannot launder a
    poisoned field, however deep in the unfolding
    it sits. -/
theorem rContainsRaw_poisons (t : RType)
    (h : rContainsRaw t = true)
    (env : List (Bool × Bool)) :
    rSummary env t = (false, false) := by
  induction t generalizing env with
  | scalar => simp [rContainsRaw] at h
  | rawPtr => rfl
  | flux => simp [rContainsRaw] at h
  | closure => simp [rContainsRaw] at h
  | syncLeaf => simp [rContainsRaw] at h
  | var i => simp [rContainsRaw] at h
  | ref inner ih =>
      have := ih h env
      simp [rSummary, this]
  | mutRef inner ih =>
      have := ih h env
      simp [rSummary, this]
  | generic inner ih => exact ih h env
  | pair a b iha ihb =>
      simp only [rContainsRaw, Bool.or_eq_true] at h
      rcases h with h | h
      · simp [rSummary, iha h env]
      · simp [rSummary, ihb h env]
  | mu body ih =>
      simp only [rContainsRaw] at h
      rw [rSummary_mu_unfold]
      exact ih h _

/-- The same for `flux`: unsynchronized shared state
    inside a recursive type poisons both bits. -/
def rContainsFlux : RType → Bool
  | .flux => true
  | .ref inner => rContainsFlux inner
  | .mutRef inner => rContainsFlux inner
  | .generic inner => rContainsFlux inner
  | .pair a b => rContainsFlux a || rContainsFlux b
  | .mu body => rContainsFlux body
  | _ => false

theorem rContainsFlux_poisons (t : RType)
    (h : rContainsFlux t = true)
    (env : List (Bool × Bool)) :
    rSummary env t = (false, false) := by
  induction t generalizing env with
  | scalar => simp [rContainsFlux] at h
  | rawPtr => simp [rContainsFlux] at h
  | flux => rfl
  | closure => simp [rContainsFlux] at h
  | syncLeaf => simp [rContainsFlux] at h
  | var i => simp [rContainsFlux] at h
  | ref inner ih =>
      have := ih h env
      simp [rSummary, this]
  | mutRef inner ih =>
      have := ih h env
      simp [rSummary, this]
  | generic inner ih => exact ih h env
  | pair a b iha ihb =>
      simp only [rContainsFlux, Bool.or_eq_true] at h
      rcases h with h | h
      · simp [rSummary, iha h env]
      · simp [rSummary, ihb h env]
  | mu body ih =>
      simp only [rContainsFlux] at h
      rw [rSummary_mu_unfold]
      exact ih h _

/-- A recursive list node crosses threads freely; the
    same node with a raw-pointer field, or shared
    through a closure field, does not — the cycle
    itself is never the problem, the fields are. -/
theorem recursive_summary_example :
    rSummary [] (.mu (.pair .scalar
      (.generic (.var 0)))) = (true, true) ∧
    rSummary [] (.mu (.pair .rawPtr
      (.generic (.var 0)))) = (false, false) ∧
    rSummary [] (.mu (.pair .closure
      (.generic (.var 0)))) = (true, false) ∧
    rSummary [] (.mu (.pair .syncLeaf
      (.generic (.var 0)))) = (true, true) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A recursive value: the linked-list shape a
    recursive forge holds.  Values are finite trees
    built by constructors — structural induction is
    the whole story on the value side. -/
inductive RVal where
  | nil
  | cons (head : Int) (tail : RVal)
  deriving DecidableEq, Repr

def rLength : RVal → Nat
  | .nil => 0
  | .cons _ tail => rLength tail + 1

def rMap (f : Int → Int) : RVal → RVal
  | .nil => .nil
  | .cons head tail => .cons (f head) (rMap f tail)

def rAppend : RVal → RVal → RVal
  | .nil, ys => ys
  | .cons head tail, ys =>
      .cons head (rAppend tail ys)

def rSum : RVal → Int
  | .nil => 0
  | .cons head tail => head + rSum tail

theorem rMap_length (f : Int → Int) (xs : RVal) :
    rLength (rMap f xs) = rLength xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rMap, rLength, ih]

theorem rMap_id (xs : RVal) :
    rMap id xs = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rMap, ih]

theorem rMap_comp (f g : Int → Int) (xs : RVal) :
    rMap (f ∘ g) xs = rMap f (rMap g xs) := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rMap, ih]

theorem rAppend_length (xs ys : RVal) :
    rLength (rAppend xs ys) =
    rLength xs + rLength ys := by
  induction xs with
  | nil => simp [rAppend, rLength]
  | cons head tail ih =>
      simp [rAppend, rLength, ih, Nat.add_assoc,
        Nat.add_comm (rLength ys) 1]

theorem rAppend_nil (xs : RVal) :
    rAppend xs .nil = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rAppend, ih]

theorem rAppend_assoc (xs ys zs : RVal) :
    rAppend (rAppend xs ys) zs =
    rAppend xs (rAppend ys zs) := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp [rAppend, ih]

theorem rSum_append (xs ys : RVal) :
    rSum (rAppend xs ys) = rSum xs + rSum ys := by
  induction xs with
  | nil => simp [rAppend, rSum]
  | cons head tail ih =>
      simp [rAppend, rSum, ih, Int.add_assoc]

/-- Every recursive value is finite: its length is a
    natural number and mapping over it terminates by
    structural recursion — there is no infinite
    value for the coinductive summary to fear. -/
theorem recursive_value_example :
    rSum (rAppend (.cons 1 (.cons 2 .nil))
      (.cons 3 .nil)) = 6 ∧
    rLength (rMap (· + 1)
      (.cons 1 (.cons 2 .nil))) = 2 :=
  ⟨by decide, by decide⟩




/- ── Generic-parameter core ──
   A generic pulse or forge is checked once with its
   type parameter abstract and instantiated at each
   use site: the compiler treats a bare parameter as
   a trusted leaf for the Send/Sync summary and
   judges the concrete argument where the generic is
   instantiated (a generic `own T` moves exactly
   when the instantiated `T` is an aggregate — the
   scalar instantiation copies).  The mechanized
   content is the substitution lemma: summarizing an
   instantiated type is summarizing the generic body
   with each parameter's summary replaced by its
   argument's summary, so no instantiation can
   smuggle a raw pointer or `flux` past the summary
   and no safe instantiation is rejected for the
   parameter's sake.  That is the parametric reading
   of generics (Reynolds, "Types, abstraction and
   parametric polymorphism", 1983; Wadler, "Theorems
   for free!", FPCA 1989: a generic definition cannot
   inspect its parameter, so its behaviour is uniform
   in the instantiation), in this fragment's own
   form: substitution over type shapes, its identity
   and composition laws, the summary substitution
   lemma, and the free theorems for generic `map`
   over a `Vec` (length preserved, identity and
   composition — the element type is never inspected).
   Bounds/traits on parameters, inference of type
   arguments and monomorphization are not modelled. -/

/-- A type shape with generic parameters: `param n`
    is the n-th type parameter, `app` is one generic
    container layer (`Vec<T>`, `Option<T>`, a generic
    forge instantiation). -/
inductive GType where
  | scalar
  | rawPtr
  | flux
  | closure
  | syncLeaf
  | param (n : Nat)
  | ref (inner : GType)
  | mutRef (inner : GType)
  | app (inner : GType)
  | pair (a b : GType)
  deriving DecidableEq, Repr

/-- Instantiation: replace each parameter by its
    argument type. -/
def gSubst (σ : Nat → GType) : GType → GType
  | .scalar => .scalar
  | .rawPtr => .rawPtr
  | .flux => .flux
  | .closure => .closure
  | .syncLeaf => .syncLeaf
  | .param n => σ n
  | .ref inner => .ref (gSubst σ inner)
  | .mutRef inner => .mutRef (gSubst σ inner)
  | .app inner => .app (gSubst σ inner)
  | .pair a b => .pair (gSubst σ a) (gSubst σ b)

/-- Instantiating with the parameters themselves
    changes nothing. -/
theorem gSubst_id (t : GType) :
    gSubst GType.param t = t := by
  induction t with
  | scalar => rfl
  | rawPtr => rfl
  | flux => rfl
  | closure => rfl
  | syncLeaf => rfl
  | param n => rfl
  | ref inner ih => simp [gSubst, ih]
  | mutRef inner ih => simp [gSubst, ih]
  | app inner ih => simp [gSubst, ih]
  | pair a b iha ihb => simp [gSubst, iha, ihb]

/-- Instantiation composes: instantiating a generic
    definition and then instantiating the result is
    one instantiation with composed arguments — the
    nested-generic call-site rule. -/
theorem gSubst_comp (σ τ : Nat → GType) (t : GType) :
    gSubst σ (gSubst τ t) =
    gSubst (fun n => gSubst σ (τ n)) t := by
  induction t with
  | scalar => rfl
  | rawPtr => rfl
  | flux => rfl
  | closure => rfl
  | syncLeaf => rfl
  | param n => rfl
  | ref inner ih => simp [gSubst, ih]
  | mutRef inner ih => simp [gSubst, ih]
  | app inner ih => simp [gSubst, ih]
  | pair a b iha ihb => simp [gSubst, iha, ihb]

/-- The two-bit summary with parameters read from an
    environment: a bare parameter is exactly as
    Send/Sync as its argument will be — the trusted
    leaf, made explicit. -/
def gSummary (env : Nat → Bool × Bool) :
    GType → Bool × Bool
  | .scalar => (true, true)
  | .rawPtr => (false, false)
  | .flux => (false, false)
  | .closure => (true, false)
  | .syncLeaf => (true, true)
  | .param n => env n
  | .ref inner =>
      ((gSummary env inner).2, (gSummary env inner).2)
  | .mutRef inner =>
      ((gSummary env inner).1, false)
  | .app inner => gSummary env inner
  | .pair a b =>
      ((gSummary env a).1 && (gSummary env b).1,
       (gSummary env a).2 && (gSummary env b).2)

/-- The substitution lemma: summarizing an
    instantiated type is summarizing the generic body
    with each parameter's summary replaced by its
    argument's summary.  Judging the argument at the
    instantiation site is therefore exact — neither
    optimistic nor pessimistic. -/
theorem gSummary_subst (env : Nat → Bool × Bool)
    (σ : Nat → GType) (t : GType) :
    gSummary env (gSubst σ t) =
    gSummary (fun n => gSummary env (σ n)) t := by
  induction t with
  | scalar => rfl
  | rawPtr => rfl
  | flux => rfl
  | closure => rfl
  | syncLeaf => rfl
  | param n => rfl
  | ref inner ih => simp [gSubst, gSummary, ih]
  | mutRef inner ih => simp [gSubst, gSummary, ih]
  | app inner ih => simp [gSubst, gSummary, ih]
  | pair a b iha ihb =>
      simp [gSubst, gSummary, iha, ihb]

/-- A generic container crosses exactly when its
    element argument does, at every instantiation. -/
theorem gApp_summary (env : Nat → Bool × Bool)
    (σ : Nat → GType) :
    gSummary env (gSubst σ (.app (.param 0))) =
    gSummary env (σ 0) := rfl

/-- No instantiation smuggles poison: instantiating
    any parameter with a raw pointer (or `flux`)
    poisons a generic body that actually contains
    that parameter in a summary-reading position —
    here, a forge field.  The safe instantiation of
    the same body crosses freely. -/
theorem generic_instantiation_example :
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .rawPtr)
        (.pair .scalar (.app (.param 0)))) =
        (false, false) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .flux)
        (.pair .scalar (.param 0))) =
        (false, false) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .scalar)
        (.pair .scalar (.app (.param 0)))) =
        (true, true) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .closure) (.param 0)) =
        (true, false) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The generic `map` free theorems (Wadler): a
    parametric map cannot inspect elements, so it
    preserves length, maps identity to identity and
    composes — for every element type at once, which
    is why the theorems are stated over an abstract
    element type here. -/
theorem gMap_length {α β : Type} (f : α → β)
    (xs : List α) :
    (xs.map f).length = xs.length :=
  List.length_map f

theorem gMap_id {α : Type} (xs : List α) :
    xs.map id = xs := List.map_id xs

theorem gMap_comp {α β γ : Type} (f : β → γ)
    (g : α → β) (xs : List α) :
    xs.map (f ∘ g) = (xs.map g).map f :=
  (List.map_map).symm

/-- Parametric identity: a relation-respecting
    generic `T -> T` is the identity on related
    inputs — Reynolds' abstraction theorem in the
    one case the fragment needs (a generic pulse
    returning its parameter unchanged cannot
    fabricate or transform a value it cannot
    inspect).  Relation-respect is the hypothesis
    parametricity supplies; it is stated, not
    assumed silently. -/
theorem parametric_id {α : Type}
    (f : ∀ (γ : Type), γ → γ)
    (hrel : ∀ (γ δ : Type) (R : γ → δ → Prop)
      (x : γ) (y : δ), R x y → R (f γ x) (f δ y))
    (a : α) : f α a = a := by
  have h := hrel α α (fun x y => x = a ∧ y = a)
    a a ⟨rfl, rfl⟩
  exact h.1




/- ── Thread-semantics core ──
   Echo children and task threads run concurrently:
   the scheduler may interleave their steps in any
   order, and the safety claim is that no interleaving
   is a data race — two accesses to one cell, at
   least one a write, with no synchronization between
   them.  XPhage's checker buys that claim before
   runtime: a value capture crosses into a child only
   when Send and Sync (XP3016/XP3019, the summary core
   above), an alias capture never crosses, `flux`
   never crosses (XP3015), and shared mutation goes
   through channels/atomics/handles.  This core is
   the interleaving semantics those rules are sound
   for, in the fragment's own form: a store of cells,
   thread actions (read / write / atomic increment),
   execution under an explicit schedule, and the race
   predicate over two threads' access sets.  Proved:
   threads writing disjoint cells commute, so every
   interleaving of two such threads ends in the
   sequential store (the diamond property — schedule
   independence is what ownership transfer means);
   read-only sharing never races (the Sync case);
   disjoint access never races (the Send/ownership
   case); a write/write or write/read pair on one
   cell does race, so the predicate is not vacuous;
   and atomic increments commute even on one cell,
   both landing, in either order (the synchronized
   case channels/atomics provide).  Real OS threads,
   the weak-memory model, lock fairness/deadlock and
   panic propagation are not modelled — the store is
   sequentially consistent, which is the level the
   checker's claim is stated at. -/

/-- A shared store: cell index to value. -/
abbrev TStore := Nat → Int

def tWrite (s : TStore) (c : Nat) (v : Int) :
    TStore :=
  fun x => if x = c then v else s x

theorem tWrite_same (s : TStore) (c : Nat) (v : Int) :
    tWrite s c v c = v := by simp [tWrite]

theorem tWrite_other {s : TStore} {c x : Nat}
    (h : x ≠ c) (v : Int) :
    tWrite s c v x = s x := by simp [tWrite, h]

/-- Writes to disjoint cells commute: neither order
    can observe or clobber the other. -/
theorem tWrite_comm {a b : Nat} (h : a ≠ b)
    (s : TStore) (x y : Int) :
    tWrite (tWrite s a x) b y =
    tWrite (tWrite s b y) a x := by
  funext c
  by_cases hc : c = b
  · subst hc
    simp [tWrite, Ne.symm h]
  · by_cases hc2 : c = a
    · subst hc2
      simp [tWrite, h]
    · simp [tWrite, hc, hc2]

/-- One thread action on the shared store.  A read
    does not change the store; an atomic increment
    is one indivisible step. -/
inductive TAction where
  | read (c : Nat)
  | write (c : Nat) (v : Int)
  | atomicInc (c : Nat)
  deriving DecidableEq, Repr

def tStep (s : TStore) : TAction → TStore
  | .read _ => s
  | .write c v => tWrite s c v
  | .atomicInc c => tWrite s c (s c + 1)

/-- Cells a thread writes (atomics count as writes
    for disjointness, reads do not). -/
def tWriteCells : List TAction → List Nat
  | [] => []
  | .read _ :: rest => tWriteCells rest
  | .write c _ :: rest => c :: tWriteCells rest
  | .atomicInc c :: rest => c :: tWriteCells rest

/-- Run one thread's actions in order. -/
def tExec (s : TStore) : List TAction → TStore
  | [] => s
  | a :: rest => tExec (tStep s a) rest

theorem tExec_append (s : TStore)
    (xs ys : List TAction) :
    tExec s (xs ++ ys) = tExec (tExec s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih _

/-- Frame: a thread changes only cells it writes.
    Everything else in the store is untouched,
    whatever the thread does. -/
theorem tExec_frame {s : TStore}
    {xs : List TAction} {c : Nat}
    (h : c ∉ tWriteCells xs) :
    tExec s xs c = s c := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | read d => exact ih h
      | write d v =>
          simp only [tWriteCells, List.mem_cons,
            not_or] at h
          show tExec (tWrite s d v) rest c = s c
          rw [ih h.2]
          exact tWrite_other h.1 v
      | atomicInc d =>
          simp only [tWriteCells, List.mem_cons,
            not_or] at h
          show tExec (tWrite s d (s d + 1)) rest c = s c
          rw [ih h.2]
          exact tWrite_other h.1 _

/-- Congruence away from one cell: if two stores
    agree everywhere except possibly `d`, and a
    thread never writes `d`, its executions agree
    everywhere except possibly `d` — a thread cannot
    observe a difference in a cell it does not write
    through the cells it does. -/
theorem tExec_congr_except {s t : TStore} {d : Nat}
    (hagree : ∀ x, x ≠ d → s x = t x)
    {ys : List TAction} (hd : d ∉ tWriteCells ys) :
    ∀ c, c ≠ d → tExec s ys c = tExec t ys c := by
  induction ys generalizing s t with
  | nil => intro c hc; exact hagree c hc
  | cons a rest ih =>
      intro c hc
      cases a with
      | read e => exact ih hagree hd c hc
      | write e v =>
          simp only [tWriteCells, List.mem_cons,
            not_or] at hd
          apply ih _ hd.2 c hc
          intro x hx
          by_cases hxe : x = e
          · subst hxe
            simp [tStep, tWrite_same]
          · simp [tStep, tWrite_other hxe, hagree x hx]
      | atomicInc e =>
          simp only [tWriteCells, List.mem_cons,
            not_or] at hd
          apply ih _ hd.2 c hc
          intro x hx
          by_cases hxe : x = e
          · subst hxe
            simp [tStep, tWrite_same, hagree x hx]
          · simp [tStep, tWrite_other hxe, hagree x hx]

/-- A write to a cell another thread never writes
    commutes past that thread's whole execution. -/
theorem tWrite_exec_comm {d : Nat} {ys : List TAction}
    (hd : d ∉ tWriteCells ys) (s : TStore) (v : Int) :
    tExec (tWrite s d v) ys =
    tWrite (tExec s ys) d v := by
  funext c
  by_cases hc : c = d
  · subst hc
    rw [tExec_frame hd, tWrite_same, tWrite_same]
  · rw [tWrite_other hc]
    apply tExec_congr_except _ hd c hc
    intro x hx
    exact tWrite_other hx v

/-- An atomic increment of a cell another thread
    never writes commutes past it too, and the
    increment reads the pre-thread value because the
    thread cannot have changed that cell. -/
theorem tAtomicInc_exec_comm {d : Nat}
    {ys : List TAction} (hd : d ∉ tWriteCells ys)
    (s : TStore) :
    tExec (tWrite s d (s d + 1)) ys =
    tWrite (tExec s ys) d (s d + 1) :=
  tWrite_exec_comm hd s (s d + 1)

/-- Two threads writing disjoint cells commute as
    whole executions: running one then the other, in
    either order, ends in the same store.  This is
    the diamond the scheduler cannot break. -/
theorem tExec_comm_disjoint {xs ys : List TAction}
    (h : ∀ c ∈ tWriteCells xs,
      c ∉ tWriteCells ys)
    (s : TStore) :
    tExec (tExec s xs) ys =
    tExec (tExec s ys) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
      have hrest : ∀ c ∈ tWriteCells rest,
          c ∉ tWriteCells ys := by
        intro c hc
        apply h
        cases a with
        | read d => exact hc
        | write d v => exact List.mem_cons_of_mem d hc
        | atomicInc d => exact List.mem_cons_of_mem d hc
      cases a with
      | read d => exact ih hrest s
      | write d v =>
          have hd : d ∉ tWriteCells ys :=
            h d (by simp [tWriteCells])
          show tExec (tExec (tWrite s d v) rest) ys =
            tExec (tWrite (tExec s ys) d v) rest
          rw [ih hrest, tWrite_exec_comm hd]
      | atomicInc d =>
          have hd : d ∉ tWriteCells ys :=
            h d (by simp [tWriteCells])
          show tExec (tExec (tWrite s d (s d + 1)) rest)
              ys =
            tExec (tWrite (tExec s ys) d
              (tExec s ys d + 1)) rest
          rw [ih hrest, tAtomicInc_exec_comm hd,
            tExec_frame hd]

/-- Execution under an explicit schedule: `true`
    steps the left thread, `false` the right.  A
    schedule that names an exhausted thread skips. -/
def tInterleave : List Bool → List TAction →
    List TAction → TStore → TStore
  | [], _, _, s => s
  | true :: sched, a :: xs, ys, s =>
      tInterleave sched xs ys (tStep s a)
  | true :: sched, [], ys, s =>
      tInterleave sched [] ys s
  | false :: sched, xs, b :: ys, s =>
      tInterleave sched xs ys (tStep s b)
  | false :: sched, xs, [], s =>
      tInterleave sched xs [] s

/-- Schedule independence for disjoint writers:
    every interleaving that runs both threads to
    completion ends in the sequential store.  The
    scheduler's choices are unobservable — that is
    the operational content of ownership transfer
    (Send) plus read-only sharing (Sync). -/
theorem tInterleave_disjoint_eq_sequential :
    ∀ (sched : List Bool) (xs ys : List TAction)
      (s : TStore),
      sched.count true = xs.length →
      sched.count false = ys.length →
      (∀ c ∈ tWriteCells xs, c ∉ tWriteCells ys) →
      tInterleave sched xs ys s =
      tExec (tExec s xs) ys := by
  intro sched
  induction sched with
  | nil =>
      intro xs ys s htrue hfalse _
      cases xs with
      | nil =>
          cases ys with
          | nil => rfl
          | cons b ys => simp at hfalse
      | cons a xs => simp at htrue
  | cons step sched ih =>
      intro xs ys s htrue hfalse hdisj
      cases step with
      | true =>
          cases xs with
          | nil => simp at htrue
          | cons a xs =>
              simp at htrue
              have htrue' : sched.count true =
                  xs.length := by omega
              have hfalse' : sched.count false =
                  ys.length := by
                simpa using hfalse
              have hrest : ∀ c ∈ tWriteCells xs,
                  c ∉ tWriteCells ys := by
                intro c hc
                apply hdisj
                cases a with
                | read d => exact hc
                | write d v =>
                    exact List.mem_cons_of_mem d hc
                | atomicInc d =>
                    exact List.mem_cons_of_mem d hc
              show tInterleave sched xs ys (tStep s a) = _
              rw [ih xs ys _ htrue' hfalse' hrest]
              rfl
      | false =>
          cases ys with
          | nil => simp at hfalse
          | cons b ys =>
              have htrue' : sched.count true =
                  xs.length := by
                simpa using htrue
              simp at hfalse
              have hfalse' : sched.count false =
                  ys.length := by omega
              have hdisj' : ∀ c ∈ tWriteCells xs,
                  c ∉ tWriteCells ys := by
                intro c hc hmem
                exact hdisj c hc
                  (by cases b with
                      | read d => exact hmem
                      | write d v =>
                          exact List.mem_cons_of_mem d hmem
                      | atomicInc d =>
                          exact List.mem_cons_of_mem d hmem)
              show tInterleave sched xs ys (tStep s b) = _
              rw [ih xs ys _ htrue' hfalse' hdisj']
              -- The right head action commutes past
              -- the whole left thread: disjointness
              -- is symmetric for the singleton.
              have hsingle : ∀ c ∈ tWriteCells xs,
                  c ∉ tWriteCells [b] := by
                intro c hc hmem
                cases b with
                | read d => simp [tWriteCells] at hmem
                | write d v =>
                    simp only [tWriteCells,
                      List.mem_cons, List.not_mem_nil,
                      or_false] at hmem
                    subst hmem
                    exact hdisj c hc (by simp [tWriteCells])
                | atomicInc d =>
                    simp only [tWriteCells,
                      List.mem_cons, List.not_mem_nil,
                      or_false] at hmem
                    subst hmem
                    exact hdisj c hc (by simp [tWriteCells])
              have hcomm := tExec_comm_disjoint
                (xs := xs) (ys := [b]) hsingle s
              simp only [tExec] at hcomm ⊢
              rw [← hcomm]

/-- One access: cell and whether it writes. -/
def tAccesses : List TAction → List (Nat × Bool)
  | [] => []
  | .read c :: rest => (c, false) :: tAccesses rest
  | .write c _ :: rest => (c, true) :: tAccesses rest
  | .atomicInc c :: rest =>
      (c, true) :: tAccesses rest

/-- A data race between two threads: some cell both
    access, at least one writing, with no
    synchronization in the model to order them.
    (Atomic increments are counted as writes here:
    the race predicate is about unsynchronized
    access, and the atomic case is discharged by
    commutation below, not by hiding the access.) -/
def tRaces (xs ys : List TAction) : Bool :=
  (tAccesses xs).any (fun a =>
    (tAccesses ys).any (fun b =>
      a.1 == b.1 && (a.2 || b.2)))

/-- Read-only sharing never races: the Sync case. -/
theorem tRaces_readonly {xs ys : List TAction}
    (hx : ∀ a ∈ tAccesses xs, a.2 = false)
    (hy : ∀ b ∈ tAccesses ys, b.2 = false) :
    tRaces xs ys = false := by
  unfold tRaces
  rw [List.any_eq_false]
  intro a ha
  simp only [Bool.not_eq_true, List.any_eq_false]
  intro b hb
  simp [hx a ha, hy b hb]

/-- Disjoint access never races: the ownership
    (Send) case, where each cell has one owner. -/
theorem tRaces_disjoint {xs ys : List TAction}
    (h : ∀ a ∈ tAccesses xs, ∀ b ∈ tAccesses ys,
      a.1 ≠ b.1) :
    tRaces xs ys = false := by
  unfold tRaces
  rw [List.any_eq_false]
  intro a ha
  simp only [Bool.not_eq_true, List.any_eq_false]
  intro b hb
  simp [h a ha b hb]

/-- The race predicate is not vacuous: a write
    against a read or a write on one cell races.
    This is the shape XP3015/XP3016/XP3019 reject
    before runtime. -/
theorem tRaces_example :
    tRaces [.write 0 1] [.read 0] = true ∧
    tRaces [.write 0 1] [.write 0 2] = true ∧
    tRaces [.read 0] [.read 0] = false ∧
    tRaces [.write 0 1] [.write 1 2] = false :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Atomic increments on one cell commute and both
    land: the synchronized case, where sharing a
    cell is safe because the step is indivisible. -/
theorem tAtomicInc_comm (s : TStore) (c d : Nat) :
    tStep (tStep s (.atomicInc c)) (.atomicInc d) =
    tStep (tStep s (.atomicInc d)) (.atomicInc c) := by
  funext x
  by_cases hcd : c = d
  · subst hcd; rfl
  · by_cases hx : x = c
    · subst hx
      simp [tStep, tWrite, hcd]
    · by_cases hx2 : x = d
      · subst hx2
        simp [tStep, tWrite, Ne.symm hcd]
      · simp [tStep, tWrite, hx, hx2]

theorem tAtomicInc_twice (s : TStore) (c : Nat) :
    tStep (tStep s (.atomicInc c)) (.atomicInc c) c =
    s c + 2 := by
  simp [tStep, tWrite_same]
  omega

/-- The thread example: two children writing their
    own cells end in the same store under either
    schedule, and neither races the other. -/
theorem thread_example :
    tInterleave [true, false] [.write 0 1]
        [.write 1 2] (fun _ => 0) 0 = 1 ∧
    tInterleave [false, true] [.write 0 1]
        [.write 1 2] (fun _ => 0) 1 = 2 ∧
    tRaces [.write 0 1] [.write 1 2] = false :=
  ⟨by decide, by decide, by decide⟩




/- ── Generational-handle deepening: set / update ──
   The handle core above proves add/get/remove.  The
   surface also has `world_set` / `world_update`:
   writing through a handle.  The safety content is
   the same generation check on the write side — a
   stale handle must not write into the slot's new
   occupant (the ABA write), a foreign handle must
   not write at all, and a live set changes exactly
   the named slot, keeping its generation so the
   handle stays live.  This core is that write side
   in the fragment's own form, over the same slot
   table: set is the identity unless the handle
   reads live, update is set of a function of the
   current occupant, and the free-list invariant is
   preserved because set never frees or allocates. -/

/-- Total core form of `world_set`: write through a
    live handle, identity for a stale/foreign/null
    handle (the surface reports failure; the core
    threads the world).  Generation is unchanged, so
    the handle stays live after setting. -/
def worldSetSlots (tag : Nat) (slots : Slots)
    (ht hi hg : Nat) (y : Int) : Slots :=
  match slotGet tag slots ht hi hg with
  | some _ => slots.set hi (hg, some y)
  | none => slots

/-- Total core form of `world_update`: apply a
    function to the live occupant, identity
    otherwise. -/
def worldUpdateSlots (tag : Nat) (slots : Slots)
    (ht hi hg : Nat) (f : Int → Int) : Slots :=
  match slotGet tag slots ht hi hg with
  | some x => slots.set hi (hg, some (f x))
  | none => slots

/-- Set through a stale or foreign handle is the
    identity: the write goes nowhere, in particular
    not into a reused slot's new occupant. -/
theorem worldSet_stale_identity {tag ht hi hg : Nat}
    {slots : Slots} {y : Int}
    (h : slotGet tag slots ht hi hg = none) :
    worldSetSlots tag slots ht hi hg y = slots := by
  simp [worldSetSlots, h]

theorem worldUpdate_stale_identity {tag ht hi hg : Nat}
    {slots : Slots} {f : Int → Int}
    (h : slotGet tag slots ht hi hg = none) :
    worldUpdateSlots tag slots ht hi hg f = slots := by
  simp [worldUpdateSlots, h]

/-- Get after set through a live handle reads back
    the written value, and the handle is still live
    (generation unchanged). -/
theorem slotGet_set_self {tag hi hg : Nat}
    {slots : Slots} {x y : Int}
    (hlive : slotGet tag slots tag hi hg = some x) :
    slotGet tag (worldSetSlots tag slots tag hi hg y)
      tag hi hg = some y := by
  have hlen := slotGet_live_length hlive
  have hset : worldSetSlots tag slots tag hi hg y =
      slots.set hi (hg, some y) := by
    simp [worldSetSlots, hlive]
  rw [hset]
  simp [slotGet, List.getElem?_set_self hlen]

/-- Set through one live handle does not disturb a
    different slot's occupant. -/
theorem slotGet_set_other {tag hi hj hg : Nat}
    {slots : Slots} {x y : Int}
    (hlive : slotGet tag slots tag hi hg = some x)
    (hne : hj ≠ hi) (gj : Nat) :
    slotGet tag (worldSetSlots tag slots tag hi hg y)
      tag hj gj = slotGet tag slots tag hj gj := by
  have hset : worldSetSlots tag slots tag hi hg y =
      slots.set hi (hg, some y) := by
    simp [worldSetSlots, hlive]
  rw [hset]
  unfold slotGet
  rw [List.getElem?_set_ne (Ne.symm hne)]

/-- Update is set of the function applied to the
    current occupant, for a live handle; and get
    after update reads the updated value. -/
theorem slotGet_update_self {tag hi hg : Nat}
    {slots : Slots} {x : Int} {f : Int → Int}
    (hlive : slotGet tag slots tag hi hg = some x) :
    slotGet tag
      (worldUpdateSlots tag slots tag hi hg f)
      tag hi hg = some (f x) := by
  have hlen := slotGet_live_length hlive
  have hupd : worldUpdateSlots tag slots tag hi hg f =
      slots.set hi (hg, some (f x)) := by
    simp [worldUpdateSlots, hlive]
  rw [hupd]
  simp [slotGet, List.getElem?_set_self hlen]

/-- The ABA write is rejected: remove a live handle,
    add a new value into the reused slot, and setting
    through the old handle leaves the new occupant
    untouched while the new handle reads it. -/
theorem worldSet_aba {tag hi hg : Nat}
    {slots : Slots} {free : List Nat} {x y z : Int}
    (hlive : slotGet tag slots tag hi hg = some x) :
    let w2 := worldRemoveSlots tag slots free tag hi hg
    let w3 := worldAddSlots w2.1 w2.2 y
    worldSetSlots tag w3.1 tag hi hg z = w3.1 ∧
    slotGet tag w3.1
      (worldNextHandle tag w2.1 w2.2).1
      (worldNextHandle tag w2.1 w2.2).2.1
      (worldNextHandle tag w2.1 w2.2).2.2 = some y := by
  have haba := slotGet_aba (free := free) (y := y) hlive
  refine ⟨worldSet_stale_identity haba.1, haba.2⟩

/-- Set preserves the free-list invariant: it frees
    nothing, allocates nothing, and a set slot stays
    occupied at the same generation. -/
theorem worldWF_set {tag ht hi hg : Nat}
    {slots : Slots} {free : List Nat} {y : Int}
    (hwf : WorldWF slots free) :
    WorldWF (worldSetSlots tag slots ht hi hg y)
      free := by
  cases hget : slotGet tag slots ht hi hg with
  | none =>
      rw [worldSet_stale_identity hget]; exact hwf
  | some x =>
      obtain ⟨htag, hslot⟩ := slotGet_some hget
      have hlen : hi < slots.length :=
        (List.getElem?_eq_some_iff.mp hslot).1
      have hset : worldSetSlots tag slots ht hi hg y =
          slots.set hi (hg, some y) := by
        simp [worldSetSlots, hget]
      rw [hset]
      refine ⟨hwf.1, fun j hj => ?_⟩
      obtain ⟨hlenj, g, hslotj⟩ := hwf.2 j hj
      have hne : j ≠ hi := by
        intro e
        subst e
        rw [hslot] at hslotj
        simp at hslotj
      exact ⟨by simpa using hlenj, g, by
        rw [List.getElem?_set_ne (Ne.symm hne)]; exact hslotj⟩

/-- The handle write example: set and update through
    the issued handle, stale set after remove. -/
theorem handle_set_example :
    let w := worldAddSlots [] [] 10
    slotGet 1 (worldSetSlots 1 w.1 1 0 1 20) 1 0 1 =
        some 20 ∧
    slotGet 1 (worldUpdateSlots 1 w.1 1 0 1 (· + 1))
        1 0 1 = some 11 ∧
    worldSetSlots 1 w.1 1 0 2 99 = w.1 ∧
    worldSetSlots 1 w.1 2 0 1 99 = w.1 :=
  ⟨by decide, by decide, by decide, by decide⟩



/- ── Remaining collections / stdlib core ──
   The collection cores above cover Vec get/set, Map
   set/get/remove and Set add/has/remove.  The stdlib
   surface around them (`library/collections`:
   `set_union`, `set_intersect`, `set_diff`,
   `set_is_subset`, `vec_filter`, `vec_fold`,
   `vec_take`/`vec_drop`, `vec_zip`, `vec_reversed`,
   `vec_contains`) is the same finite-set / list
   algebra one level up: membership in a union is
   disjunction, in an intersection conjunction, in a
   difference conjunction with negation (the
   finite-set laws of Nipkow & Paulson, TPHOLs 2005,
   in this fragment's list form), filter keeps
   exactly the elements satisfying the predicate,
   take/drop split a Vec without loss or reordering,
   and zip pairs up to the shorter length.  Generic
   element types beyond `int`, sorting order and the
   string/math stdlib surfaces are not modelled. -/

/-- `set_union`: normalised concatenation. -/
def setUnion (a b : List Int) : List Int :=
  setNorm (a ++ b)

theorem setUnion_mem {a b : List Int} {y : Int} :
    y ∈ setUnion a b ↔ y ∈ a ∨ y ∈ b := by
  simp [setUnion, setNorm_mem, List.mem_append]

theorem setUnion_nodup (a b : List Int) :
    (setUnion a b).Nodup :=
  setNorm_nodup _

/-- Union membership commutes and is idempotent:
    the algebra does not depend on argument order or
    repetition, only on membership. -/
theorem setUnion_mem_comm {a b : List Int} {y : Int} :
    y ∈ setUnion a b ↔ y ∈ setUnion b a := by
  simp [setUnion_mem, or_comm]

theorem setUnion_self_mem {a : List Int} {y : Int} :
    y ∈ setUnion a a ↔ y ∈ a := by
  simp [setUnion_mem]

/-- `set_intersect`: keep the elements of the first
    set that the second contains. -/
def setInter (a b : List Int) : List Int :=
  a.filter (fun x => setMem b x)

theorem setInter_mem {a b : List Int} {y : Int} :
    y ∈ setInter a b ↔ y ∈ a ∧ y ∈ b := by
  simp [setInter, setMem_iff]

theorem setInter_nodup {a b : List Int}
    (h : a.Nodup) : (setInter a b).Nodup :=
  h.filter _

/-- `set_diff`: keep the elements of the first set
    that the second does not contain. -/
def setDiff (a b : List Int) : List Int :=
  a.filter (fun x => !setMem b x)

theorem setDiff_mem {a b : List Int} {y : Int} :
    y ∈ setDiff a b ↔ y ∈ a ∧ y ∉ b := by
  simp only [setDiff, List.mem_filter]
  constructor
  · rintro ⟨hy, hm⟩
    exact ⟨hy, fun hb =>
      by rw [setMem_iff.mpr hb] at hm; simp at hm⟩
  · rintro ⟨hy, hb⟩
    refine ⟨hy, ?_⟩
    by_cases hm : setMem b y = true
    · exact absurd (setMem_iff.mp hm) hb
    · simpa using hm

/-- Difference and intersection partition the first
    set: every element is in exactly one of them. -/
theorem setDiff_inter_partition {a b : List Int}
    {y : Int} (hy : y ∈ a) :
    (y ∈ setDiff a b ∧ y ∉ setInter a b) ∨
    (y ∈ setInter a b ∧ y ∉ setDiff a b) := by
  by_cases hb : y ∈ b
  · exact Or.inr ⟨setInter_mem.mpr ⟨hy, hb⟩,
      fun h => (setDiff_mem.mp h).2 hb⟩
  · exact Or.inl ⟨setDiff_mem.mpr ⟨hy, hb⟩,
      fun h => hb (setInter_mem.mp h).2⟩

/-- `set_is_subset`: every element of the first set
    is in the second. -/
def setSubset (a b : List Int) : Bool :=
  a.all (fun x => setMem b x)

theorem setSubset_iff {a b : List Int} :
    setSubset a b = true ↔
    ∀ y ∈ a, y ∈ b := by
  unfold setSubset
  rw [List.all_eq_true]
  constructor
  · intro h y hy
    exact setMem_iff.mp (h y hy)
  · intro h y hy
    exact setMem_iff.mpr (h y hy)

theorem setSubset_refl (a : List Int) :
    setSubset a a = true :=
  setSubset_iff.mpr (fun _ hy => hy)

theorem setSubset_union_left (a b : List Int) :
    setSubset a (setUnion a b) = true :=
  setSubset_iff.mpr (fun _ hy =>
    setUnion_mem.mpr (Or.inl hy))

theorem setSubset_inter_left {a b : List Int} :
    setSubset (setInter a b) a = true :=
  setSubset_iff.mpr (fun _ hy =>
    (setInter_mem.mp hy).1)

/-- `vec_filter`: keep exactly the elements the
    predicate accepts, in order. -/
def vecFilter (p : Int → Bool) (xs : List Int) :
    List Int :=
  xs.filter p

theorem vecFilter_mem {p : Int → Bool}
    {xs : List Int} {y : Int} :
    y ∈ vecFilter p xs ↔ y ∈ xs ∧ p y = true := by
  simp [vecFilter]

theorem vecFilter_length_le (p : Int → Bool)
    (xs : List Int) :
    (vecFilter p xs).length ≤ xs.length :=
  List.length_filter_le p xs

/-- Filtering with a predicate that accepts
    everything is the identity; filtering twice is
    filtering by the conjunction. -/
theorem vecFilter_all {p : Int → Bool}
    {xs : List Int} (h : ∀ y ∈ xs, p y = true) :
    vecFilter p xs = xs := by
  unfold vecFilter
  exact List.filter_eq_self.mpr h

theorem vecFilter_filter (p q : Int → Bool)
    (xs : List Int) :
    vecFilter p (vecFilter q xs) =
    vecFilter (fun y => q y && p y) xs := by
  unfold vecFilter
  rw [List.filter_filter]
  apply List.filter_congr
  intro y _
  simp [Bool.and_comm]

/-- `vec_fold`: left fold over the Vec.  Folding a
    concatenation is folding the second part from
    the first part's result — the chunking law. -/
def vecFold (f : Int → Int → Int) (init : Int)
    (xs : List Int) : Int :=
  xs.foldl f init

theorem vecFold_append (f : Int → Int → Int)
    (init : Int) (xs ys : List Int) :
    vecFold f init (xs ++ ys) =
    vecFold f (vecFold f init xs) ys := by
  simp [vecFold, List.foldl_append]

theorem vecFold_sum (xs : List Int) :
    vecFold (· + ·) 0 xs = xs.sum := by
  have aux : ∀ (init : Int) (ys : List Int),
      ys.foldl (· + ·) init = init + ys.sum := by
    intro init ys
    induction ys generalizing init with
    | nil => simp
    | cons y ys ih =>
        simp only [List.foldl_cons, ih, List.sum_cons]
        omega
  unfold vecFold
  rw [aux]
  simp

/-- `vec_take` / `vec_drop`: the split is lossless
    and order-preserving, at every split point. -/
theorem vecTake_drop_append (n : Nat)
    (xs : List Int) :
    xs.take n ++ xs.drop n = xs :=
  List.take_append_drop n xs

theorem vecTake_length (n : Nat) (xs : List Int) :
    (xs.take n).length = min n xs.length :=
  List.length_take

/-- `vec_zip`: pairs up to the shorter length, and
    unzipping the pairs recovers both prefixes. -/
theorem vecZip_length (xs ys : List Int) :
    (xs.zip ys).length = min xs.length ys.length :=
  List.length_zip

theorem vecZip_fst (xs ys : List Int) :
    (xs.zip ys).map Prod.fst =
    xs.take ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          simp [List.zip_cons_cons, ih]

/-- `vec_reversed` and `vec_contains`: reversal
    preserves length and membership. -/
theorem vecReverse_length (xs : List Int) :
    xs.reverse.length = xs.length :=
  List.length_reverse

theorem vecReverse_mem {xs : List Int} {y : Int} :
    y ∈ xs.reverse ↔ y ∈ xs :=
  List.mem_reverse

theorem vecContains_iff {xs : List Int} {y : Int} :
    xs.contains y = true ↔ y ∈ xs := by
  simp

/-- The collections example: union/intersect/diff
    on concrete sets, filter/fold/zip on a Vec. -/
theorem collections_example :
    setSubset [1, 2] (setUnion [1, 2] [2, 3]) =
        true ∧
    setInter [1, 2, 3] [2, 3, 4] = [2, 3] ∧
    setDiff [1, 2, 3] [2] = [1, 3] ∧
    vecFilter (fun y => y % 2 == 0) [1, 2, 3, 4] =
        [2, 4] ∧
    vecFold (· + ·) 0 [1, 2, 3] = 6 ∧
    ([1, 2, 3].zip [10, 20]).length = 2 :=
  ⟨by decide, by decide, by decide, by decide,
   by decide, by decide⟩



/- ── Option / Result stdlib core ──
   `Option<T>` and `Result<T, E>` are the stdlib's
   absence/error carriers (`library/core`: `option_map`,
   `option_and_then`, `option_filter`, `option_or_else`,
   `option_flatten`, `option_unwrap_or`, `option_ok_or`,
   `result_map`, `result_map_err`, `result_and_then`,
   `result_or_else`, `result_to_option`).  Their safety
   content is that absence and error propagate without
   being inspected into existence: mapping over `None`
   stays `None`, chaining from `Err` stays that `Err`,
   and the combinators obey the functor/monad laws
   (Moggi, "Notions of computation and monads", 1991;
   Wadler, "Monads for functional programming", 1995)
   in this fragment's own form, over abstract element
   types.  The panicking unwraps are the defined-panic
   surface and are not modelled as total functions. -/

def optMap {α β : Type} (f : α → β) :
    Option α → Option β
  | some x => some (f x)
  | none => none

def optAndThen {α β : Type} (o : Option α)
    (f : α → Option β) : Option β :=
  match o with
  | some x => f x
  | none => none

def optFilter {α : Type} (keep : α → Bool) :
    Option α → Option α
  | some x => if keep x then some x else none
  | none => none

def optOrElse {α : Type} (o : Option α)
    (fallback : Unit → Option α) : Option α :=
  match o with
  | some x => some x
  | none => fallback ()

def optFlatten {α : Type} :
    Option (Option α) → Option α
  | some o => o
  | none => none

def optUnwrapOr {α : Type} (o : Option α)
    (fallback : α) : α :=
  match o with
  | some x => x
  | none => fallback

theorem optMap_none {α β : Type} (f : α → β) :
    optMap f (none : Option α) = none := rfl

theorem optMap_id {α : Type} (o : Option α) :
    optMap id o = o := by
  cases o <;> rfl

theorem optMap_comp {α β γ : Type} (f : β → γ)
    (g : α → β) (o : Option α) :
    optMap (f ∘ g) o = optMap f (optMap g o) := by
  cases o <;> rfl

/-- Monad laws for `Option`: left identity, right
    identity, associativity.  Chaining never invents
    a value from `None`. -/
theorem optAndThen_some {α β : Type} (x : α)
    (f : α → Option β) :
    optAndThen (some x) f = f x := rfl

theorem optAndThen_none {α β : Type}
    (f : α → Option β) :
    optAndThen (none : Option α) f = none := rfl

theorem optAndThen_id {α : Type} (o : Option α) :
    optAndThen o some = o := by
  cases o <;> rfl

theorem optAndThen_assoc {α β γ : Type}
    (o : Option α) (f : α → Option β)
    (g : β → Option γ) :
    optAndThen (optAndThen o f) g =
    optAndThen o (fun x => optAndThen (f x) g) := by
  cases o <;> rfl

theorem optFilter_some_iff {α : Type}
    {keep : α → Bool} {x y : α} :
    optFilter keep (some x) = some y ↔
    x = y ∧ keep x = true := by
  unfold optFilter
  by_cases h : keep x = true
  · simp [h]
  · simp [h]

theorem optOrElse_some {α : Type} (x : α)
    (fallback : Unit → Option α) :
    optOrElse (some x) fallback = some x := rfl

theorem optFlatten_andThen {α : Type}
    (o : Option (Option α)) :
    optFlatten o = optAndThen o id := by
  cases o with
  | none => rfl
  | some o => cases o <;> rfl

theorem optUnwrapOr_some {α : Type} (x fallback : α) :
    optUnwrapOr (some x) fallback = x := rfl

theorem optUnwrapOr_none {α : Type} (fallback : α) :
    optUnwrapOr (none : Option α) fallback =
    fallback := rfl

/-- `Result` in core form: `ok` carries the value,
    `err` the error; combinators touch only their
    own side. -/
inductive XResult (α ε : Type) where
  | ok (x : α)
  | err (e : ε)
  deriving DecidableEq, Repr

def resMap {α β ε : Type} (f : α → β) :
    XResult α ε → XResult β ε
  | .ok x => .ok (f x)
  | .err e => .err e

def resMapErr {α ε φ : Type} (f : ε → φ) :
    XResult α ε → XResult α φ
  | .ok x => .ok x
  | .err e => .err (f e)

def resAndThen {α β ε : Type} (r : XResult α ε)
    (f : α → XResult β ε) : XResult β ε :=
  match r with
  | .ok x => f x
  | .err e => .err e

def resOrElse {α ε φ : Type} (r : XResult α ε)
    (fallback : ε → XResult α φ) : XResult α φ :=
  match r with
  | .ok x => .ok x
  | .err e => fallback e

def resToOption {α ε : Type} :
    XResult α ε → Option α
  | .ok x => some x
  | .err _ => none

def optOkOr {α ε : Type} (o : Option α) (e : ε) :
    XResult α ε :=
  match o with
  | some x => .ok x
  | none => .err e

theorem resMap_err {α β ε : Type} (f : α → β)
    (e : ε) :
    resMap f (XResult.err e : XResult α ε) =
    .err e := rfl

theorem resMap_id {α ε : Type} (r : XResult α ε) :
    resMap id r = r := by
  cases r <;> rfl

theorem resMap_comp {α β γ ε : Type} (f : β → γ)
    (g : α → β) (r : XResult α ε) :
    resMap (f ∘ g) r = resMap f (resMap g r) := by
  cases r <;> rfl

theorem resMapErr_ok {α ε φ : Type} (f : ε → φ)
    (x : α) :
    resMapErr f (XResult.ok x : XResult α ε) =
    .ok x := rfl

/-- Monad laws for `Result`, and error propagation:
    chaining from `Err` is that `Err`, untouched. -/
theorem resAndThen_ok {α β ε : Type} (x : α)
    (f : α → XResult β ε) :
    resAndThen (.ok x) f = f x := rfl

theorem resAndThen_err {α β ε : Type} (e : ε)
    (f : α → XResult β ε) :
    resAndThen (.err e) f = .err e := rfl

theorem resAndThen_id {α ε : Type}
    (r : XResult α ε) :
    resAndThen r XResult.ok = r := by
  cases r <;> rfl

theorem resAndThen_assoc {α β γ ε : Type}
    (r : XResult α ε) (f : α → XResult β ε)
    (g : β → XResult γ ε) :
    resAndThen (resAndThen r f) g =
    resAndThen r (fun x => resAndThen (f x) g) := by
  cases r <;> rfl

theorem resOrElse_ok {α ε φ : Type} (x : α)
    (fallback : ε → XResult α φ) :
    resOrElse (.ok x) fallback = .ok x := rfl

/-- `option_ok_or` then `result_to_option` round-trips
    the Option: absence becomes error becomes absence,
    a value survives both ways. -/
theorem optOkOr_toOption {α ε : Type}
    (o : Option α) (e : ε) :
    resToOption (optOkOr o e) = o := by
  cases o <;> rfl

theorem resToOption_map {α β ε : Type} (f : α → β)
    (r : XResult α ε) :
    resToOption (resMap f r) =
    optMap f (resToOption r) := by
  cases r <;> rfl

/-- The Option/Result example. -/
theorem option_result_example :
    optMap (· + 1) (some 1) = some 2 ∧
    optAndThen (none : Option Int)
        (fun x => some (x + 1)) = none ∧
    resAndThen (XResult.err "bad" :
        XResult Int String)
        (fun x => XResult.ok (x + 1)) =
      XResult.err "bad" ∧
    resToOption (optOkOr (none : Option Int) "bad") =
      none :=
  ⟨rfl, rfl, rfl, rfl⟩



/- ── Or-pattern / guard core ──
   An or-pattern arm (`A | B -> ...`) is one arm with
   several alternatives; a guarded arm (`P if cond ->
   ...`) may fail at runtime even when its pattern
   matches.  Maranget's usefulness algorithm expands
   an or-pattern into one row per alternative during
   specialization, and a guard contributes no coverage
   at all: a guarded arm never makes a probe exhaustive
   and never makes a later arm unreachable, because the
   guard can always be false (Maranget, "Warnings for
   pattern matching", JFP 2007; the guard rule as
   implemented in rustc's match checker), in this
   fragment's own flat form over the `Pat` core above.
   Nested or-patterns, guard expressions themselves
   and binding consistency across alternatives are not
   modelled. -/

/-- One probe arm: a list of or-alternatives (a plain
    arm is the one-alternative case) and whether a
    guard can make it fail. -/
structure GArm where
  alts : List Pat
  guarded : Bool
  deriving DecidableEq, Repr

/-- Coverage an arm contributes to exhaustiveness: an
    unguarded arm covers every variant any alternative
    matches; a guarded arm covers nothing, whatever it
    names — the guard may be false. -/
def armCovers (arm : GArm) (v : Nat) : Bool :=
  if arm.guarded then false
  else arm.alts.any (fun p => patMatches p v)

def coveredByG (arms : List GArm) (v : Nat) : Bool :=
  arms.any (fun arm => armCovers arm v)

def exhaustiveG (variants : List Nat)
    (arms : List GArm) : Bool :=
  variants.all (coveredByG arms)

/-- Usefulness against guarded/or arms: the candidate
    (itself an or-pattern, unguarded) matches some
    variant no earlier arm covers. -/
def usefulG (variants : List Nat) (before : List GArm)
    (cand : List Pat) : Bool :=
  variants.any (fun v =>
    cand.any (fun p => patMatches p v) &&
      !coveredByG before v)

/-- Row expansion: the flat pattern rows an arm list
    is equivalent to — every alternative of every
    unguarded arm, guarded arms contributing no row. -/
def expandArms (arms : List GArm) : List Pat :=
  arms.flatMap (fun arm =>
    if arm.guarded then [] else arm.alts)

/-- Or-expansion is exact for coverage: covering by
    or/guard arms is covering by the expanded rows.
    This is Maranget's specialization step for
    or-patterns, stated as a coverage equality. -/
theorem coveredByG_expand (arms : List GArm)
    (v : Nat) :
    coveredByG arms v =
    coveredBy (expandArms arms) v := by
  unfold coveredByG coveredBy expandArms armCovers
  rw [List.any_flatMap]
  refine List.any_congr rfl ?_
  intro arm
  by_cases hg : arm.guarded = true
  · simp [hg]
  · have hg' : arm.guarded = false := by
      cases h : arm.guarded with
      | false => rfl
      | true => exact absurd h hg
    simp [hg']

/-- Exhaustiveness over or/guard arms is
    exhaustiveness over the expanded rows, so the
    flat core's theorems apply unchanged. -/
theorem exhaustiveG_expand (variants : List Nat)
    (arms : List GArm) :
    exhaustiveG variants arms =
    exhaustive variants (expandArms arms) := by
  unfold exhaustiveG exhaustive
  refine List.all_congr rfl ?_
  intro v
  exact coveredByG_expand arms v

/-- An or-arm covers exactly the union of its
    alternatives: one alternative matching is enough,
    and no alternative matching is not covered. -/
theorem or_arm_covers_iff {alts : List Pat}
    {v : Nat} :
    armCovers ⟨alts, false⟩ v = true ↔
    ∃ p ∈ alts, patMatches p v = true := by
  unfold armCovers
  simp [List.any_eq_true]

/-- A guard gives no coverage: adding a guarded arm,
    even a guarded wildcard, changes no variant's
    coverage, exhaustiveness, or missing witness. -/
theorem guarded_arm_no_coverage
    (arms : List GArm) (alts : List Pat) (v : Nat) :
    coveredByG (⟨alts, true⟩ :: arms) v =
    coveredByG arms v := by
  unfold coveredByG armCovers
  simp

theorem guarded_arm_not_exhaustive
    {variants : List Nat} {arms : List GArm}
    (alts : List Pat) :
    exhaustiveG variants (⟨alts, true⟩ :: arms) =
    exhaustiveG variants arms := by
  unfold exhaustiveG
  refine List.all_congr rfl ?_
  intro v
  exact guarded_arm_no_coverage arms alts v

/-- The missing witness survives a guarded arm: if
    variant `v` was uncovered, a guarded wildcard
    naming it still leaves it the witness. -/
theorem guarded_wild_keeps_witness
    {variants : List Nat} {arms : List GArm}
    {v : Nat} (hv : v ∈ variants)
    (h : coveredByG arms v = false) :
    exhaustiveG variants
      (⟨[.wild], true⟩ :: arms) = false := by
  rw [guarded_arm_not_exhaustive]
  unfold exhaustiveG
  rw [List.all_eq_false]
  exact ⟨v, hv, by simp [h]⟩

/-- A guarded arm never makes a later arm redundant:
    usefulness after a guarded wildcard is usefulness
    against no arms at all. -/
theorem guarded_arm_not_redundant
    {variants : List Nat} {cand : List Pat}
    (alts : List Pat) :
    usefulG variants [⟨alts, true⟩] cand =
    usefulG variants [] cand := by
  unfold usefulG
  refine List.any_congr rfl ?_
  intro v
  rw [guarded_arm_no_coverage]

/-- An unguarded or-arm naming every variant is
    exhaustive with no wildcard: or-alternatives
    count for coverage exactly like separate arms. -/
theorem or_arm_all_variants_exhaustive
    {variants : List Nat}
    (h : ∀ v ∈ variants, Pat.tag v ∈
      variants.map Pat.tag) :
    exhaustiveG variants
      [⟨variants.map Pat.tag, false⟩] = true := by
  rw [exhaustiveG_expand]
  have hexp : expandArms
      [⟨variants.map Pat.tag, false⟩] =
      variants.map Pat.tag := by simp [expandArms]
  rw [hexp]
  exact all_variants_named_exhaustive _ h

/-- The or/guard example: `0 | 1` plus `2` is
    exhaustive over three variants, `0 | 1` alone
    leaves `2` uncovered, a guarded wildcard does not
    rescue it, and the arm after a guarded wildcard
    is still useful. -/
theorem or_guard_example :
    exhaustiveG [0, 1, 2]
      [⟨[.tag 0, .tag 1], false⟩,
       ⟨[.tag 2], false⟩] = true ∧
    exhaustiveG [0, 1, 2]
      [⟨[.tag 0, .tag 1], false⟩] = false ∧
    exhaustiveG [0, 1, 2]
      [⟨[.tag 0, .tag 1], false⟩,
       ⟨[.wild], true⟩] = false ∧
    usefulG [0, 1, 2] [⟨[.wild], true⟩]
      [.tag 2] = true ∧
    usefulG [0, 1, 2] [⟨[.wild], false⟩]
      [.tag 2] = false :=
  ⟨by decide, by decide, by decide, by decide,
   by decide⟩



/- ── Mutually recursive forge core ──
   Two forges may name each other in their fields
   (`forge A { b: B }`, `forge B { a: Option<A> }` in
   surface shape).  In Lean this is a mutual inductive
   block, and it is only accepted under strict
   positivity: each forge may occur in the other's
   constructor only in a strictly positive position,
   never to the left of an arrow — otherwise the
   logic itself becomes inconsistent (Lean reference,
   "Recursive Definitions", mutual inductives and
   strict positivity), in this fragment's own form.
   The core pair: `MForgeA` always holds an `MForgeB`;
   `MForgeB` is a leaf or holds an `MForgeA` back.
   Every node carries the capsule depth that allocated
   it, like the main fragment's aggregates.  Field
   reads go both directions, a well-formed pair (every
   node at one depth) keeps that depth through every
   read — capsule depth is preserved, so a sub-forge
   can never be deeper than its parent — and reads
   are total (progress) with the result at the same
   depth (preservation).  Layout, drop glue and
   generic mutual forges are not modelled. -/

mutual
  /-- Forge A: a scalar field and the B it holds. -/
  inductive MForgeA where
    | mk (depth : Nat) (x : Int) (b : MForgeB)
  /-- Forge B: a leaf, or a node holding an A back. -/
  inductive MForgeB where
    | leaf (depth : Nat) (y : Int)
    | node (depth : Nat) (y : Int) (a : MForgeA)
end

mutual
  def mDepthA : MForgeA → Nat
    | .mk d _ _ => d
  def mDepthB : MForgeB → Nat
    | .leaf d _ => d
    | .node d _ _ => d
end

/-- Field reads, both directions. -/
def mReadB (a : MForgeA) : MForgeB :=
  match a with
  | .mk _ _ b => b

def mReadA : MForgeB → Option MForgeA
  | .leaf _ _ => none
  | .node _ _ a => some a

def mScalarA : MForgeA → Int
  | .mk _ x _ => x

def mScalarB : MForgeB → Int
  | .leaf _ y => y
  | .node _ y _ => y

mutual
  /-- Well-formed at depth `d`: this node and every
      node reachable through fields sit at `d` — the
      capsule discipline that a forge and everything
      it holds were allocated in one region. -/
  inductive MWfA : Nat → MForgeA → Prop where
    | mk {d : Nat} {x : Int} {b : MForgeB} :
        MWfB d b → MWfA d (.mk d x b)
  inductive MWfB : Nat → MForgeB → Prop where
    | leaf {d : Nat} {y : Int} : MWfB d (.leaf d y)
    | node {d : Nat} {y : Int} {a : MForgeA} :
        MWfA d a → MWfB d (.node d y a)
end

/-- Construction at a depth: a well-formed B wrapped
    in an A at the same depth is well-formed, and
    both depths read back as that depth. -/
theorem mMkA_wf {d : Nat} {x : Int} {b : MForgeB}
    (h : MWfB d b) : MWfA d (.mk d x b) :=
  MWfA.mk h

theorem mMkA_depth (d : Nat) (x : Int)
    (b : MForgeB) :
    mDepthA (.mk d x b) = d ∧
    mDepthB (mReadB (.mk d x b)) = mDepthB b :=
  ⟨rfl, rfl⟩

/-- Preservation, A → B: reading the B field of a
    well-formed A yields a well-formed B at the same
    capsule depth — the sub-forge is never deeper
    than its parent. -/
theorem mReadB_preserves {d : Nat} {a : MForgeA}
    (h : MWfA d a) :
    MWfB d (mReadB a) ∧ mDepthB (mReadB a) = d := by
  cases h with
  | mk hb => exact ⟨hb, by cases hb <;> rfl⟩

/-- Preservation, B → A: reading the A field of a
    well-formed B node yields a well-formed A at the
    same depth; a leaf has no A to read. -/
theorem mReadA_preserves {d : Nat} {b : MForgeB}
    (h : MWfB d b) :
    (∀ a, mReadA b = some a →
      MWfA d a ∧ mDepthA a = d) ∧
    (mDepthB b = d) := by
  cases h with
  | leaf => exact ⟨fun a ha => by simp [mReadA] at ha, rfl⟩
  | node ha =>
      refine ⟨?_, rfl⟩
      intro a ha
      simp only [mReadA, Option.some.injEq] at ha
      subst ha
      exact ⟨ha, by cases ha; rfl⟩

/-- Progress: every field read on every value
    produces a result — scalar reads always, the B
    read always, the A read exactly on nodes.  No
    read is stuck. -/
theorem mReads_progress (a : MForgeA) (b : MForgeB) :
    (∃ x, mScalarA a = x) ∧
    (∃ y, mScalarB b = y) ∧
    (∃ b', mReadB a = b') ∧
    (mReadA b = none ∨
      ∃ a', mReadA b = some a') := by
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
  cases b with
  | leaf d y => exact Or.inl rfl
  | node d y a' => exact Or.inr ⟨a', rfl⟩

/-- The round trip A → B → A: when B holds an A
    back, reading through both fields reaches a
    well-formed A at the original depth, so mutual
    field chains never deepen the region. -/
theorem mRoundTrip_depth {d : Nat} {a a' : MForgeA}
    (h : MWfA d a) (h' : mReadA (mReadB a) = some a') :
    MWfA d a' ∧ mDepthA a' = d :=
  (mReadA_preserves (mReadB_preserves h).1).1 a' h'

-- Size decreases along field reads: the mutual
-- recursion is structural, so field chains through
-- a finite value terminate.
mutual
  def mSizeA : MForgeA → Nat
    | .mk _ _ b => mSizeB b + 1
  def mSizeB : MForgeB → Nat
    | .leaf _ _ => 1
    | .node _ _ a => mSizeA a + 1
end

theorem mReadB_size_lt (a : MForgeA) :
    mSizeB (mReadB a) < mSizeA a := by
  cases a
  simp [mReadB, mSizeA]

theorem mReadA_size_lt {b : MForgeB} {a : MForgeA}
    (h : mReadA b = some a) :
    mSizeA a < mSizeB b := by
  cases b with
  | leaf d y => simp [mReadA] at h
  | node d y a' =>
      simp only [mReadA, Option.some.injEq] at h
      subst h
      simp [mSizeB]

/-- The mutual-forge example: A holds B holds A
    holds a leaf B, all at capsule depth 2; reads
    both ways keep depth 2 and the scalars read
    back. -/
theorem mutual_forge_example :
    let inner : MForgeA :=
      .mk 2 10 (.leaf 2 20)
    let outer : MForgeA :=
      .mk 2 1 (.node 2 2 inner)
    MWfA 2 outer ∧
    mDepthB (mReadB outer) = 2 ∧
    (match mReadA (mReadB outer) with
     | some a => mScalarA a = 10 ∧ mDepthA a = 2
     | none => False) ∧
    mScalarB (mReadB outer) = 2 := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · exact MWfA.mk (MWfB.node
      (MWfA.mk MWfB.leaf))
  · exact ⟨rfl, rfl⟩



/- ── Generic bounds / monomorphization core ──
   A bounded type parameter (`T: Send`, a nexus bound
   in surface shape) is a promise checked at every
   instantiation: the argument type must satisfy the
   bound, and only then may the generic body be
   monomorphized — substituted with the argument —
   and used as a concrete definition.  The soundness
   content is Featherweight Generic Java's: type
   substitution preserves typing, so a body checked
   once against the bound stays checked at every
   instantiation that honours it (Igarashi, Pierce &
   Wadler, "Featherweight Java", TOPLAS 2001, and its
   generic extension), in this fragment's own form
   over the `GType` shapes and two-bit summary above:
   a bound is a required Send/Sync pair, satisfaction
   is read off the summary, the instantiation check
   is exact (accepts exactly the satisfying
   arguments), substitution preserves a summary
   requirement, and a monomorphized body over
   parameter-free arguments contains no parameter —
   it is a concrete type, judged on its own.  Trait
   method resolution, bound inference and code
   generation per instantiation are not modelled. -/

/-- A bound on a type parameter: the Send/Sync pair
    the argument's summary must meet.  `(true, false)`
    is a `Send` bound, `(false, true)` a `Sync`
    bound, `(true, true)` both, `(false, false)`
    unbounded. -/
abbrev GBound := Bool × Bool

/-- Does a summary meet a bound?  Every bit the bound
    requires, the summary has. -/
def gMeets (summary bound : Bool × Bool) : Bool :=
  (!bound.1 || summary.1) && (!bound.2 || summary.2)

theorem gMeets_iff {summary bound : Bool × Bool} :
    gMeets summary bound = true ↔
    (bound.1 = true → summary.1 = true) ∧
    (bound.2 = true → summary.2 = true) := by
  unfold gMeets
  cases hb1 : bound.1 <;> cases hb2 : bound.2 <;>
    cases hs1 : summary.1 <;> cases hs2 : summary.2 <;>
    simp

/-- Every summary meets the unbounded bound, and a
    stronger bound's satisfaction implies a weaker
    one's (bound weakening is free). -/
theorem gMeets_unbounded (summary : Bool × Bool) :
    gMeets summary (false, false) = true := by
  simp [gMeets]

theorem gMeets_weaken {summary b₁ b₂ : Bool × Bool}
    (h : gMeets summary b₁ = true)
    (hw : gMeets b₁ b₂ = true) :
    gMeets summary b₂ = true := by
  rw [gMeets_iff] at h hw ⊢
  exact ⟨fun hb => h.1 (hw.1 hb),
    fun hb => h.2 (hw.2 hb)⟩

/-- The instantiation check: every parameter's
    argument meets that parameter's bound.  This is
    the check the compiler runs where a generic is
    instantiated, before monomorphizing. -/
def gCheckInst (bounds : Nat → GBound)
    (σ : Nat → GType) : Prop :=
  ∀ n, gMeets (gSummary (fun _ => (true, true))
    (σ n)) (bounds n) = true

/-- A violating argument is rejected: if some
    parameter's argument misses its bound, the
    instantiation check does not pass — there is no
    instantiation that smuggles a raw pointer past a
    `Send` bound. -/
theorem gCheckInst_reject {bounds : Nat → GBound}
    {σ : Nat → GType} {n : Nat}
    (h : gMeets (gSummary (fun _ => (true, true))
      (σ n)) (bounds n) = false) :
    ¬ gCheckInst bounds σ := by
  intro hcheck
  rw [hcheck n] at h
  exact Bool.noConfusion h

/-- The substitution lemma for bounds (FGJ's typing
    preservation, summary form): a generic body
    whose summary meets a requirement when each
    parameter is read at its argument's summary still
    meets that requirement after monomorphizing
    substitution — checking the body once against
    the bounds is checking every instantiation. -/
theorem gSubst_preserves_meets
    (env : Nat → Bool × Bool) (σ : Nat → GType)
    (body : GType) (req : GBound)
    (h : gMeets
      (gSummary (fun n => gSummary env (σ n)) body)
      req = true) :
    gMeets (gSummary env (gSubst σ body)) req =
      true := by
  rw [gSummary_subst]
  exact h

/-- The bounded-parameter form: if every argument
    meets its bound, then a body that meets a
    requirement under the bounds themselves — the
    worst summaries the bounds allow — meets it at
    the instantiation.  (Summary bits only improve
    when an argument beats its bound, and `gMeets`
    is monotone in the summary; stated here for the
    one-parameter body that is the parameter in a
    container, the `Vec<T>` shape.) -/
theorem gBound_instantiation_meets
    {bound req : GBound} {arg : GType}
    (harg : gMeets
      (gSummary (fun _ => (true, true)) arg)
      bound = true)
    (hbody : gMeets bound req = true) :
    gMeets (gSummary (fun _ => (true, true))
      (gSubst (fun _ => arg) (.app (.param 0))))
      req = true := by
  rw [gApp_summary]
  exact gMeets_weaken harg hbody

/-- Parameter-free: a concrete type, no parameter
    left to instantiate. -/
def gParamFree : GType → Prop
  | .param _ => False
  | .ref inner => gParamFree inner
  | .mutRef inner => gParamFree inner
  | .app inner => gParamFree inner
  | .pair a b => gParamFree a ∧ gParamFree b
  | _ => True

/-- Monomorphization produces a concrete type:
    substituting parameter-free arguments into any
    generic body leaves no parameter behind, so the
    result is judged — and compiled — as an ordinary
    concrete definition. -/
theorem gSubst_paramFree {σ : Nat → GType}
    (hσ : ∀ n, gParamFree (σ n)) (body : GType) :
    gParamFree (gSubst σ body) := by
  induction body with
  | scalar => trivial
  | rawPtr => trivial
  | flux => trivial
  | closure => trivial
  | syncLeaf => trivial
  | param n => exact hσ n
  | ref inner ih => exact ih
  | mutRef inner ih => exact ih
  | app inner ih => exact ih
  | pair a b iha ihb => exact ⟨iha, ihb⟩

/-- Monomorphization is per-instantiation: two
    different arguments give two concrete bodies,
    each with its own summary, and neither contains
    the parameter. -/
theorem monomorphization_example :
    gParamFree (gSubst (fun _ => .scalar)
      (.pair (.app (.param 0)) .scalar)) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .scalar)
        (.pair (.app (.param 0)) .scalar)) =
        (true, true) ∧
    gSummary (fun _ => (true, true))
      (gSubst (fun _ => .closure)
        (.pair (.app (.param 0)) .scalar)) =
        (true, false) ∧
    ¬ gCheckInst (fun _ => (true, true))
      (fun _ => .rawPtr) ∧
    gCheckInst (fun _ => (true, false))
      (fun _ => .closure) := by
  refine ⟨gSubst_paramFree (σ := fun _ => .scalar) (fun _ => trivial) _,
    rfl, rfl, ?_, ?_⟩
  · exact gCheckInst_reject (n := 0) rfl
  · intro n
    rfl



/- ── Thread happens-before core ──
   The thread-semantics core above interleaves actions
   over a sequentially consistent store.  This core is
   the ordering discipline that makes that store the
   right model for race-free programs: happens-before
   (Lamport, "Time, clocks, and the ordering of
   events in a distributed system", CACM 1978).
   Program order, spawn (everything before the spawn
   happens-before the child), join (everything in the
   child happens-before what follows the join) and
   mutex release-to-acquire are the synchronizing
   edges; happens-before is their transitive closure.
   A data race is two conflicting accesses — same
   cell, at least one a write, different threads —
   with no happens-before order either way.  Proved:
   every happens-before edge goes forward in the
   execution, so the relation is acyclic and any
   execution order respecting it is a sequentially
   consistent witness; spawn/join order the parent
   and child accesses around them; mutex-protected
   critical sections are ordered, so accesses inside
   them do not race.  This is the DRF-SC shape — a
   data-race-free program has sequentially consistent
   behaviour (Adve & Hill, "Weak ordering", ISCA
   1990; the local DRF guarantee mechanized for
   relaxed accesses by Cho et al., PLDI 2021) — at
   fragment level only: no weak-memory model, no
   relaxed atomics, no real OS threads are claimed. -/

/-- One thread event in an execution: a cell access,
    a spawn/join of a child thread, or a mutex
    acquire/release. -/
inductive EvKind where
  | read (cell : Nat)
  | write (cell : Nat)
  | spawn (child : Nat)
  | join (child : Nat)
  | acquire (mutex : Nat)
  | release (mutex : Nat)
  deriving DecidableEq, Repr

structure Ev where
  tid : Nat
  kind : EvKind
  deriving DecidableEq, Repr

/-- Happens-before over positions in one execution:
    reflexive-transitive closure of program order,
    spawn, join and mutex release-to-acquire edges.
    Edges only ever point forward in the execution. -/
inductive HB (evs : List Ev) : Nat → Nat → Prop where
  | refl (i : Nat) : HB evs i i
  | trans {i j k : Nat} :
      HB evs i j → HB evs j k → HB evs i k
  | prog {i j : Nat} {a b : Ev}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (htid : a.tid = b.tid) (hlt : i < j) :
      HB evs i j
  | spawn {i j : Nat} {a b : Ev} {child : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hkind : a.kind = .spawn child)
      (htid : b.tid = child) (hlt : i < j) :
      HB evs i j
  | join {i j : Nat} {a b : Ev} {child : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hkind : b.kind = .join child)
      (htid : a.tid = child) (hlt : i < j) :
      HB evs i j
  | mutex {i j : Nat} {a b : Ev} {m : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hrel : a.kind = .release m)
      (hacq : b.kind = .acquire m) (hlt : i < j) :
      HB evs i j

/-- Happens-before never goes backward: if `i`
    happens-before `j` in an execution, `i` is not
    after `j`.  Hence no cycles — an execution order
    can always respect every edge, which is the
    sequentially consistent witness. -/
theorem hb_le {evs : List Ev} {i j : Nat}
    (h : HB evs i j) : i ≤ j := by
  induction h with
  | refl i => exact Nat.le_refl i
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2
  | prog _ _ _ hlt => exact Nat.le_of_lt hlt
  | spawn _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | join _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | mutex _ _ _ _ hlt => exact Nat.le_of_lt hlt

theorem hb_antisymm {evs : List Ev} {i j : Nat}
    (h1 : HB evs i j) (h2 : HB evs j i) : i = j :=
  Nat.le_antisymm (hb_le h1) (hb_le h2)

/-- Conflicting accesses: same cell, at least one a
    write, different threads. -/
def evCell : EvKind → Option Nat
  | .read c => some c
  | .write c => some c
  | _ => none

def evIsWrite : EvKind → Bool
  | .write _ => true
  | _ => false

def conflicting (a b : Ev) : Prop :=
  a.tid ≠ b.tid ∧
  ∃ c, evCell a.kind = some c ∧
    evCell b.kind = some c ∧
    (evIsWrite a.kind = true ∨
      evIsWrite b.kind = true)

/-- A data race: conflicting accesses with no
    happens-before order in either direction. -/
def dataRace (evs : List Ev) (i j : Nat) : Prop :=
  ∃ a b, evs[i]? = some a ∧ evs[j]? = some b ∧
    conflicting a b ∧ ¬ HB evs i j ∧ ¬ HB evs j i

/-- Ordered conflicting accesses do not race: one
    happens-before edge either way is enough. -/
theorem hb_ordered_no_race {evs : List Ev}
    {i j : Nat} (h : HB evs i j) :
    ¬ dataRace evs i j := by
  intro hr
  obtain ⟨_, _, _, _, _, hnot, _⟩ := hr
  exact hnot h

/-- Spawn orders the parent before the child: a
    parent access before the spawn happens-before a
    child access after it. -/
theorem spawn_orders {evs : List Ev}
    {i s j : Nat} {a p b : Ev} {child : Nat}
    (hi : evs[i]? = some a) (hs : evs[s]? = some p)
    (hj : evs[j]? = some b)
    (hparent : a.tid = p.tid)
    (hkind : p.kind = .spawn child)
    (htid : b.tid = child)
    (h1 : i < s) (h2 : s < j) :
    HB evs i j ∧ ¬ dataRace evs i j := by
  have hhb : HB evs i j :=
    HB.trans (HB.prog hi hs hparent h1)
      (HB.spawn hs hj hkind htid h2)
  exact ⟨hhb, hb_ordered_no_race hhb⟩

/-- Join orders the child before the parent: a child
    access before the join happens-before a parent
    access after it. -/
theorem join_orders {evs : List Ev}
    {i s j : Nat} {a p b : Ev} {child : Nat}
    (hi : evs[i]? = some a) (hs : evs[s]? = some p)
    (hj : evs[j]? = some b)
    (hkind : p.kind = .join child)
    (htid : a.tid = child)
    (hparent : p.tid = b.tid)
    (h1 : i < s) (h2 : s < j) :
    HB evs i j ∧ ¬ dataRace evs i j := by
  have hhb : HB evs i j :=
    HB.trans (HB.join hi hs hkind htid h1)
      (HB.prog hs hj hparent h2)
  exact ⟨hhb, hb_ordered_no_race hhb⟩

/-- Mutex critical sections are ordered: an access
    before a release happens-before an access after
    the next acquire of the same mutex, so protected
    accesses — even conflicting ones — do not race.
    This is the synchronization the surface mutex
    provides, at fragment level. -/
theorem mutex_orders {evs : List Ev}
    {i r q j : Nat} {a rel acq b : Ev} {m : Nat}
    (hi : evs[i]? = some a) (hr : evs[r]? = some rel)
    (hq : evs[q]? = some acq) (hj : evs[j]? = some b)
    (h1tid : a.tid = rel.tid)
    (hrel : rel.kind = .release m)
    (hacq : acq.kind = .acquire m)
    (h2tid : acq.tid = b.tid)
    (h1 : i < r) (h2 : r < q) (h3 : q < j) :
    HB evs i j ∧ ¬ dataRace evs i j := by
  have hhb : HB evs i j :=
    HB.trans (HB.prog hi hr h1tid h1)
      (HB.trans (HB.mutex hr hq hrel hacq h2)
        (HB.prog hq hj h2tid h3))
  exact ⟨hhb, hb_ordered_no_race hhb⟩

/-- The DRF-SC shape, fragment form: in a race-free
    execution every conflicting pair is ordered by
    happens-before one way or the other, and that
    order agrees with the execution order — so the
    execution itself is a sequentially consistent
    witness for the program.  (The full DRF-SC
    theorem over a weak-memory model is not claimed;
    this is its ordering core.) -/
theorem drf_sc_shape {evs : List Ev}
    (hdrf : ∀ i j, ¬ dataRace evs i j)
    {i j : Nat} {a b : Ev}
    (hi : evs[i]? = some a) (hj : evs[j]? = some b)
    (hconf : conflicting a b) :
    (HB evs i j ∧ i ≤ j) ∨ (HB evs j i ∧ j ≤ i) := by
  by_cases h1 : HB evs i j
  · exact Or.inl ⟨h1, hb_le h1⟩
  · by_cases h2 : HB evs j i
    · exact Or.inr ⟨h2, hb_le h2⟩
    · exact absurd ⟨a, b, hi, hj, hconf, h1, h2⟩
        (hdrf i j)

/-- The happens-before example: parent writes, spawns
    child 1, child reads under a mutex the parent
    released, parent joins — every conflicting pair
    is ordered, nothing races. -/
theorem happens_before_example :
    let evs : List Ev :=
      [⟨0, .acquire 0⟩, ⟨0, .write 7⟩,
       ⟨0, .release 0⟩, ⟨0, .spawn 1⟩,
       ⟨1, .acquire 0⟩, ⟨1, .read 7⟩,
       ⟨1, .release 0⟩, ⟨0, .join 1⟩]
    HB evs 1 5 ∧ ¬ dataRace evs 1 5 ∧
    HB evs 5 7 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (mutex_orders (m := 0) (i := 1) (r := 2) (q := 4) (j := 5) (a := ⟨0, .write 7⟩) (rel := ⟨0, .release 0⟩) (acq := ⟨1, .acquire 0⟩) (b := ⟨1, .read 7⟩)
      (by rfl) (by rfl) (by rfl) (by rfl)
      rfl rfl rfl rfl (by decide) (by decide)
      (by decide)).1
  · exact (mutex_orders (m := 0) (i := 1) (r := 2) (q := 4) (j := 5) (a := ⟨0, .write 7⟩) (rel := ⟨0, .release 0⟩) (acq := ⟨1, .acquire 0⟩) (b := ⟨1, .read 7⟩)
      (by rfl) (by rfl) (by rfl) (by rfl)
      rfl rfl rfl rfl (by decide) (by decide)
      (by decide)).2
  · exact HB.join (by rfl) (by rfl) rfl rfl
      (by decide)




end XPhageCore
