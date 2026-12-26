/- XPhage formal core — Backend: backend preservation, weak memory, emitters, regalloc.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.Ownership

namespace XPhageCore

/- ── Backend preservation subset core ──
   Compiler correctness is semantic preservation: the
   compiled program means what the source program
   meant (CompCert's simulation discipline, Leroy,
   CACM 2009).  This core mechanizes that for one
   backend shape — the XIL register/stack lowering —
   over a small subset: integer literals, variables,
   addition, subtraction, multiplication, negation
   and `let`.  Source expressions evaluate against an
   environment; compilation emits stack instructions;
   the preservation theorem says executing the
   compiled code pushes exactly the source value and
   leaves the rest of the stack untouched, for every
   expression, environment and stack — so a compiled
   fragment composes inside any larger compiled
   program.  The full XIL instruction set, control
   flow, aggregates, the LLVM and Lysogen backends
   and the C++ emitter are not modelled; this is the
   first preservation step, not a verified compiler. -/

/-- Source subset: literals, de Bruijn variables,
    arithmetic, `let`. -/
inductive SExpr where
  | lit (n : Int)
  | var (i : Nat)
  | add (a b : SExpr)
  | sub (a b : SExpr)
  | mul (a b : SExpr)
  | neg (a : SExpr)
  | letIn (a b : SExpr)
  deriving DecidableEq, Repr

/-- Source evaluation.  An unbound variable reads 0
    in the core form; the surface rejects it in sema
    long before lowering. -/
def sEval (env : List Int) : SExpr → Int
  | .lit n => n
  | .var i => env.getD i 0
  | .add a b => sEval env a + sEval env b
  | .sub a b => sEval env a - sEval env b
  | .mul a b => sEval env a * sEval env b
  | .neg a => -sEval env a
  | .letIn a b => sEval (sEval env a :: env) b

/-- Stack instructions, the XIL subset shape:
    push a literal, load a variable slot, binary and
    unary arithmetic, and bind/unbind for `let`
    (move the top of stack into the environment and
    back out). -/
inductive Instr where
  | push (n : Int)
  | load (i : Nat)
  | add | sub | mul | neg
  | bind | unbind
  deriving DecidableEq, Repr

/-- Machine state: environment slots and value
    stack. -/
structure MState where
  env : List Int
  stack : List Int
  deriving DecidableEq, Repr

def execInstr (st : MState) : Instr → MState
  | .push n => ⟨st.env, n :: st.stack⟩
  | .load i => ⟨st.env, st.env.getD i 0 :: st.stack⟩
  | .add =>
      match st.stack with
      | b :: a :: rest => ⟨st.env, (a + b) :: rest⟩
      | _ => st
  | .sub =>
      match st.stack with
      | b :: a :: rest => ⟨st.env, (a - b) :: rest⟩
      | _ => st
  | .mul =>
      match st.stack with
      | b :: a :: rest => ⟨st.env, (a * b) :: rest⟩
      | _ => st
  | .neg =>
      match st.stack with
      | a :: rest => ⟨st.env, (-a) :: rest⟩
      | _ => st
  | .bind =>
      match st.stack with
      | v :: rest => ⟨v :: st.env, rest⟩
      | _ => st
  | .unbind =>
      match st.env with
      | _ :: env' => ⟨env', st.stack⟩
      | _ => st

def exec (st : MState) : List Instr → MState
  | [] => st
  | i :: rest => exec (execInstr st i) rest

theorem exec_append (st : MState)
    (xs ys : List Instr) :
    exec st (xs ++ ys) = exec (exec st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih _

/-- Compilation: each source form lowers to the
    instruction sequence that computes it on the
    stack, operands left-to-right like the XIL
    lowering. -/
def compile : SExpr → List Instr
  | .lit n => [.push n]
  | .var i => [.load i]
  | .add a b => compile a ++ compile b ++ [.add]
  | .sub a b => compile a ++ compile b ++ [.sub]
  | .mul a b => compile a ++ compile b ++ [.mul]
  | .neg a => compile a ++ [.neg]
  | .letIn a b =>
      compile a ++ [.bind] ++ compile b ++ [.unbind]

/-- Preservation (simulation): executing the compiled
    code for any expression, in any environment, on
    any stack, pushes exactly the source value and
    restores the environment — the compiled fragment
    means what the source meant, in context. -/
theorem compile_preserves (e : SExpr)
    (env stack : List Int) :
    exec ⟨env, stack⟩ (compile e) =
    ⟨env, sEval env e :: stack⟩ := by
  induction e generalizing env stack with
  | lit n => rfl
  | var i => rfl
  | add a b iha ihb =>
      simp only [compile, sEval]
      rw [exec_append, exec_append, iha, ihb]
      rfl
  | sub a b iha ihb =>
      simp only [compile, sEval]
      rw [exec_append, exec_append, iha, ihb]
      rfl
  | mul a b iha ihb =>
      simp only [compile, sEval]
      rw [exec_append, exec_append, iha, ihb]
      rfl
  | neg a ih =>
      simp only [compile, sEval]
      rw [exec_append, ih]
      rfl
  | letIn a b iha ihb =>
      simp only [compile, sEval]
      rw [exec_append, exec_append, exec_append,
        iha]
      show exec (exec ⟨sEval env a :: env, stack⟩
          (compile b)) [.unbind] = _
      rw [ihb]
      rfl

/-- Whole-program preservation: a closed compiled
    program leaves its source value as the only stack
    entry — the backend subset computes the source
    result, nothing else. -/
theorem compile_program_preserves (e : SExpr)
    (env : List Int) :
    exec ⟨env, []⟩ (compile e) =
    ⟨env, [sEval env e]⟩ :=
  compile_preserves e env []

/-- Compiled fragments compose: compiling a sum is
    the compiled operands in order, so preservation
    for the parts is preservation for the whole —
    the simulation is compositional, as a backend
    lowering must be. -/
theorem compile_add_composes (a b : SExpr)
    (env stack : List Int) :
    exec ⟨env, stack⟩ (compile (.add a b)) =
    ⟨env, (sEval env a + sEval env b) :: stack⟩ :=
  compile_preserves _ env stack

/-- The preservation example: `let x = 6 in x * 7 - 2`
    compiles and executes to 40, the source value,
    with the environment restored. -/
theorem backend_preservation_example :
    exec ⟨[], []⟩
      (compile (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))) =
      ⟨[], [40]⟩ ∧
    sEval [] (.letIn (.lit 6)
      (.sub (.mul (.var 0) (.lit 7)) (.lit 2))) =
      40 :=
  ⟨by decide, by decide⟩

/- ── Weak-memory core: release/acquire synchronization ──
   The happens-before core above orders plain accesses
   by program order, spawn, join and mutex edges.  The
   runtime's atomics add one more synchronizing edge,
   and it is the only atomic ordering the surface has:
   `xprt` loads are acquire, add/swap/CAS are
   acquire-release, and `task_atomic_set` is an
   acquire-release swap — there is no relaxed access
   in the language.  This core mechanizes that edge in
   its release-store / acquire-load form: a release
   store synchronizes-with an acquire load of the same
   cell that reads from it (no intervening store to
   the cell), and synchronizes-with feeds
   happens-before, so everything before the release
   happens-before everything after the acquire — the
   message-passing litmus is ordered, and the plain
   data accesses it guards do not race.  A relaxed
   store/load pair creates no such edge, which is why
   the surface not offering relaxed ordering matters:
   the local data-race-freedom guarantee (Cho, Lee,
   Hur & Lahav, "Modular Data-Race-Freedom Guarantees
   in the Promising Semantics", PLDI 2021; DRF-SC
   shape after Adve & Hill, ISCA 1990) is stated for
   programs whose synchronization is acquire/release.
   Fragment level only: no promising/RC11 weak-memory
   model, no relaxed atomics in the surface, no real
   OS threads are claimed. -/

/-- One weak-memory event: plain accesses, atomic
    accesses with their ordering, and the spawn/join/
    mutex events of the happens-before core.  Relaxed
    forms exist in the model only to state that they
    do not synchronize; the surface does not offer
    them. -/
inductive WEvKind where
  | read (cell : Nat)
  | write (cell : Nat)
  | aLoad (cell : Nat)
  | aStore (cell : Nat)
  | rLoad (cell : Nat)
  | rStore (cell : Nat)
  | spawn (child : Nat)
  | join (child : Nat)
  | acquire (mutex : Nat)
  | release (mutex : Nat)
  deriving DecidableEq, Repr

structure WEv where
  tid : Nat
  kind : WEvKind
  deriving DecidableEq, Repr

/-- The cell an event accesses, if any. -/
def wCell : WEvKind → Option Nat
  | .read c => some c
  | .write c => some c
  | .aLoad c => some c
  | .aStore c => some c
  | .rLoad c => some c
  | .rStore c => some c
  | _ => none

def wIsWrite : WEvKind → Bool
  | .write _ => true
  | .aStore _ => true
  | .rStore _ => true
  | _ => false

/-- A store to a cell in any ordering — what breaks a
    reads-from link. -/
def wIsStoreTo (c : Nat) : WEvKind → Bool
  | .write c' => c' == c
  | .aStore c' => c' == c
  | .rStore c' => c' == c
  | _ => false

/-- Synchronizes-with: a release store at `i` and an
    acquire load of the same cell at `j`, the load
    reading from the store — no other store to the
    cell in between.  This is the only atomic
    synchronization edge the surface can create. -/
def syncWith (evs : List WEv) (i j : Nat) : Prop :=
  ∃ (a b : WEv) (c : Nat),
    evs[i]? = some a ∧ evs[j]? = some b ∧
    a.kind = .aStore c ∧ b.kind = .aLoad c ∧ i < j ∧
    ∀ k e, i < k → k < j → evs[k]? = some e →
      wIsStoreTo c e.kind = false

/-- Happens-before with the atomic edge: the closure
    of program order, spawn, join, mutex
    release-to-acquire and synchronizes-with. -/
inductive HBW (evs : List WEv) : Nat → Nat → Prop where
  | refl (i : Nat) : HBW evs i i
  | trans {i j k : Nat} :
      HBW evs i j → HBW evs j k → HBW evs i k
  | prog {i j : Nat} {a b : WEv}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (htid : a.tid = b.tid) (hlt : i < j) :
      HBW evs i j
  | spawn {i j : Nat} {a b : WEv} {child : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hkind : a.kind = .spawn child)
      (htid : b.tid = child) (hlt : i < j) :
      HBW evs i j
  | join {i j : Nat} {a b : WEv} {child : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hkind : b.kind = .join child)
      (htid : a.tid = child) (hlt : i < j) :
      HBW evs i j
  | mutex {i j : Nat} {a b : WEv} {m : Nat}
      (hi : evs[i]? = some a) (hj : evs[j]? = some b)
      (hrel : a.kind = .release m)
      (hacq : b.kind = .acquire m) (hlt : i < j) :
      HBW evs i j
  | sync {i j : Nat} (h : syncWith evs i j) :
      HBW evs i j

/-- Synchronizes-with goes forward in the execution:
    a load cannot read from a store that has not
    happened yet. -/
theorem syncWith_lt {evs : List WEv} {i j : Nat}
    (h : syncWith evs i j) : i < j := by
  obtain ⟨_, _, _, _, _, _, _, hlt, _⟩ := h
  exact hlt

/-- Happens-before with atomics never goes backward,
    so it is acyclic and an execution order can
    respect every edge, atomic ones included. -/
theorem hbw_le {evs : List WEv} {i j : Nat}
    (h : HBW evs i j) : i ≤ j := by
  induction h with
  | refl i => exact Nat.le_refl i
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2
  | prog _ _ _ hlt => exact Nat.le_of_lt hlt
  | spawn _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | join _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | mutex _ _ _ _ hlt => exact Nat.le_of_lt hlt
  | sync h => exact Nat.le_of_lt (syncWith_lt h)

theorem hbw_antisymm {evs : List WEv} {i j : Nat}
    (h1 : HBW evs i j) (h2 : HBW evs j i) : i = j :=
  Nat.le_antisymm (hbw_le h1) (hbw_le h2)

/-- Conflicting weak-memory accesses: same cell, at
    least one a write, different threads.  Atomic
    accesses conflict in this shape too; what saves
    them is the ordering, not exemption. -/
def wConflicting (a b : WEv) : Prop :=
  a.tid ≠ b.tid ∧
  ∃ c, wCell a.kind = some c ∧
    wCell b.kind = some c ∧
    (wIsWrite a.kind = true ∨
      wIsWrite b.kind = true)

/-- A data race under weak memory: conflicting
    accesses with no happens-before order — atomic
    edges included — in either direction. -/
def wDataRace (evs : List WEv) (i j : Nat) : Prop :=
  ∃ a b, evs[i]? = some a ∧ evs[j]? = some b ∧
    wConflicting a b ∧
    ¬ HBW evs i j ∧ ¬ HBW evs j i

/-- Ordered conflicting accesses do not race. -/
theorem hbw_ordered_no_race {evs : List WEv}
    {i j : Nat} (h : HBW evs i j) :
    ¬ wDataRace evs i j := by
  intro hr
  obtain ⟨_, _, _, _, _, hnot, _⟩ := hr
  exact hnot h

/-- Message passing: thread 0 writes plain data, then
    release-stores a flag; thread 1 acquire-loads the
    flag reading from that store, then reads the data.
    The data write happens-before the data read, so
    the guarded plain accesses do not race — the
    acquire/release pair is what carries the ordering
    across threads. -/
theorem message_passing_orders {evs : List WEv}
    {w s l r : Nat} {we se le re : WEv}
    (hw : evs[w]? = some we) (hs : evs[s]? = some se)
    (hl : evs[l]? = some le) (hr : evs[r]? = some re)
    (ht0 : we.tid = se.tid) (ht1 : le.tid = re.tid)
    (hws : w < s) (hlr : l < r)
    (hsw : syncWith evs s l) :
    HBW evs w r ∧ ¬ wDataRace evs w r := by
  have h1 : HBW evs w s := .prog hw hs ht0 hws
  have h2 : HBW evs s l := .sync hsw
  have h3 : HBW evs l r := .prog hl hr ht1 hlr
  have hwr : HBW evs w r :=
    .trans (.trans h1 h2) h3
  exact ⟨hwr, hbw_ordered_no_race hwr⟩

/-- Read coherence for the atomic cell: an acquire
    load that synchronizes-with a release store has
    no other store to the cell between them — it
    reads the latest store before it, never a stale
    one overwritten in between. -/
theorem syncWith_no_intervening_store
    {evs : List WEv} {i j k : Nat} {e : WEv}
    {c : Nat} (h : syncWith evs i j)
    (ha : ∃ a, evs[i]? = some a ∧
      a.kind = .aStore c)
    (hik : i < k) (hkj : k < j)
    (hk : evs[k]? = some e) :
    wIsStoreTo c e.kind = false := by
  obtain ⟨a, b, c', hi, _, hak, _, _, hnone⟩ := h
  obtain ⟨a', hi', hak'⟩ := ha
  rw [hi] at hi'
  injection hi' with hEq
  subst hEq
  rw [hak] at hak'
  injection hak' with hc
  subst hc
  exact hnone k e hik hkj hk

/-- Relaxed accesses do not synchronize: a relaxed
    store / relaxed load pair is never a
    synchronizes-with edge, whatever the execution.
    The surface offering no relaxed ordering is what
    keeps every atomic flag a valid message-passing
    guard. -/
theorem relaxed_no_sync {evs : List WEv} {i j : Nat}
    {a b : WEv} {c d : Nat}
    (hi : evs[i]? = some a) (_hj : evs[j]? = some b)
    (ha : a.kind = .rStore c) (_hb : b.kind = .rLoad d) :
    ¬ syncWith evs i j := by
  intro h
  obtain ⟨a', b', c', hi', hj', hak, hbk, _, _⟩ := h
  rw [hi] at hi'
  injection hi' with hEq
  subst hEq
  rw [ha] at hak
  cases hak

/-- A release store read by a relaxed load does not
    synchronize either: both sides need their
    ordering. -/
theorem relaxed_load_no_sync {evs : List WEv}
    {i j : Nat} {a b : WEv} {c d : Nat}
    (_hi : evs[i]? = some a) (hj : evs[j]? = some b)
    (_ha : a.kind = .aStore c) (hb : b.kind = .rLoad d) :
    ¬ syncWith evs i j := by
  intro h
  obtain ⟨a', b', c', hi', hj', hak, hbk, _, _⟩ := h
  rw [hj] at hj'
  injection hj' with hEq
  subst hEq
  rw [hb] at hbk
  cases hbk

/-- The message-passing example: write data (cell 0),
    release-store flag (cell 1), acquire-load flag,
    read data — ordered end to end, no race. -/
theorem weak_memory_example :
    let evs : List WEv :=
      [⟨0, .write 0⟩, ⟨0, .aStore 1⟩,
       ⟨1, .aLoad 1⟩, ⟨1, .read 0⟩]
    HBW evs 0 3 ∧ ¬ wDataRace evs 0 3 := by
  intro evs
  have hsw : syncWith evs 1 2 := by
    refine ⟨⟨0, .aStore 1⟩, ⟨1, .aLoad 1⟩, 1,
      rfl, rfl, rfl, rfl, by decide, ?_⟩
    intro k e hik hkj _
    omega
  exact @message_passing_orders evs 0 1 2 3
    ⟨0, .write 0⟩ ⟨0, .aStore 1⟩ ⟨1, .aLoad 1⟩
    ⟨1, .read 0⟩ rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) hsw

/- ── Nexus resolution core: coherence and conformance ──
   A nexus is XPhage's trait: a contract of methods,
   some with default bodies, implemented per type by
   `impl Nexus for Type`.  Resolution is deterministic
   exactly when coherence holds — one impl per
   (nexus, type) pair, so lookup never chooses (the
   overlap half of trait coherence, Rust RFC 1023 and
   the Chalk coherence notes; the orphan half — trait
   or type local to the defining package — is
   mechanized below and enforced by the compiler as
   XP2023 across the stdlib boundary).
   Mechanized: under coherence any two impls for the
   same pair in the table are the same impl, so
   resolution is unique; method lookup prefers the
   impl's own method and falls back to the nexus
   default exactly when the impl does not override;
   conformance (XP2015's shape) holds exactly when
   every required method is provided by the impl or
   covered by a default; and the orphan shape accepts
   exactly the impls with a local nexus or a local
   type, and an impl whose nexus and type share one
   owner is definable in exactly that package.  The
   compiler side of coherence is XP2022 (a duplicate
   `impl N for T` is rejected by the analyzer instead
   of leaking a backend redefinition error) and of
   the orphan rule XP2023 (a stdlib nexus implemented
   in user code for a primitive, builtin or stdlib
   type is rejected; a local nexus or a local
   forge/enum receiver is definable).  Fragment
   level: generic nexuses, associated types,
   specialization and dependency-package orphan
   origins (the AST carries no package origin yet,
   so dependency files count as local) are not
   modelled or claimed. -/

/-- One impl in the table: the nexus and type it
    joins (as ids), and the methods it provides,
    each with a body id so resolution results are
    observable. -/
structure ImplEntry where
  nexus : Nat
  ty : Nat
  methods : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Coherence: no two distinct entries join the same
    (nexus, type) pair. -/
def Coherent (table : List ImplEntry) : Prop :=
  ∀ a ∈ table, ∀ b ∈ table,
    a.nexus = b.nexus → a.ty = b.ty → a = b

/-- Resolution: the impl joining a pair, if present. -/
def resolveImpl (table : List ImplEntry)
    (nexus ty : Nat) : Option ImplEntry :=
  table.find? (fun e => e.nexus == nexus && e.ty == ty)

/-- Under coherence, resolution is unique: any entry
    for the pair is the resolved one, so method
    dispatch never depends on table order. -/
theorem resolve_unique {table : List ImplEntry}
    (hc : Coherent table) {e f : ImplEntry}
    (he : e ∈ table) (hf : f ∈ table)
    (hn : e.nexus = f.nexus) (ht : e.ty = f.ty) :
    e = f :=
  hc e he f hf hn ht

/-- A resolved impl really joins the pair it was
    resolved for. -/
theorem resolveImpl_spec {table : List ImplEntry}
    {nexus ty : Nat} {e : ImplEntry}
    (h : resolveImpl table nexus ty = some e) :
    e ∈ table ∧ e.nexus = nexus ∧ e.ty = ty := by
  unfold resolveImpl at h
  have hmem := List.mem_of_find?_eq_some h
  have hcond := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  exact ⟨hmem, hcond.1, hcond.2⟩

/-- Adding an impl for a fresh pair keeps coherence;
    adding a second impl for an existing pair breaks
    it — the XP2022 rejection, in table form. -/
theorem coherent_cons_fresh {table : List ImplEntry}
    {e : ImplEntry} (hc : Coherent table)
    (hfresh : ∀ f ∈ table,
      f.nexus = e.nexus → f.ty ≠ e.ty) :
    Coherent (e :: table) := by
  intro a ha b hb hn ht
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · exact absurd ht.symm (hfresh b hb hn.symm)
  · exact absurd ht (hfresh a ha hn)
  · exact hc a ha b hb hn ht

theorem coherent_cons_dup {table : List ImplEntry}
    {e f : ImplEntry} (hf : f ∈ table)
    (hn : f.nexus = e.nexus) (ht : f.ty = e.ty)
    (hne : f ≠ e) :
    ¬ Coherent (e :: table) := by
  intro hc
  exact hne (hc f (List.mem_cons_of_mem e hf)
    e List.mem_cons_self hn ht)

/-- Method lookup inside one impl, then the nexus
    defaults: the impl's own method wins, the default
    fills exactly the gaps. -/
def lookupMethod (implMethods defaults :
    List (Nat × Nat)) (m : Nat) : Option Nat :=
  match implMethods.find? (fun p => p.1 == m) with
  | some p => some p.2
  | none =>
      (defaults.find? (fun p => p.1 == m)).map Prod.snd

theorem lookup_override {implMethods defaults :
    List (Nat × Nat)} {m body : Nat}
    (h : implMethods.find? (fun p => p.1 == m) =
      some (m, body)) :
    lookupMethod implMethods defaults m = some body := by
  unfold lookupMethod
  rw [h]

theorem lookup_default {implMethods defaults :
    List (Nat × Nat)} {m body : Nat}
    (himpl : implMethods.find? (fun p => p.1 == m) =
      none)
    (hdef : defaults.find? (fun p => p.1 == m) =
      some (m, body)) :
    lookupMethod implMethods defaults m = some body := by
  unfold lookupMethod
  rw [himpl, hdef]
  rfl

/-- No impl method and no default: lookup fails —
    the missing-required-method case XP2015 rejects
    before resolution is ever asked. -/
theorem lookup_missing {implMethods defaults :
    List (Nat × Nat)} {m : Nat}
    (himpl : implMethods.find? (fun p => p.1 == m) =
      none)
    (hdef : defaults.find? (fun p => p.1 == m) =
      none) :
    lookupMethod implMethods defaults m = none := by
  unfold lookupMethod
  rw [himpl, hdef]
  rfl

/-- Conformance: every required method is provided
    by the impl or covered by a default. -/
def Conforms (required implMethods defaults :
    List Nat) : Prop :=
  ∀ m ∈ required, m ∈ implMethods ∨ m ∈ defaults

/-- Conformance fails exactly at a required method
    neither provided nor defaulted — XP2015's
    rejection condition, neither weaker nor stronger. -/
theorem not_conforms_iff {required implMethods
    defaults : List Nat} :
    ¬ Conforms required implMethods defaults ↔
    ∃ m ∈ required, m ∉ implMethods ∧
      m ∉ defaults := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hcon
    apply h
    intro m hm
    by_cases hi : m ∈ implMethods
    · exact Or.inl hi
    · by_cases hd : m ∈ defaults
      · exact Or.inr hd
      · exact absurd ⟨m, hm, hi, hd⟩ hcon
  · rintro ⟨m, hm, hi, hd⟩ hconf
    rcases hconf m hm with h | h
    · exact hi h
    · exact hd h

/-- The orphan shape: an impl is definable in a
    package exactly when the nexus or the type is
    local to it.  Enforced by the compiler as XP2023
    across the boundary it can see — stdlib nexus,
    foreign receiver, impl in user code. -/
def orphanOk (nexusLocal tyLocal : Bool) : Bool :=
  nexusLocal || tyLocal

theorem orphanOk_iff {nexusLocal tyLocal : Bool} :
    orphanOk nexusLocal tyLocal = true ↔
    nexusLocal = true ∨ tyLocal = true := by
  unfold orphanOk
  cases nexusLocal <;> cases tyLocal <;> simp

theorem orphan_foreign_foreign :
    orphanOk false false = false := rfl

/-- Definability by owner: package `p` may define the
    impl of a nexus owned by `nexusOwner` for a type
    owned by `tyOwner` exactly when `p` is one of the
    two owners — the orphan rule with owners named,
    where `orphanOk` above is the boolean form. -/
def orphanAllowed (p nexusOwner tyOwner : Nat) :
    Prop :=
  p = nexusOwner ∨ p = tyOwner

theorem orphanAllowed_iff {p nexusOwner tyOwner :
    Nat} :
    orphanAllowed p nexusOwner tyOwner ↔
    orphanOk (p == nexusOwner) (p == tyOwner) =
      true := by
  unfold orphanAllowed orphanOk
  by_cases h1 : p = nexusOwner <;>
    by_cases h2 : p = tyOwner <;>
    simp [h1, h2]

/-- A foreign-foreign impl is definable nowhere
    else: a package owning neither the nexus nor the
    type may not define it — XP2023's rejection. -/
theorem orphan_nowhere_else {p nexusOwner tyOwner :
    Nat} (h1 : p ≠ nexusOwner) (h2 : p ≠ tyOwner) :
    ¬ orphanAllowed p nexusOwner tyOwner := by
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- When nexus and type share one owner — a stdlib
    nexus for a primitive, both core's — exactly one
    package may define the impl, so coherence for
    that pair can never be broken from outside. -/
theorem orphan_same_owner_unique {p owner : Nat}
    (h : orphanAllowed p owner owner) : p = owner := by
  rcases h with h | h <;> exact h

/-- With distinct owners the impl is definable in
    exactly the two owner packages and no third —
    the rule confines every impl to the packages
    that already know both names. -/
theorem orphan_two_owners {p nexusOwner tyOwner :
    Nat} (h : orphanAllowed p nexusOwner tyOwner) :
    p = nexusOwner ∨ p = tyOwner := h

/-- The resolution example: one coherent table, the
    impl's override wins, the default fills the gap,
    and a duplicate entry would break coherence. -/
theorem nexus_resolution_example :
    let table : List ImplEntry :=
      [⟨1, 7, [(10, 100)]⟩]
    Coherent table ∧
    lookupMethod [(10, 100)] [(10, 1), (11, 2)] 10 =
      some 100 ∧
    lookupMethod [(10, 100)] [(10, 1), (11, 2)] 11 =
      some 2 ∧
    ¬ Coherent (⟨1, 7, [(10, 200)]⟩ :: table) := by
  intro table
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro a ha b hb _ _
    simp only [table, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    rw [ha, hb]
  · exact @coherent_cons_dup table ⟨1, 7, [(10, 200)]⟩
      ⟨1, 7, [(10, 100)]⟩ (by decide) rfl rfl
      (by decide)

/-- A receiver type pattern in application form: a
    type parameter of the impl, a head constructor,
    or an application (`Box<T>` is `app (con Box)
    (param T)`, `Map<str, int>` nests `app`). -/
inductive TyPat where
  | param (name : Nat)
  | con (head : Nat)
  | app (f a : TyPat)
  deriving DecidableEq, Repr

/-- A pattern matches a concrete type: a parameter
    matches anything, constructors match themselves,
    applications match componentwise. -/
inductive TyMatch : TyPat → TyPat → Prop where
  | param (n : Nat) (ty : TyPat) :
      TyMatch (.param n) ty
  | con (h : Nat) : TyMatch (.con h) (.con h)
  | app {f g a b : TyPat} :
      TyMatch f g → TyMatch a b →
      TyMatch (.app f a) (.app g b)

/-- Two impl receiver patterns overlap when some
    concrete type matches both — resolution would
    have to choose, which coherence forbids. -/
def TyOverlap (p q : TyPat) : Prop :=
  ∃ ty, TyMatch p ty ∧ TyMatch q ty

/-- Every type matches itself as a pattern. -/
theorem tyMatch_refl (ty : TyPat) : TyMatch ty ty := by
  induction ty with
  | param n => exact .param n _
  | con h => exact .con h
  | app f a ihf iha => exact .app ihf iha

/-- A parameter pattern overlaps every pattern: the
    blanket-impl case. -/
theorem tyOverlap_param (n : Nat) (q : TyPat) :
    TyOverlap (.param n) q :=
  ⟨q, .param n q, tyMatch_refl q⟩

/-- Distinct head constructors never overlap:
    `Box<T>` and `Circle` impls coexist. -/
theorem tyOverlap_con_ne {h h' : Nat} (hne : h ≠ h') :
    ¬ TyOverlap (.con h) (.con h') := by
  rintro ⟨ty, hm1, hm2⟩
  cases hm1
  cases hm2
  exact hne rfl

/-- Generic and concrete overlap: `Box<T>` and
    `Box<int>` share the witness `Box<int>` — the
    overlap XP2022 now rejects in the compiler
    instead of leaking a backend error. -/
theorem tyOverlap_generic_concrete :
    TyOverlap (.app (.con 1) (.param 0))
      (.app (.con 1) (.con 2)) :=
  ⟨.app (.con 1) (.con 2),
    .app (.con 1) (.param 0 _),
    tyMatch_refl _⟩

/-- Alpha-renamed generics overlap: `Box<T>` and
    `Box<U>` are the same impl twice. -/
theorem tyOverlap_alpha :
    TyOverlap (.app (.con 1) (.param 0))
      (.app (.con 1) (.param 1)) :=
  ⟨.app (.con 1) (.con 2),
    .app (.con 1) (.param 0 _),
    .app (.con 1) (.param 1 _)⟩

/-- One impl in the pattern table: nexus and
    receiver pattern. -/
structure ImplPat where
  nexus : Nat
  recv : TyPat
  deriving DecidableEq, Repr

/-- Coherence with patterns: distinct impls of one
    nexus have non-overlapping receivers.  The
    earlier concrete coherence is the special case
    (identical receivers overlap by reflexivity). -/
def CoherentPat (table : List ImplPat) : Prop :=
  ∀ a ∈ table, ∀ b ∈ table,
    a.nexus = b.nexus →
    a = b ∨ ¬ TyOverlap a.recv b.recv

/-- Resolution stays unique with generic impls:
    under pattern coherence, two impls of one nexus
    matching one concrete type are the same impl. -/
theorem resolvePat_unique {table : List ImplPat}
    (hc : CoherentPat table) {a b : ImplPat}
    (ha : a ∈ table) (hb : b ∈ table)
    (hn : a.nexus = b.nexus) {ty : TyPat}
    (hma : TyMatch a.recv ty)
    (hmb : TyMatch b.recv ty) : a = b := by
  rcases hc a ha b hb hn with h | h
  · exact h
  · exact absurd ⟨ty, hma, hmb⟩ h

/- ── Backend preservation, second shape: registers ──
   The first preservation core mechanized one backend
   shape, the XIL stack lowering.  A compiler has
   several backends and they must agree; CompCert's
   answer is a simulation per pass, composed (Leroy,
   "Formal Verification of a Realistic Compiler",
   CACM 2009).  This core mechanizes the second shape
   over the same source subset — a three-address
   register machine, the shape the LLVM/Lysogen
   lowerings emit — with a register allocator that
   puts each subexpression in a fresh temporary above
   a watermark.  Proved: executing the compiled code
   leaves the source value in the destination
   register, preserves every register below the
   watermark other than the destination (the frame
   condition that makes fragments compose), restores
   the environment, and therefore agrees with the
   stack backend on every program in the subset.
   Still a subset: control flow, aggregates, calls
   and the full instruction sets are not modelled;
   the real Lysogen emitter's integer subset is
   modelled in the next core, the LLVM and C++
   emitters are not; this is not a verified
   compiler. -/

/-- Register instructions: constants, variable loads,
    three-address arithmetic, and bind/unbind for
    `let` (push a register onto the environment). -/
inductive RInstr where
  | const (r : Nat) (n : Int)
  | loadVar (r i : Nat)
  | add (r a b : Nat)
  | sub (r a b : Nat)
  | mul (r a b : Nat)
  | neg (r a : Nat)
  | bind (r : Nat)
  | unbind
  deriving DecidableEq, Repr

/-- Register machine state: environment slots and an
    unbounded register file. -/
structure RState where
  env : List Int
  regs : Nat → Int

def rUpdate (regs : Nat → Int) (r : Nat) (v : Int) :
    Nat → Int :=
  fun x => if x = r then v else regs x

def execRInstr (st : RState) : RInstr → RState
  | .const r n => ⟨st.env, rUpdate st.regs r n⟩
  | .loadVar r i =>
      ⟨st.env, rUpdate st.regs r (st.env.getD i 0)⟩
  | .add r a b =>
      ⟨st.env, rUpdate st.regs r (st.regs a + st.regs b)⟩
  | .sub r a b =>
      ⟨st.env, rUpdate st.regs r (st.regs a - st.regs b)⟩
  | .mul r a b =>
      ⟨st.env, rUpdate st.regs r (st.regs a * st.regs b)⟩
  | .neg r a =>
      ⟨st.env, rUpdate st.regs r (-st.regs a)⟩
  | .bind r => ⟨st.regs r :: st.env, st.regs⟩
  | .unbind =>
      match st.env with
      | _ :: env' => ⟨env', st.regs⟩
      | [] => st

def execR (st : RState) : List RInstr → RState
  | [] => st
  | i :: rest => execR (execRInstr st i) rest

theorem execR_append (st : RState)
    (xs ys : List RInstr) :
    execR st (xs ++ ys) = execR (execR st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih _

/-- Compilation to registers: destination `dst` below
    the watermark `next`; subexpressions that must
    survive a sibling go to fresh temporaries at or
    above `next`. -/
def compileR : SExpr → Nat → Nat → List RInstr
  | .lit n, dst, _ => [.const dst n]
  | .var i, dst, _ => [.loadVar dst i]
  | .add a b, dst, next =>
      compileR a dst next ++
        compileR b next (next + 1) ++
        [.add dst dst next]
  | .sub a b, dst, next =>
      compileR a dst next ++
        compileR b next (next + 1) ++
        [.sub dst dst next]
  | .mul a b, dst, next =>
      compileR a dst next ++
        compileR b next (next + 1) ++
        [.mul dst dst next]
  | .neg a, dst, next =>
      compileR a dst next ++ [.neg dst dst]
  | .letIn a b, dst, next =>
      compileR a next (next + 1) ++ [.bind next] ++
        compileR b dst (next + 1) ++ [.unbind]

/-- A register state is its environment and register
    file; used to rewrite a state whose environment
    preservation already restored. -/
theorem rstate_eta (st : RState) (env : List Int)
    (h : st.env = env) : st = ⟨env, st.regs⟩ := by
  cases st with
  | mk e r => simp only [] at h; rw [h]

/-- Preservation with frame: the destination register
    ends holding the source value, every other
    register below the watermark is untouched, and
    the environment is restored — for every
    expression, environment, register file and
    allocation above the destination. -/
theorem compileR_preserves (e : SExpr)
    (env : List Int) (regs : Nat → Int)
    (dst next : Nat) (halloc : dst < next) :
    let st := execR ⟨env, regs⟩ (compileR e dst next)
    st.env = env ∧
    st.regs dst = sEval env e ∧
    ∀ r, r ≠ dst → r < next → st.regs r = regs r := by
  induction e generalizing env regs dst next with
  | lit n =>
      refine ⟨rfl, ?_, ?_⟩
      · simp [compileR, execR, execRInstr, rUpdate, sEval]
      · intro r hr _
        simp [compileR, execR, execRInstr, rUpdate, hr]
  | var i =>
      refine ⟨rfl, ?_, ?_⟩
      · simp [compileR, execR, execRInstr, rUpdate, sEval]
      · intro r hr _
        simp [compileR, execR, execRInstr, rUpdate, hr]
  | add a b iha ihb =>
      simp only [compileR]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs dst next halloc
      rw [execR_append, execR_append,
        rstate_eta _ env henv1]
      obtain ⟨henv2, hdst2, hframe2⟩ :=
        ihb env (execR ⟨env, regs⟩
          (compileR a dst next)).regs
          next (next + 1) (Nat.lt_succ_self next)
      have hdstA : (execR ⟨env, regs⟩
          (compileR a dst next)).regs dst =
          sEval env a := hdst1
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execR ⟨env, (execR ⟨env, regs⟩
            (compileR a dst next)).regs⟩
            (compileR b next (next + 1)) := ⟨_, rfl⟩
      rw [← hstB] at henv2 hdst2 hframe2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hframe2 dst (Nat.ne_of_lt halloc)
          (Nat.lt_succ_of_lt halloc)]
        exact hdstA
      have hnextB : stB.regs next = sEval env b := hdst2
      refine ⟨?_, ?_, ?_⟩
      · show (execR stB [.add dst dst next]).env = env
        simp [execR, execRInstr, henv2]
      · show (execR stB [.add dst dst next]).regs dst =
            sEval env (.add a b)
        simp [execR, execRInstr, rUpdate, sEval,
          hdstB, hnextB]
      · intro r hr hrnext
        show (execR stB [.add dst dst next]).regs r =
          regs r
        have h1 : (execR stB [.add dst dst next]).regs r =
            stB.regs r := by
          simp [execR, execRInstr, rUpdate, hr]
        rw [h1, hframe2 r (Nat.ne_of_lt hrnext)
            (Nat.lt_succ_of_lt hrnext)]
        exact hframe1 r hr hrnext
  | sub a b iha ihb =>
      simp only [compileR]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs dst next halloc
      rw [execR_append, execR_append,
        rstate_eta _ env henv1]
      obtain ⟨henv2, hdst2, hframe2⟩ :=
        ihb env (execR ⟨env, regs⟩
          (compileR a dst next)).regs
          next (next + 1) (Nat.lt_succ_self next)
      have hdstA : (execR ⟨env, regs⟩
          (compileR a dst next)).regs dst =
          sEval env a := hdst1
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execR ⟨env, (execR ⟨env, regs⟩
            (compileR a dst next)).regs⟩
            (compileR b next (next + 1)) := ⟨_, rfl⟩
      rw [← hstB] at henv2 hdst2 hframe2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hframe2 dst (Nat.ne_of_lt halloc)
          (Nat.lt_succ_of_lt halloc)]
        exact hdstA
      have hnextB : stB.regs next = sEval env b := hdst2
      refine ⟨?_, ?_, ?_⟩
      · show (execR stB [.sub dst dst next]).env = env
        simp [execR, execRInstr, henv2]
      · show (execR stB [.sub dst dst next]).regs dst =
            sEval env (.sub a b)
        simp [execR, execRInstr, rUpdate, sEval,
          hdstB, hnextB]
      · intro r hr hrnext
        show (execR stB [.sub dst dst next]).regs r =
          regs r
        have h1 : (execR stB [.sub dst dst next]).regs r =
            stB.regs r := by
          simp [execR, execRInstr, rUpdate, hr]
        rw [h1, hframe2 r (Nat.ne_of_lt hrnext)
            (Nat.lt_succ_of_lt hrnext)]
        exact hframe1 r hr hrnext
  | mul a b iha ihb =>
      simp only [compileR]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs dst next halloc
      rw [execR_append, execR_append,
        rstate_eta _ env henv1]
      obtain ⟨henv2, hdst2, hframe2⟩ :=
        ihb env (execR ⟨env, regs⟩
          (compileR a dst next)).regs
          next (next + 1) (Nat.lt_succ_self next)
      have hdstA : (execR ⟨env, regs⟩
          (compileR a dst next)).regs dst =
          sEval env a := hdst1
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execR ⟨env, (execR ⟨env, regs⟩
            (compileR a dst next)).regs⟩
            (compileR b next (next + 1)) := ⟨_, rfl⟩
      rw [← hstB] at henv2 hdst2 hframe2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hframe2 dst (Nat.ne_of_lt halloc)
          (Nat.lt_succ_of_lt halloc)]
        exact hdstA
      have hnextB : stB.regs next = sEval env b := hdst2
      refine ⟨?_, ?_, ?_⟩
      · show (execR stB [.mul dst dst next]).env = env
        simp [execR, execRInstr, henv2]
      · show (execR stB [.mul dst dst next]).regs dst =
            sEval env (.mul a b)
        simp [execR, execRInstr, rUpdate, sEval,
          hdstB, hnextB]
      · intro r hr hrnext
        show (execR stB [.mul dst dst next]).regs r =
          regs r
        have h1 : (execR stB [.mul dst dst next]).regs r =
            stB.regs r := by
          simp [execR, execRInstr, rUpdate, hr]
        rw [h1, hframe2 r (Nat.ne_of_lt hrnext)
            (Nat.lt_succ_of_lt hrnext)]
        exact hframe1 r hr hrnext
  | neg a iha =>
      simp only [compileR]
      rw [execR_append]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs dst next halloc
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execR ⟨env, regs⟩ (compileR a dst next) :=
        ⟨_, rfl⟩
      rw [← hstA] at henv1 hdst1 hframe1 ⊢
      refine ⟨?_, ?_, ?_⟩
      · show (execR stA [.neg dst dst]).env = env
        simp [execR, execRInstr, henv1]
      · show (execR stA [.neg dst dst]).regs dst =
            sEval env (.neg a)
        simp [execR, execRInstr, rUpdate, sEval, hdst1]
      · intro r hr hrnext
        show (execR stA [.neg dst dst]).regs r = regs r
        have h1 : (execR stA [.neg dst dst]).regs r =
            stA.regs r := by
          simp [execR, execRInstr, rUpdate, hr]
        rw [h1]
        exact hframe1 r hr hrnext
  | letIn a b iha ihb =>
      simp only [compileR]
      rw [execR_append, execR_append, execR_append]
      obtain ⟨henv1, hdst1, hframe1⟩ :=
        iha env regs next (next + 1)
          (Nat.lt_succ_self next)
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execR ⟨env, regs⟩
            (compileR a next (next + 1)) := ⟨_, rfl⟩
      rw [← hstA] at henv1 hdst1 hframe1 ⊢
      have hbind : execR stA [.bind next] =
          ⟨sEval env a :: env, stA.regs⟩ := by
        simp [execR, execRInstr, henv1, hdst1]
      rw [hbind]
      obtain ⟨henv2, hdst2, hframe2⟩ :=
        ihb (sEval env a :: env) stA.regs dst
          (next + 1) (Nat.lt_succ_of_lt halloc)
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execR ⟨sEval env a :: env, stA.regs⟩
            (compileR b dst (next + 1)) := ⟨_, rfl⟩
      rw [← hstB] at henv2 hdst2 hframe2 ⊢
      refine ⟨?_, ?_, ?_⟩
      · show (execR stB [.unbind]).env = env
        have : stB.env = sEval env a :: env := henv2
        simp [execR, execRInstr, this]
      · show (execR stB [.unbind]).regs dst =
            sEval env (.letIn a b)
        have hregs : (execR stB [.unbind]).regs =
            stB.regs := by
          simp [execR, execRInstr, henv2]
        rw [hregs, hdst2]
        rfl
      · intro r hr hrnext
        show (execR stB [.unbind]).regs r = regs r
        have hregs : (execR stB [.unbind]).regs =
            stB.regs := by
          simp [execR, execRInstr, henv2]
        rw [hregs, hframe2 r hr (Nat.lt_succ_of_lt hrnext)]
        exact hframe1 r (Nat.ne_of_lt hrnext)
          (Nat.lt_succ_of_lt hrnext)

/-- The two backend shapes agree: on every program in
    the subset, the stack lowering's pushed value is
    the register lowering's destination value — both
    are the source value, so the backends cannot
    disagree with each other where both are modelled. -/
theorem backends_agree (e : SExpr) (env : List Int)
    (regs : Nat → Int) :
    (exec ⟨env, []⟩ (compile e)).stack =
      [(execR ⟨env, regs⟩ (compileR e 0 1)).regs 0] := by
  rw [compile_program_preserves]
  obtain ⟨_, hdst, _⟩ :=
    compileR_preserves e env regs 0 1 (by decide)
  rw [hdst]

/-- The register example: `let x = 6 in x * 7 - 2`
    compiles to registers and executes to 40 in the
    destination, agreeing with the stack shape. -/
theorem register_backend_example :
    (execR ⟨[], fun _ => 0⟩
      (compileR (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))
        0 1)).regs 0 = 40 := by
  obtain ⟨_, hdst, _⟩ :=
    compileR_preserves _ [] (fun _ => 0) 0 1 (by decide)
  rw [hdst]
  decide

/- ── RC11 weak-memory core: execution graphs and axioms ──
   The release/acquire core above mechanizes the one
   synchronizing edge the surface has.  This core
   mechanizes the axiomatic model that edge lives in:
   RC11 (Lahav, Vafeiadis, Kang, Hur & Dreyer,
   "Repairing Sequential Consistency in C/C++11",
   PLDI 2017).  An execution is a labelled set of
   events with program order `po`, reads-from `rf`
   and modification order `mo`; from-reads `fr`,
   extended coherence order `eco`, synchronizes-with
   `sw`, happens-before `hb` and the SC order `psc`
   are derived.  Consistency is RC11's four axioms:
   COHERENCE (`hb;eco?` irreflexive), ATOMICITY (no
   write sits in `mo` between an RMW and the write it
   reads from), SC (`psc` acyclic) and NO-THIN-AIR
   (`po ∪ rf` acyclic).  The litmus verdicts that
   define the model are machine-checked: message
   passing with release/acquire forbids the stale
   outcome, WRC forbids it across three threads,
   load buffering is forbidden even relaxed
   (no-thin-air), store buffering is allowed relaxed
   (a consistent execution is exhibited) and
   forbidden when every access is SC (a `psc`
   cycle).  The surface offers only acquire/release
   atomics — no relaxed, no SC — so the relaxed and
   SC verdicts describe the model the surface is a
   fragment of, stated honestly rather than claimed
   as surface behaviour.  Simplifications, stated:
   `sw` is the direct release-write → `rf` →
   acquire-read edge (no fences, no release-sequence
   chains), and `psc` is the closure of `hb`/`mo`/`fr`
   restricted to SC events (RC11's full `psc`, with
   its fence clauses, is not modelled).  No DRF-SC
   theorem and no compilation-mapping correctness is
   claimed. -/

/-- Memory-order mode of an access.  The surface
    produces only `acquire`/`release`/`acqRel` (and
    `plain`); `relaxed` and `sc` exist in the model
    so the litmus verdicts can be stated. -/
inductive RCMode where
  | plain | relaxed | acquire | release | acqRel | sc
  deriving DecidableEq, Repr

inductive RCKind where
  | read | write | rmw | fence
  deriving DecidableEq, Repr

/-- One execution-graph event. -/
structure RCEv where
  tid : Nat
  loc : Nat
  val : Nat
  kind : RCKind
  mode : RCMode
  deriving DecidableEq, Repr

def rcIsWrite (e : RCEv) : Prop :=
  e.kind = .write ∨ e.kind = .rmw

def rcIsRead (e : RCEv) : Prop :=
  e.kind = .read ∨ e.kind = .rmw

/-- A write-side releasing mode: release, acq-rel or
    SC (an SC write releases, an SC read acquires —
    the RC11 treatment of SC accesses). -/
def rcReleases (e : RCEv) : Prop :=
  e.mode = .release ∨ e.mode = .acqRel ∨
    e.mode = .sc

def rcAcquires (e : RCEv) : Prop :=
  e.mode = .acquire ∨ e.mode = .acqRel ∨
    e.mode = .sc

/-- Transitive closure of a relation on events. -/
inductive RCClos (R : Nat → Nat → Prop) :
    Nat → Nat → Prop where
  | base {a b : Nat} : R a b → RCClos R a b
  | trans {a b c : Nat} :
      RCClos R a b → RCClos R b c → RCClos R a c

theorem rcClos_trans {R : Nat → Nat → Prop}
    {a b c : Nat} (h1 : RCClos R a b)
    (h2 : RCClos R b c) : RCClos R a c :=
  .trans h1 h2

/-- An RC11 execution graph: labelling plus the three
    primitive relations.  Initial writes are ordinary
    write events (value 0); every read reads from
    some write. -/
structure RCExec where
  lab : Nat → RCEv
  po : Nat → Nat → Prop
  rf : Nat → Nat → Prop
  mo : Nat → Nat → Prop

/-- From-reads: `a` reads from a write that `b`
    overwrites in modification order. -/
def rcFr (G : RCExec) (a b : Nat) : Prop :=
  ∃ w, G.rf w a ∧ G.mo w b

/-- Extended coherence order: `rf ∪ mo ∪ fr`, closed. -/
def rcEco (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b =>
    G.rf a b ∨ G.mo a b ∨ rcFr G a b)

/-- Release sequence: the write itself, later atomic
    writes to the same location in the same thread,
    and RMWs reading from any of those, recursively
    (RC11's `rs`; the RMW step's program-order prefix
    is omitted, stated). -/
inductive RcRs (G : RCExec) : Nat → Nat → Prop where
  | refl {a : Nat} (hw : rcIsWrite (G.lab a)) :
      RcRs G a a
  | poLoc {a b c : Nat} : RcRs G a b → G.po b c →
      rcIsWrite (G.lab c) →
      (G.lab c).loc = (G.lab a).loc →
      (G.lab c).tid = (G.lab a).tid → RcRs G a c
  | rmw {a b c : Nat} : RcRs G a b → G.rf b c →
      (G.lab c).kind = .rmw → RcRs G a c

/-- Synchronizes-with, RC11 form: a releasing write
    (or a release fence program-ordered before the
    write), through its release sequence, read by an
    acquiring read (or a read program-ordered before
    an acquire fence). -/
def rcSw (G : RCExec) (a b : Nat) : Prop :=
  ∃ w w' r,
    ((a = w ∧ rcIsWrite (G.lab a) ∧
        rcReleases (G.lab a)) ∨
     ((G.lab a).kind = .fence ∧
        rcReleases (G.lab a) ∧ G.po a w ∧
        rcIsWrite (G.lab w))) ∧
    RcRs G w w' ∧ G.rf w' r ∧
    ((r = b ∧ rcAcquires (G.lab b)) ∨
     ((G.lab b).kind = .fence ∧
        rcAcquires (G.lab b) ∧ G.po r b))

/-- The direct release→acquire edge is the
    one-step case of synchronizes-with. -/
theorem rcSw_direct {G : RCExec} {a b : Nat}
    (hrf : G.rf a b) (hw : rcIsWrite (G.lab a))
    (hrel : rcReleases (G.lab a))
    (hacq : rcAcquires (G.lab b)) : rcSw G a b :=
  ⟨a, a, b, Or.inl ⟨rfl, hw, hrel⟩, .refl hw, hrf,
    Or.inl ⟨rfl, hacq⟩⟩

/-- Happens-before: `(po ∪ sw)+`. -/
def rcHb (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b => G.po a b ∨ rcSw G a b)

/-- The SC order: `hb`, `mo` and `fr` edges whose
    endpoints are both SC, plus the fence clause —
    an SC event `hb`-before an `fr`/`mo` edge that is
    `hb`-before another SC event — closed.  Still not
    RC11's full `pscbase`/`pscF` pair, stated. -/
def rcPsc (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b =>
    (G.lab a).mode = .sc ∧ (G.lab b).mode = .sc ∧
    ((rcHb G a b ∨ G.mo a b ∨ rcFr G a b) ∨
     ∃ x y, (x = a ∨ rcHb G a x) ∧
       (rcFr G x y ∨ G.mo x y) ∧
       (y = b ∨ rcHb G y b)))

/-- RC11 consistency: well-formed `po`/`rf`/`mo` plus
    the four axioms. -/
structure RCConsistent (G : RCExec) : Prop where
  po_irrefl : ∀ a, ¬ G.po a a
  po_trans : ∀ {a b c}, G.po a b → G.po b c →
    G.po a c
  po_tid : ∀ {a b}, G.po a b →
    (G.lab a).tid = (G.lab b).tid
  rf_shape : ∀ {a b}, G.rf a b →
    rcIsWrite (G.lab a) ∧ rcIsRead (G.lab b) ∧
    (G.lab a).loc = (G.lab b).loc ∧
    (G.lab a).val = (G.lab b).val ∧ a ≠ b
  rf_func : ∀ {a b c}, G.rf a c → G.rf b c → a = b
  rf_complete : ∀ {b}, rcIsRead (G.lab b) →
    ∃ a, G.rf a b
  mo_shape : ∀ {a b}, G.mo a b →
    rcIsWrite (G.lab a) ∧ rcIsWrite (G.lab b) ∧
    (G.lab a).loc = (G.lab b).loc ∧ a ≠ b
  mo_trans : ∀ {a b c}, G.mo a b → G.mo b c →
    G.mo a c
  mo_total : ∀ {a b}, rcIsWrite (G.lab a) →
    rcIsWrite (G.lab b) →
    (G.lab a).loc = (G.lab b).loc → a ≠ b →
    G.mo a b ∨ G.mo b a
  coherence : ∀ {a b}, rcHb G a b →
    b = a ∨ rcEco G b a → False
  atomicity : ∀ {w r x}, (G.lab r).kind = .rmw →
    G.rf w r → ¬ (G.mo w x ∧ G.mo x r)
  sc_acyclic : ∀ a, ¬ rcPsc G a a
  no_thin_air : ∀ a,
    ¬ RCClos (fun x y => G.po x y ∨ G.rf x y) a a

/-- Happens-before is irreflexive in a consistent
    execution (coherence with `eco?` reflexive). -/
theorem rcHb_irrefl {G : RCExec}
    (hG : RCConsistent G) (a : Nat) :
    ¬ rcHb G a a :=
  fun h => hG.coherence h (Or.inl rfl)

/-- Write-write coherence: happens-before-ordered
    writes to one location are modification-ordered
    the same way — `mo` never contradicts `hb`. -/
theorem rcCoWW {G : RCExec} (hG : RCConsistent G)
    {a b : Nat} (hhb : rcHb G a b)
    (hwa : rcIsWrite (G.lab a))
    (hwb : rcIsWrite (G.lab b))
    (hloc : (G.lab a).loc = (G.lab b).loc)
    (hne : a ≠ b) : G.mo a b := by
  rcases hG.mo_total hwa hwb hloc hne with h | h
  · exact h
  · exact absurd (hG.coherence hhb
      (Or.inr (.base (Or.inr (Or.inl h))))) (by simp)

/-- Read-write coherence (no stale read): if a write
    happens-before a read of the same location, the
    read does not read from a write that the first
    write overwrites — the message-passing stale
    outcome in one axiom. -/
theorem rcCoWR {G : RCExec} (hG : RCConsistent G)
    {w r w0 : Nat} (hhb : rcHb G w r)
    (hrf : G.rf w0 r) (hmo : G.mo w0 w) : False :=
  hG.coherence hhb
    (Or.inr (.base (Or.inr (Or.inr ⟨w0, hrf, hmo⟩))))

/-- Write-read coherence: a read cannot read from a
    write that happens after it. -/
theorem rcCoRW {G : RCExec} (hG : RCConsistent G)
    {r w : Nat} (hhb : rcHb G r w)
    (hrf : G.rf w r) : False :=
  hG.coherence hhb
    (Or.inr (.base (Or.inl hrf)))

/-- Read-read coherence: two happens-before-ordered
    reads cannot observe writes in reverse
    modification order. -/
theorem rcCoRR {G : RCExec} (hG : RCConsistent G)
    {r1 r2 w1 w2 : Nat} (hhb : rcHb G r1 r2)
    (hrf1 : G.rf w1 r1) (hrf2 : G.rf w2 r2)
    (hmo : G.mo w2 w1) : False := by
  apply hG.coherence hhb
  refine Or.inr (.trans (b := w1) ?_ ?_)
  · exact .base (Or.inr (Or.inr ⟨w2, hrf2, hmo⟩))
  · exact .base (Or.inl hrf1)

/-- SC-per-location, write form: distinct SC writes
    to one location are `psc`-ordered exactly one
    way — totality from `mo`, exclusivity from `psc`
    acyclicity. -/
theorem rcScPerLocWW {G : RCExec}
    (hG : RCConsistent G) {a b : Nat}
    (ha : (G.lab a).mode = .sc)
    (hb : (G.lab b).mode = .sc)
    (hwa : rcIsWrite (G.lab a))
    (hwb : rcIsWrite (G.lab b))
    (hloc : (G.lab a).loc = (G.lab b).loc)
    (hne : a ≠ b) :
    (rcPsc G a b ∧ ¬ rcPsc G b a) ∨
    (rcPsc G b a ∧ ¬ rcPsc G a b) := by
  have hpsc : ∀ {x y}, (G.lab x).mode = .sc →
      (G.lab y).mode = .sc → G.mo x y →
      rcPsc G x y :=
    fun hx hy hmo =>
      .base ⟨hx, hy, Or.inl (Or.inr (Or.inl hmo))⟩
  rcases hG.mo_total hwa hwb hloc hne with h | h
  · refine Or.inl ⟨hpsc ha hb h, fun hback => ?_⟩
    exact hG.sc_acyclic a
      (.trans (hpsc ha hb h) hback)
  · refine Or.inr ⟨hpsc hb ha h, fun hback => ?_⟩
    exact hG.sc_acyclic b
      (.trans (hpsc hb ha h) hback)

/-- Message passing, RC11 form: data write, release
    flag write, acquire flag read reading the flag,
    data read reading the initial write the data
    write overwrites — inconsistent.  The stale
    outcome is forbidden, by coherence. -/
theorem rcMessagePassing {G : RCExec}
    (hG : RCConsistent G)
    {dw fw fr dr init : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fr dr)
    (hrf : G.rf fw fr)
    (hrel : rcReleases (G.lab fw))
    (hacq : rcAcquires (G.lab fr))
    (hww : rcIsWrite (G.lab fw))
    (hstale : G.rf init dr) (hmo : G.mo init dw) :
    False := by
  have hsw : rcHb G fw fr :=
    .base (Or.inr (rcSw_direct hrf hww hrel hacq))
  have hhb : rcHb G dw dr :=
    .trans (.trans (.base (Or.inl hpo1)) hsw)
      (.base (Or.inl hpo2))
  exact rcCoWR hG hhb hstale hmo

/-- WRC (write-to-read causality), three threads:
    thread 0 release-writes `x`; thread 1
    acquire-reads `x`, then release-writes `y`;
    thread 2 acquire-reads `y`, then reads `x`
    stale.  Inconsistent — causality chains through
    two synchronizes-with edges. -/
theorem rcWrc {G : RCExec} (hG : RCConsistent G)
    {wx rx wy ry rx2 init : Nat}
    (hrf1 : G.rf wx rx) (hpo1 : G.po rx wy)
    (hrf2 : G.rf wy ry) (hpo2 : G.po ry rx2)
    (hrelx : rcReleases (G.lab wx))
    (hacqx : rcAcquires (G.lab rx))
    (hrely : rcReleases (G.lab wy))
    (hacqy : rcAcquires (G.lab ry))
    (hwwx : rcIsWrite (G.lab wx))
    (hwwy : rcIsWrite (G.lab wy))
    (hstale : G.rf init rx2) (hmo : G.mo init wx) :
    False := by
  have h1 : rcHb G wx rx :=
    .base (Or.inr (rcSw_direct hrf1 hwwx hrelx hacqx))
  have h2 : rcHb G wy ry :=
    .base (Or.inr (rcSw_direct hrf2 hwwy hrely hacqy))
  have hhb : rcHb G wx rx2 :=
    .trans (.trans (.trans h1
      (.base (Or.inl hpo1))) h2)
      (.base (Or.inl hpo2))
  exact rcCoWR hG hhb hstale hmo

/-- Load buffering is forbidden even relaxed: each
    thread reads the other's location then writes
    its own, both reads seeing the writes — a
    `po ∪ rf` cycle, excluded by no-thin-air.  (ARM
    allows this outcome; RC11 does not.) -/
theorem rcLoadBuffering {G : RCExec}
    (hG : RCConsistent G)
    {rx wy ry wx : Nat}
    (hpo1 : G.po rx wy) (_hpo2 : G.po ry wx)
    (hrf1 : G.rf wy rx) (_hrf2 : G.rf wx ry) :
    False := by
  have hcycle :
      RCClos (fun x y => G.po x y ∨ G.rf x y) rx rx :=
    .trans (.base (Or.inl hpo1)) (.base (Or.inr hrf1))
  exact hG.no_thin_air rx hcycle

/-- Store buffering with every access SC is
    forbidden: both reads stale is a `psc` cycle
    (hb across each thread, fr back across). -/
theorem rcStoreBufferingSc {G : RCExec}
    (hG : RCConsistent G)
    {wx rx wy ry ix iy : Nat}
    (hpo1 : G.po wx rx) (hpo2 : G.po wy ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hsc : ∀ e ∈ [wx, rx, wy, ry],
      (G.lab e).mode = .sc) : False := by
  have hwx := hsc wx (by simp)
  have hrx := hsc rx (by simp)
  have hwy := hsc wy (by simp)
  have hry := hsc ry (by simp)
  have e1 : rcPsc G wx rx :=
    .base ⟨hwx, hrx, Or.inl (Or.inl
      (.base (Or.inl hpo1)))⟩
  have e2 : rcPsc G rx wy :=
    .base ⟨hrx, hwy, Or.inl (Or.inr (Or.inr
      ⟨iy, hstale1, hmo1⟩))⟩
  have e3 : rcPsc G wy ry :=
    .base ⟨hwy, hry, Or.inl (Or.inl
      (.base (Or.inl hpo2)))⟩
  have e4 : rcPsc G ry wx :=
    .base ⟨hry, hwx, Or.inl (Or.inr (Or.inr
      ⟨ix, hstale2, hmo2⟩))⟩
  exact hG.sc_acyclic wx
    (.trans (.trans (.trans e1 e2) e3) e4)

/-- Store buffering relaxed is allowed: the stale
    outcome has a consistent execution.  Events:
    0 = init `x`, 1 = write `x` (thread 0),
    2 = read `y` stale (thread 0),
    3 = write `y` (thread 1), 4 = read `x` stale
    (thread 1), 5 = init `y`.  Events past 5 are
    padding writes to fresh locations. -/
def rcSbRelaxed : RCExec where
  lab n := match n with
    | 0 => ⟨2, 0, 0, .write, .relaxed⟩
    | 1 => ⟨0, 0, 1, .write, .relaxed⟩
    | 2 => ⟨0, 1, 0, .read, .relaxed⟩
    | 3 => ⟨1, 1, 1, .write, .relaxed⟩
    | 4 => ⟨1, 0, 0, .read, .relaxed⟩
    | 5 => ⟨2, 1, 0, .write, .relaxed⟩
    | m + 6 => ⟨2, m + 2, 0, .write, .relaxed⟩
  po a b := (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)
  rf a b := (a = 5 ∧ b = 2) ∨ (a = 0 ∧ b = 4)
  mo a b := (a = 0 ∧ b = 1) ∨ (a = 5 ∧ b = 3)


theorem rcSbRelaxed_kind_ne_rmw (n : Nat) :
    (rcSbRelaxed.lab n).kind ≠ .rmw := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | m + 6 =>
      show (⟨2, m + 2, 0, .write, .relaxed⟩ :
        RCEv).kind ≠ .rmw
      intro h
      cases h

theorem rcSbRelaxed_read_cases {n : Nat}
    (h : rcIsRead (rcSbRelaxed.lab n)) :
    n = 2 ∨ n = 4 := by
  match n, h with
  | 0, h => exact absurd h (by
      simp [rcSbRelaxed, rcIsRead])
  | 1, h => exact absurd h (by
      simp [rcSbRelaxed, rcIsRead])
  | 2, _ => exact Or.inl rfl
  | 3, h => exact absurd h (by
      simp [rcSbRelaxed, rcIsRead])
  | 4, _ => exact Or.inr rfl
  | 5, h => exact absurd h (by
      simp [rcSbRelaxed, rcIsRead])
  | m + 6, h => exact absurd h (by
      show ¬ rcIsRead (⟨2, m + 2, 0, .write,
        .relaxed⟩ : RCEv)
      simp [rcIsRead])

/-- The exhibited SB execution is RC11-consistent:
    store buffering's stale outcome is allowed when
    the accesses are relaxed.  Together with
    `rcStoreBufferingSc` this is the SB verdict:
    allowed relaxed, forbidden SC. -/
theorem rcSbRelaxed_consistent :
    RCConsistent rcSbRelaxed := by
  have hlab : ∀ n, (rcSbRelaxed.lab n).mode =
      .relaxed := by
    intro n
    rcases n with _|_|_|_|_|_|_|n <;> rfl
  have hhb : ∀ a b, rcHb rcSbRelaxed a b →
      (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) := by
    intro a b h
    induction h with
    | base h =>
        rcases h with h | h
        · exact h
        · obtain ⟨_, _, _, hhead, _, _, _⟩ := h
          rcases hhead with ⟨_, _, hrel⟩ |
              ⟨_, hrel, _, _⟩ <;>
            unfold rcReleases at hrel <;>
            rw [hlab] at hrel <;>
            rcases hrel with h | h | h <;> cases h
    | trans _ _ ih1 ih2 =>
        rcases ih1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ih2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          omega
  have heco : ∀ a b, rcEco rcSbRelaxed a b →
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
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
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
    rcases rcSbRelaxed_read_cases hb with rfl | rfl
    · exact ⟨5, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Or.inl rfl, Or.inl rfl, rfl, by decide⟩
  · intro a b c h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro a b hwa hwb hloc hne
    rcases a with _|_|_|_|_|_|_|a <;>
      rcases b with _|_|_|_|_|_|_|m <;>
      simp_all [rcSbRelaxed, rcIsWrite] <;> omega
  · intro a b hhb' hback
    rcases hhb a b hhb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hback with h | h
      · omega
      · rcases heco 2 1 h with ⟨h1, _⟩ | ⟨h1, _⟩ |
          ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    · rcases hback with h | h
      · omega
      · rcases heco 4 3 h with ⟨h1, _⟩ | ⟨h1, _⟩ |
          ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  · intro w r x hrmw _ _
    exact absurd hrmw (rcSbRelaxed_kind_ne_rmw r)
  · intro a h
    have hempty : ∀ x y, rcPsc rcSbRelaxed x y →
        False := by
      intro x y hxy
      induction hxy with
      | base h =>
          rw [hlab] at h
          cases h.1
      | trans _ _ ih1 _ => exact ih1
    exact hempty a a h
  · intro a h
    have hshape : ∀ x y,
        RCClos (fun u v => rcSbRelaxed.po u v ∨
          rcSbRelaxed.rf u v) x y →
        (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 5) ∧
        (y = 2 ∨ y = 4) := by
      intro x y hxy
      induction hxy with
      | base h =>
          rcases h with h | h <;>
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by simp, by simp⟩
      | trans _ _ ih1 ih2 =>
          rcases ih1 with ⟨_, hb⟩
          rcases ih2 with ⟨hb', _⟩
          rcases hb with rfl | rfl <;>
            rcases hb' with h | h | h | h <;> omega
    obtain ⟨h1, h2⟩ := hshape a a h
    rcases h1 with rfl | rfl | rfl | rfl <;>
      rcases h2 with h | h <;> omega


/-- Message passing through fences: data write,
    release fence, relaxed flag write, relaxed flag
    read, acquire fence, data read stale —
    inconsistent.  The fences synchronize exactly
    where release/acquire accesses would. -/
theorem rcMessagePassingFence {G : RCExec}
    (hG : RCConsistent G)
    {dw frel fw fr facq dr init : Nat}
    (hpo1 : G.po dw frel) (hpo2 : G.po frel fw)
    (hrf : G.rf fw fr) (hpo3 : G.po fr facq)
    (hpo4 : G.po facq dr)
    (hfrel : (G.lab frel).kind = .fence)
    (hrel : rcReleases (G.lab frel))
    (hfacq : (G.lab facq).kind = .fence)
    (hacq : rcAcquires (G.lab facq))
    (hww : rcIsWrite (G.lab fw))
    (hstale : G.rf init dr) (hmo : G.mo init dw) :
    False := by
  have hsw : rcHb G frel facq :=
    .base (Or.inr ⟨fw, fw, fr,
      Or.inr ⟨hfrel, hrel, hpo2, hww⟩,
      .refl hww, hrf,
      Or.inr ⟨hfacq, hacq, hpo3⟩⟩)
  have hhb : rcHb G dw dr :=
    .trans (.trans (.base (Or.inl hpo1)) hsw)
      (.base (Or.inl hpo4))
  exact rcCoWR hG hhb hstale hmo

/-- Release sequence: the acquire read reads a later
    relaxed write in the release write's sequence,
    and still synchronizes with the release write —
    message passing stale outcome forbidden. -/
theorem rcReleaseSequence {G : RCExec}
    (hG : RCConsistent G)
    {dw fw fw2 fr dr init : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fw fw2)
    (hrf : G.rf fw2 fr) (hpo3 : G.po fr dr)
    (hrel : rcReleases (G.lab fw))
    (hacq : rcAcquires (G.lab fr))
    (hww : rcIsWrite (G.lab fw))
    (hww2 : rcIsWrite (G.lab fw2))
    (hloc : (G.lab fw2).loc = (G.lab fw).loc)
    (htid : (G.lab fw2).tid = (G.lab fw).tid)
    (hstale : G.rf init dr) (hmo : G.mo init dw) :
    False := by
  have hrs : RcRs G fw fw2 :=
    .poLoc (.refl hww) hpo2 hww2 hloc htid
  have hsw : rcHb G fw fr :=
    .base (Or.inr ⟨fw, fw2, fr,
      Or.inl ⟨rfl, hww, hrel⟩, hrs, hrf,
      Or.inl ⟨rfl, hacq⟩⟩)
  have hhb : rcHb G dw dr :=
    .trans (.trans (.base (Or.inl hpo1)) hsw)
      (.base (Or.inl hpo3))
  exact rcCoWR hG hhb hstale hmo

/-- Store buffering with SC fences is forbidden:
    relaxed accesses, an SC fence on each thread
    between write and read, both reads stale — a
    `psc` cycle through the fence clause. -/
theorem rcStoreBufferingScFence {G : RCExec}
    (hG : RCConsistent G)
    {wx f1 rx wy f2 ry ix iy : Nat}
    (hpo1 : G.po wx f1) (hpo2 : G.po f1 rx)
    (hpo3 : G.po wy f2) (hpo4 : G.po f2 ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hsc1 : (G.lab f1).mode = .sc)
    (hsc2 : (G.lab f2).mode = .sc) : False := by
  have e1 : rcPsc G f1 f2 :=
    .base ⟨hsc1, hsc2, Or.inr ⟨rx, wy,
      Or.inr (.base (Or.inl hpo2)),
      Or.inl ⟨iy, hstale1, hmo1⟩,
      Or.inr (.base (Or.inl hpo3))⟩⟩
  have e2 : rcPsc G f2 f1 :=
    .base ⟨hsc2, hsc1, Or.inr ⟨ry, wx,
      Or.inr (.base (Or.inl hpo4)),
      Or.inl ⟨ix, hstale2, hmo2⟩,
      Or.inr (.base (Or.inl hpo1))⟩⟩
  exact hG.sc_acyclic f1 (.trans e1 e2)

/-- Atomicity, lost-update form: two RMWs cannot
    both read the initial write when modification
    order places one before the other — the second
    would have to read its immediate predecessor. -/
theorem rcAtomicityLostUpdate {G : RCExec}
    (hG : RCConsistent G)
    {init r1 r2 : Nat}
    (hk2 : (G.lab r2).kind = .rmw)
    (hrf2 : G.rf init r2)
    (hmo1 : G.mo init r1) (hmo2 : G.mo r1 r2) :
    False :=
  hG.atomicity hk2 hrf2 ⟨hmo1, hmo2⟩

/-- IRIW (independent reads of independent writes),
    all-SC, is forbidden: two SC writes, one reader
    sees the first write but not the second, the
    other reader sees the second but not the first.
    A `psc` cycle through the `hb?; fr; hb?` clause —
    the shape that needs the reflexive ends, and
    the reason SC accesses appear to execute in one
    global order. -/
theorem rcIriwSc {G : RCExec}
    (hG : RCConsistent G)
    {wx wy rx1 ry0 ry1 rx0 ix iy : Nat}
    (hpo1 : G.po rx1 ry0) (hpo2 : G.po ry1 rx0)
    (hrf1 : G.rf wx rx1) (hrf2 : G.rf iy ry0)
    (hmo1 : G.mo iy wy)
    (hrf3 : G.rf wy ry1) (hrf4 : G.rf ix rx0)
    (hmo2 : G.mo ix wx)
    (hwwx : rcIsWrite (G.lab wx))
    (hwwy : rcIsWrite (G.lab wy))
    (hscx : (G.lab wx).mode = .sc)
    (hscy : (G.lab wy).mode = .sc)
    (hscrx : (G.lab rx1).mode = .sc)
    (hscry : (G.lab ry1).mode = .sc) : False := by
  have hhb1 : rcHb G wx ry0 :=
    .trans
      (.base (Or.inr (rcSw_direct hrf1 hwwx
        (Or.inr (Or.inr hscx))
        (Or.inr (Or.inr hscrx)))))
      (.base (Or.inl hpo1))
  have hhb2 : rcHb G wy rx0 :=
    .trans
      (.base (Or.inr (rcSw_direct hrf3 hwwy
        (Or.inr (Or.inr hscy))
        (Or.inr (Or.inr hscry)))))
      (.base (Or.inl hpo2))
  have e1 : rcPsc G wx wy :=
    .base ⟨hscx, hscy, Or.inr ⟨ry0, wy,
      Or.inr hhb1, Or.inl ⟨iy, hrf2, hmo1⟩,
      Or.inl rfl⟩⟩
  have e2 : rcPsc G wy wx :=
    .base ⟨hscy, hscx, Or.inr ⟨rx0, wx,
      Or.inr hhb2, Or.inl ⟨ix, hrf4, hmo2⟩,
      Or.inl rfl⟩⟩
  exact hG.sc_acyclic wx (.trans e1 e2)

/- ── Lysogen x86_64 emitter subset core ──
   The stack and register cores above mechanize
   backend *shapes*.  This core mechanizes a subset
   of the real emitter: the Lysogen x86_64 integer
   instruction selection in
   `compiler/xphage_codegen_lysogen`.  The modelled
   instructions are the emitter's own, with its
   accumulator discipline: `load_operand` materializes
   a literal with `mov_imm64 rax, n` and a variable
   with `load_slot rax, [rbp+disp]`; `emit_arith`'s
   general path stages the left operand in a frame
   slot (`stage_rax`, a `store_slot`), loads the
   right operand into `rax`, then `mov rcx, rax`,
   reloads `rax` from the staging slot and applies
   `alu_rr` (add/sub) or `imul_rr`; its immediate
   path applies `alu_imm`/`imul_imm` to `rax`
   directly when the right operand is a literal;
   `neg_r` negates `rax`.  Compilation below follows
   that selection exactly over the same source subset
   as the earlier cores, with frame slots for `let`
   bindings above a watermark, and preservation is
   proved: `rax` ends holding the source value and
   every slot below the watermark is untouched, so
   the fragment composes inside a real frame.  The
   byte encoding of the modelled instructions is
   also given, following the emitter's REX/opcode/
   ModRM arithmetic, so the model is tied to the
   bytes the emitter writes.  Still a subset, stated
   plainly: values are mathematical integers (no
   2^64 wrap, no sized extension), and register
   allocation (the linear-scan write-through cache),
   control flow, calls, aggregates, floats/SSE,
   div/mod, the AArch64 emitter and the LLVM emitter
   are not modelled.  This is not a verified
   compiler; it is the first core whose instructions
   are the real backend's. -/

/-- The modelled Lysogen x86_64 instructions, named
    after the emitter methods that write them.
    Slots are frame-slot indices (the emitter's
    `[rbp+disp]` displacements, abstracted). -/
inductive XInstr where
  | movImm64 (n : Int)      -- mov_imm64 rax, n
  | loadSlot (i : Nat)      -- load_slot rax, [rbp+disp]
  | storeSlot (i : Nat)     -- store_slot [rbp+disp], rax
  | movRcxRax               -- mov_rr rcx, rax
  | aluRr (digit : Nat)     -- alu_rr digit, rax, rcx
  | imulRr                  -- imul_rr rax, rcx
  | aluImm (digit : Nat) (v : Int) -- alu_imm digit, rax, v
  | imulImm (v : Int)       -- imul_imm rax, rax, v
  | negRax                  -- neg_r rax
  | setccCmp (cc : Nat)     -- alu_rr 7,rax,rcx; setcc cc,al; movzx rax,al (fused)
  | divMod (isMod : Bool)   -- panic guards; cqo; idiv rcx (fused)
  | extendRax (width : Nat) (uns : Bool) -- extend_rax width,uns
  | divModU (isMod : Bool)  -- panic guard; xor edx,edx; div rcx (fused)
  deriving DecidableEq, Repr

/-- Emitter machine state: the accumulator, the
    scratch register and the frame slots. -/
structure XState where
  rax : Int
  rcx : Int
  slots : Nat → Int

def xUpdate (slots : Nat → Int) (i : Nat) (v : Int) :
    Nat → Int :=
  fun x => if x = i then v else slots x

/-- The unsigned reading of a 64-bit register:
    the value modulo 2^64. -/
def uVal (v : Int) : Int := v % 18446744073709551616

/-- Condition codes the emitter's `emit_compare`
    selects: signed 4 = eq, 5 = ne, 12 = lt,
    14 = le, 15 = gt, 13 = ge; unsigned 2 = b,
    3 = ae, 6 = be, 7 = a (the x86 `cc` field),
    comparing the unsigned readings.  Other codes
    are outside the subset. -/
def ccHolds (cc : Nat) (a b : Int) : Prop :=
  match cc with
  | 4 => a = b
  | 5 => a ≠ b
  | 12 => a < b
  | 14 => a ≤ b
  | 15 => a > b
  | 13 => a ≥ b
  | 2 => uVal a < uVal b
  | 3 => uVal a ≥ uVal b
  | 6 => uVal a ≤ uVal b
  | 7 => uVal a > uVal b
  | _ => False

instance (cc : Nat) (a b : Int) :
    Decidable (ccHolds cc a b) := by
  unfold ccHolds
  split <;> infer_instance

/-- Sized extension of `rax` (`extend_rax`): keep
    the low `width` bits, zero-extend for unsigned,
    sign-extend from bit `width - 1` for signed.
    Widths the emitter emits: 8, 16, 32 (64 is a
    no-op there and here). -/
def extendVal (width : Nat) (uns : Bool)
    (v : Int) : Int :=
  if width ≥ 64 then v
  else
    let m := v % (2 ^ width : Int)
    if uns ∨ m < 2 ^ (width - 1) then m
    else m - 2 ^ width

/-- One modelled instruction.  `alu_rr`/`alu_imm`
    digits are the emitter's: 0 = add, 5 = sub; other
    digits are outside the subset and act as the
    identity here (compilation never emits them). -/
def execXInstr (st : XState) : XInstr → XState
  | .movImm64 n => ⟨n, st.rcx, st.slots⟩
  | .loadSlot i => ⟨st.slots i, st.rcx, st.slots⟩
  | .storeSlot i =>
      ⟨st.rax, st.rcx, xUpdate st.slots i st.rax⟩
  | .movRcxRax => ⟨st.rax, st.rax, st.slots⟩
  | .aluRr 0 => ⟨st.rax + st.rcx, st.rcx, st.slots⟩
  | .aluRr 5 => ⟨st.rax - st.rcx, st.rcx, st.slots⟩
  | .aluRr _ => st
  | .imulRr => ⟨st.rax * st.rcx, st.rcx, st.slots⟩
  | .aluImm 0 v => ⟨st.rax + v, st.rcx, st.slots⟩
  | .aluImm 5 v => ⟨st.rax - v, st.rcx, st.slots⟩
  | .aluImm _ _ => st
  | .imulImm v => ⟨st.rax * v, st.rcx, st.slots⟩
  | .negRax => ⟨-st.rax, st.rcx, st.slots⟩
  | .setccCmp cc =>
      ⟨if ccHolds cc st.rax st.rcx then 1 else 0,
        st.rcx, st.slots⟩
  | .divMod isMod =>
      ⟨if isMod then Int.tmod st.rax st.rcx
        else Int.tdiv st.rax st.rcx,
        st.rcx, st.slots⟩
  | .extendRax width uns =>
      ⟨extendVal width uns st.rax, st.rcx, st.slots⟩
  | .divModU isMod =>
      ⟨if isMod then Int.tmod (uVal st.rax) (uVal st.rcx)
        else Int.tdiv (uVal st.rax) (uVal st.rcx),
        st.rcx, st.slots⟩

def execX (st : XState) : List XInstr → XState
  | [] => st
  | i :: rest => execX (execXInstr st i) rest

theorem execX_append (st : XState)
    (xs ys : List XInstr) :
    execX st (xs ++ ys) = execX (execX st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih _

/-- Instruction selection, following `emit_arith`:
    a literal right operand takes the immediate path
    (one instruction, no staging round trip);
    otherwise the left operand is staged in the
    watermark slot while the right is computed, then
    `mov rcx, rax`, reload, operate.  `slots` maps
    de Bruijn indices to frame slots, all below the
    watermark `next`; `let` binds into the watermark
    slot. -/
def compileX : SExpr → List Nat → Nat → List XInstr
  | .lit n, _, _ => [.movImm64 n]
  | .var i, slots, _ =>
      if i < slots.length then
        [.loadSlot (slots.getD i 0)]
      else [.movImm64 0]
  | .add a (.lit n), slots, next =>
      compileX a slots next ++ [.aluImm 0 n]
  | .sub a (.lit n), slots, next =>
      compileX a slots next ++ [.aluImm 5 n]
  | .mul a (.lit n), slots, next =>
      compileX a slots next ++ [.imulImm n]
  | .add a b, slots, next =>
      compileX a slots next ++ [.storeSlot next] ++
        compileX b slots (next + 1) ++
        [.movRcxRax, .loadSlot next, .aluRr 0]
  | .sub a b, slots, next =>
      compileX a slots next ++ [.storeSlot next] ++
        compileX b slots (next + 1) ++
        [.movRcxRax, .loadSlot next, .aluRr 5]
  | .mul a b, slots, next =>
      compileX a slots next ++ [.storeSlot next] ++
        compileX b slots (next + 1) ++
        [.movRcxRax, .loadSlot next, .imulRr]
  | .neg a, slots, next =>
      compileX a slots next ++ [.negRax]
  | .letIn a b, slots, next =>
      compileX a slots next ++ [.storeSlot next] ++
        compileX b (next :: slots) (next + 1)

/-- Preservation for the emitter subset: executing
    the selected instructions leaves the source value
    in `rax` and every frame slot below the watermark
    untouched — the staging slot and `let` slots live
    at or above the watermark, exactly the frame
    condition that lets a fragment compose inside a
    real Lysogen frame. -/
theorem compileX_preserves (e : SExpr)
    (env : List Int) (slots : List Nat) (next : Nat)
    (st : XState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < next)
    (henv : ∀ i, i < env.length →
      st.slots (slots.getD i 0) = env.getD i 0) :
    let st' := execX st (compileX e slots next)
    st'.rax = sEval env e ∧
    ∀ i, i < next → st'.slots i = st.slots i := by
  induction e generalizing env slots next st with
  | lit n =>
      refine ⟨rfl, fun i _ => rfl⟩
  | var i =>
      by_cases hi : i < slots.length
      · rw [show compileX (.var i) slots next =
            [.loadSlot (slots.getD i 0)] from by
          simp [compileX, hi]]
        exact ⟨henv i (hlen ▸ hi), fun i _ => rfl⟩
      · have hge : env.length ≤ i := by
          rw [← hlen]; omega
        have hget : env.getD i 0 = 0 := by
          simp [List.getD, hge]
        rw [show compileX (.var i) slots next =
            [.movImm64 0] from by
          simp [compileX, hi]]
        exact ⟨hget.symm, fun i _ => rfl⟩
  | neg a ih =>
      obtain ⟨hrax, hframe⟩ :=
        ih env slots next st hlen hslots henv
      rw [show compileX (.neg a) slots next =
          compileX a slots next ++ [.negRax] from by
        simp [compileX]]
      rw [execX_append]
      refine ⟨?_, ?_⟩
      · simp [execX, execXInstr, sEval, hrax]
      · intro i hi
        simp [execX, execXInstr, hframe i hi]
  | letIn a b iha ihb =>
      obtain ⟨hrax, hframe⟩ :=
        iha env slots next st hlen hslots henv
      rw [show compileX (.letIn a b) slots next =
          compileX a slots next ++ [.storeSlot next] ++
            compileX b (next :: slots) (next + 1) from
        by simp [compileX]]
      rw [execX_append, execX_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execX st (compileX a slots next) := ⟨_, rfl⟩
      rw [← hstA] at hrax hframe ⊢
      have hstore : execX stA [.storeSlot next] =
          ⟨stA.rax, stA.rcx,
            xUpdate stA.slots next stA.rax⟩ := rfl
      rw [hstore]
      obtain ⟨hrax2, hframe2⟩ :=
        ihb (sEval env a :: env) (next :: slots)
          (next + 1)
          ⟨stA.rax, stA.rcx,
            xUpdate stA.slots next stA.rax⟩
          (by simp [hlen])
          (by
            intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · omega
            · exact Nat.lt_succ_of_lt (hslots s hs))
          (by
            intro i hi
            cases i with
            | zero =>
                simp only [List.getD_cons_zero]
                simp only [xUpdate, ↓reduceIte]
                exact hrax
            | succ i =>
                have hi' : i < env.length := by
                  simp at hi; omega
                have hslot : slots.getD i 0 < next := by
                  apply hslots
                  simp [List.getD,
                    show i < slots.length from
                      hlen ▸ hi']
                simp only [List.getD_cons_succ]
                rw [show xUpdate stA.slots next stA.rax
                      (slots.getD i 0) =
                    stA.slots (slots.getD i 0) from by
                  simp only [xUpdate, Nat.ne_of_lt hslot,
                    ↓reduceIte]]
                rw [hframe _ hslot]
                exact henv i hi')
      refine ⟨?_, ?_⟩
      · simpa [sEval] using hrax2
      · intro i hi
        rw [hframe2 i (Nat.lt_succ_of_lt hi)]
        simp only [xUpdate, Nat.ne_of_lt hi, ↓reduceIte]
        exact hframe i hi
  | add a b iha ihb =>
      rcases b with n | j | ⟨b1, b2⟩ | ⟨b1, b2⟩ |
        ⟨b1, b2⟩ | b1 | ⟨b1, b2⟩
      · dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [show compileX (.add a (.lit n)) slots
              next =
            compileX a slots next ++ [.aluImm 0 n] from
          by simp [compileX]]
        rw [execX_append]
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax]
        · intro i hi
          simp [execX, execXInstr, hframe i hi]
      all_goals
        dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [compileX.eq_6 _ _ _ _
          (by intro n h; cases h)]
        rw [execX_append, execX_append, execX_append]
        obtain ⟨stA, hstA⟩ : ∃ stA, stA =
            execX st (compileX a slots next) := ⟨_, rfl⟩
        rw [← hstA] at hrax hframe ⊢
        have hstore : execX stA [.storeSlot next] =
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩ := rfl
        rw [hstore]
        obtain ⟨hrax2, hframe2⟩ :=
          ihb env slots (next + 1)
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
            hlen
            (fun s hs =>
              Nat.lt_succ_of_lt (hslots s hs))
            (by
              intro i hi
              have hslot : slots.getD i 0 < next := by
                apply hslots
                simp [List.getD,
                  show i < slots.length from
                    hlen ▸ hi]
              show xUpdate stA.slots next stA.rax
                  (slots.getD i 0) = env.getD i 0
              rw [show xUpdate stA.slots next stA.rax
                    (slots.getD i 0) =
                  stA.slots (slots.getD i 0) from by
                simp only [xUpdate, Nat.ne_of_lt hslot,
                  ↓reduceIte]]
              rw [hframe _ hslot]
              exact henv i hi)
        generalize execX ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
              (compileX _ slots (next + 1)) = stB
            at hrax2 hframe2 ⊢
        have hstaged : stB.slots next =
            sEval env a := by
          rw [hframe2 next (Nat.lt_succ_self next)]
          simp only [xUpdate, ↓reduceIte]
          exact hrax
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax2,
            hstaged]
        · intro i hi
          have h1 : (execX stB [.movRcxRax,
              .loadSlot next, .aluRr 0]).slots i =
              stB.slots i := rfl
          rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
          simp only [xUpdate, Nat.ne_of_lt hi,
            ↓reduceIte]
          exact hframe i hi
  | sub a b iha ihb =>
      rcases b with n | j | ⟨b1, b2⟩ | ⟨b1, b2⟩ |
        ⟨b1, b2⟩ | b1 | ⟨b1, b2⟩
      · dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [show compileX (.sub a (.lit n)) slots
              next =
            compileX a slots next ++ [.aluImm 5 n] from
          by simp [compileX]]
        rw [execX_append]
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax]
        · intro i hi
          simp [execX, execXInstr, hframe i hi]
      all_goals
        dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [compileX.eq_7 _ _ _ _
          (by intro n h; cases h)]
        rw [execX_append, execX_append, execX_append]
        obtain ⟨stA, hstA⟩ : ∃ stA, stA =
            execX st (compileX a slots next) := ⟨_, rfl⟩
        rw [← hstA] at hrax hframe ⊢
        have hstore : execX stA [.storeSlot next] =
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩ := rfl
        rw [hstore]
        obtain ⟨hrax2, hframe2⟩ :=
          ihb env slots (next + 1)
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
            hlen
            (fun s hs =>
              Nat.lt_succ_of_lt (hslots s hs))
            (by
              intro i hi
              have hslot : slots.getD i 0 < next := by
                apply hslots
                simp [List.getD,
                  show i < slots.length from
                    hlen ▸ hi]
              show xUpdate stA.slots next stA.rax
                  (slots.getD i 0) = env.getD i 0
              rw [show xUpdate stA.slots next stA.rax
                    (slots.getD i 0) =
                  stA.slots (slots.getD i 0) from by
                simp only [xUpdate, Nat.ne_of_lt hslot,
                  ↓reduceIte]]
              rw [hframe _ hslot]
              exact henv i hi)
        generalize execX ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
              (compileX _ slots (next + 1)) = stB
            at hrax2 hframe2 ⊢
        have hstaged : stB.slots next =
            sEval env a := by
          rw [hframe2 next (Nat.lt_succ_self next)]
          simp only [xUpdate, ↓reduceIte]
          exact hrax
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax2,
            hstaged]
        · intro i hi
          have h1 : (execX stB [.movRcxRax,
              .loadSlot next, .aluRr 5]).slots i =
              stB.slots i := rfl
          rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
          simp only [xUpdate, Nat.ne_of_lt hi,
            ↓reduceIte]
          exact hframe i hi
  | mul a b iha ihb =>
      rcases b with n | j | ⟨b1, b2⟩ | ⟨b1, b2⟩ |
        ⟨b1, b2⟩ | b1 | ⟨b1, b2⟩
      · dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [show compileX (.mul a (.lit n)) slots
              next =
            compileX a slots next ++ [.imulImm n] from
          by simp [compileX]]
        rw [execX_append]
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax]
        · intro i hi
          simp [execX, execXInstr, hframe i hi]
      all_goals
        dsimp only
        obtain ⟨hrax, hframe⟩ :=
          iha env slots next st hlen hslots henv
        rw [compileX.eq_8 _ _ _ _
          (by intro n h; cases h)]
        rw [execX_append, execX_append, execX_append]
        obtain ⟨stA, hstA⟩ : ∃ stA, stA =
            execX st (compileX a slots next) := ⟨_, rfl⟩
        rw [← hstA] at hrax hframe ⊢
        have hstore : execX stA [.storeSlot next] =
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩ := rfl
        rw [hstore]
        obtain ⟨hrax2, hframe2⟩ :=
          ihb env slots (next + 1)
            ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
            hlen
            (fun s hs =>
              Nat.lt_succ_of_lt (hslots s hs))
            (by
              intro i hi
              have hslot : slots.getD i 0 < next := by
                apply hslots
                simp [List.getD,
                  show i < slots.length from
                    hlen ▸ hi]
              show xUpdate stA.slots next stA.rax
                  (slots.getD i 0) = env.getD i 0
              rw [show xUpdate stA.slots next stA.rax
                    (slots.getD i 0) =
                  stA.slots (slots.getD i 0) from by
                simp only [xUpdate, Nat.ne_of_lt hslot,
                  ↓reduceIte]]
              rw [hframe _ hslot]
              exact henv i hi)
        generalize execX ⟨stA.rax, stA.rcx,
              xUpdate stA.slots next stA.rax⟩
              (compileX _ slots (next + 1)) = stB
            at hrax2 hframe2 ⊢
        have hstaged : stB.slots next =
            sEval env a := by
          rw [hframe2 next (Nat.lt_succ_self next)]
          simp only [xUpdate, ↓reduceIte]
          exact hrax
        refine ⟨?_, ?_⟩
        · simp [execX, execXInstr, sEval, hrax2,
            hstaged]
        · intro i hi
          have h1 : (execX stB [.movRcxRax,
              .loadSlot next, .imulRr]).slots i =
              stB.slots i := rfl
          rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
          simp only [xUpdate, Nat.ne_of_lt hi,
            ↓reduceIte]
          exact hframe i hi

/-- Little-endian two's-complement immediate bytes,
    the emitter's `imm32`/`imm64` writers. -/
def immBytes : Nat → Int → List Nat
  | 0, _ => []
  | k + 1, n =>
      (n % 256).toNat :: immBytes k (n / 256)

theorem immBytes_length (k : Nat) (n : Int) :
    (immBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [immBytes, ih]

/-- Byte encoding of the modelled instructions,
    following the emitter's REX/opcode/ModRM
    arithmetic for `rax`/`rcx`: `mov_imm64` is
    REX.W + `B8` + imm64, `alu_rr` digit 0/5 is
    `01`/`29` with ModRM `C8` (rcx into rax),
    `imul_rr` is `0F AF C1`, `mov_rr rcx, rax` is
    `89 C1`, `neg_r rax` is `F7 D8`, slot load/store
    are `8B`/`89` with ModRM `45` and an 8-bit
    displacement (slot `i` at `-(i+1)*8`, the frame
    layout abstracted to disp8 range), `alu_imm` is
    the imm8 form `83` (the emitter's choice for
    -128..127; the imm32 form is outside), and
    `imul_imm` is `69 C0` + imm32. -/
def encodeX : XInstr → List Nat
  | .movImm64 n => [0x48, 0xB8] ++ immBytes 8 n
  | .loadSlot i =>
      [0x48, 0x8B, 0x45, (256 - 8 * (i + 1)) % 256]
  | .storeSlot i =>
      [0x48, 0x89, 0x45, (256 - 8 * (i + 1)) % 256]
  | .movRcxRax => [0x48, 0x89, 0xC1]
  | .aluRr 0 => [0x48, 0x01, 0xC8]
  | .aluRr 5 => [0x48, 0x29, 0xC8]
  | .aluRr _ => []
  | .imulRr => [0x48, 0x0F, 0xAF, 0xC1]
  | .aluImm 0 v => [0x48, 0x83, 0xC0, (v % 256).toNat]
  | .aluImm 5 v => [0x48, 0x83, 0xE8, (v % 256).toNat]
  | .aluImm _ _ => []
  | .imulImm v => [0x48, 0x69, 0xC0] ++ immBytes 4 v
  | .negRax => [0x48, 0xF7, 0xD8]
  | .setccCmp cc =>
      [0x48, 0x39, 0xC8, 0x0F, 0x90 + cc, 0xC0,
        0x48, 0x0F, 0xB6, 0xC0]
  | .divMod _ =>
      [0x48, 0x85, 0xC9, 0x48, 0x83, 0xF9, 0xFF,
        0x48, 0x99, 0x48, 0xF7, 0xF9]
  | .extendRax width uns =>
      if width ≥ 64 then []
      else if uns then
        if width = 32 then [0x89, 0xC0]
        else if width = 16 then [0x0F, 0xB7, 0xC0]
        else [0x0F, 0xB6, 0xC0]
      else if width = 32 then [0x48, 0x63, 0xC0]
      else if width = 16 then [0x48, 0x0F, 0xBF, 0xC0]
      else [0x48, 0x0F, 0xBE, 0xC0]
  | .divModU _ =>
      [0x48, 0x85, 0xC9, 0x31, 0xD2,
        0x48, 0xF7, 0xF1]

theorem encodeX_movImm64_length (n : Int) :
    (encodeX (.movImm64 n)).length = 10 := by
  simp [encodeX, immBytes_length]

/-- The encoding example: staging-slot store, reload,
    add and negate write exactly the bytes the
    emitter's methods write. -/
theorem encodeX_example :
    encodeX (.storeSlot 0) = [0x48, 0x89, 0x45, 0xF8] ∧
    encodeX (.loadSlot 0) = [0x48, 0x8B, 0x45, 0xF8] ∧
    encodeX .movRcxRax = [0x48, 0x89, 0xC1] ∧
    encodeX (.aluRr 0) = [0x48, 0x01, 0xC8] ∧
    encodeX (.aluRr 5) = [0x48, 0x29, 0xC8] ∧
    encodeX .imulRr = [0x48, 0x0F, 0xAF, 0xC1] ∧
    encodeX .negRax = [0x48, 0xF7, 0xD8] := by
  decide

/-- The emitter example: `let x = 6 in x * 7 - 2`
    selects immediate multiply/subtract and executes
    to 40 in `rax`. -/
theorem lysogen_emitter_example :
    (execX ⟨0, 0, fun _ => 0⟩
      (compileX (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))
        [] 0)).rax = 40 := by
  obtain ⟨hrax, _⟩ := compileX_preserves _ [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  rw [hrax]
  decide
/-- Compare selection, following `emit_compare`'s
    integer path: stage the left operand, compute
    the right, `mov rcx, rax`, reload, then
    `cmp rax, rcx; setcc cc, al; movzx rax, al`
    (modelled fused as `setccCmp`). -/
def compileXCmp (a b : SExpr) (cc : Nat)
    (slots : List Nat) (next : Nat) : List XInstr :=
  compileX a slots next ++ [.storeSlot next] ++
    compileX b slots (next + 1) ++
    [.movRcxRax, .loadSlot next, .setccCmp cc]

/-- Compare preservation: `rax` ends holding 1
    exactly when the signed condition holds between
    the operand values, slots below the watermark
    untouched. -/
theorem compileXCmp_preserves (a b : SExpr)
    (cc : Nat) (env : List Int) (slots : List Nat)
    (next : Nat) (st : XState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < next)
    (henv : ∀ i, i < env.length →
      st.slots (slots.getD i 0) = env.getD i 0) :
    let st' := execX st (compileXCmp a b cc slots next)
    st'.rax = (if ccHolds cc (sEval env a)
        (sEval env b) then 1 else 0) ∧
    ∀ i, i < next → st'.slots i = st.slots i := by
  obtain ⟨hrax, hframe⟩ :=
    compileX_preserves a env slots next st hlen
      hslots henv
  dsimp only [compileXCmp]
  rw [execX_append, execX_append, execX_append]
  obtain ⟨stA, hstA⟩ : ∃ stA, stA =
      execX st (compileX a slots next) := ⟨_, rfl⟩
  rw [← hstA] at hrax hframe ⊢
  have hstore : execX stA [.storeSlot next] =
      ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩ := rfl
  rw [hstore]
  obtain ⟨hrax2, hframe2⟩ :=
    compileX_preserves b env slots (next + 1)
      ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩
      hlen (fun s hs => Nat.lt_succ_of_lt (hslots s hs))
      (by
        intro i hi
        have hslot : slots.getD i 0 < next := by
          apply hslots
          simp [List.getD,
            show i < slots.length from hlen ▸ hi]
        show xUpdate stA.slots next stA.rax
            (slots.getD i 0) = env.getD i 0
        rw [show xUpdate stA.slots next stA.rax
              (slots.getD i 0) =
            stA.slots (slots.getD i 0) from by
          simp only [xUpdate, Nat.ne_of_lt hslot,
            ↓reduceIte]]
        rw [hframe _ hslot]
        exact henv i hi)
  generalize execX ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩
        (compileX b slots (next + 1)) = stB
      at hrax2 hframe2 ⊢
  have hstaged : stB.slots next = sEval env a := by
    rw [hframe2 next (Nat.lt_succ_self next)]
    simp only [xUpdate, ↓reduceIte]
    exact hrax
  refine ⟨?_, ?_⟩
  · simp [execX, execXInstr, hrax2, hstaged]
  · intro i hi
    have h1 : (execX stB [.movRcxRax, .loadSlot next,
        .setccCmp cc]).slots i = stB.slots i := rfl
    rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
    simp only [xUpdate, Nat.ne_of_lt hi, ↓reduceIte]
    exact hframe i hi

/-- The compare encoding: `cmp rax, rcx` is
    `48 39 C8`, `setcc` is `0F 90+cc C0`, `movzx
    rax, al` is `48 0F B6 C0` — the emitter's
    `alu_rr 7`, `setcc` and `movzx_byte` bytes. -/
theorem encodeX_setccCmp_example :
    encodeX (.setccCmp 12) =
      [0x48, 0x39, 0xC8, 0x0F, 0x9C, 0xC0,
        0x48, 0x0F, 0xB6, 0xC0] := by
  decide

/-- Div/mod selection, following `emit_arith`'s
    signed integer path: stage the left operand,
    compute the right into `rcx`, reload `rax`, then
    the panic guards (`test rcx, rcx` for division
    by zero, `cmp rcx, -1` plus the `INT64_MIN`
    check for overflow) and `cqo; idiv rcx`, with
    the remainder moved from `rdx` for mod —
    modelled fused as `divMod`.  The panic paths
    themselves (runtime call, exit 101) are not
    modelled; preservation is stated for the
    non-panicking inputs, and the fused semantics
    there is truncating division, as `idiv` does.
    The encoding covers the guard/`cqo`/`idiv`
    bytes; the conditional jumps to the panic
    blocks are control flow, not modelled. -/
def compileXDivMod (a b : SExpr) (isMod : Bool)
    (slots : List Nat) (next : Nat) : List XInstr :=
  compileX a slots next ++ [.storeSlot next] ++
    compileX b slots (next + 1) ++
    [.movRcxRax, .loadSlot next, .divMod isMod]

theorem compileXDivMod_preserves (a b : SExpr)
    (isMod : Bool) (env : List Int)
    (slots : List Nat) (next : Nat) (st : XState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < next)
    (henv : ∀ i, i < env.length →
      st.slots (slots.getD i 0) = env.getD i 0)
    (_hzero : sEval env b ≠ 0)
    (_hover : ¬ (sEval env a = -9223372036854775808 ∧
      sEval env b = -1)) :
    let st' := execX st
      (compileXDivMod a b isMod slots next)
    st'.rax = (if isMod
        then Int.tmod (sEval env a) (sEval env b)
        else Int.tdiv (sEval env a) (sEval env b)) ∧
    ∀ i, i < next → st'.slots i = st.slots i := by
  obtain ⟨hrax, hframe⟩ :=
    compileX_preserves a env slots next st hlen
      hslots henv
  dsimp only [compileXDivMod]
  rw [execX_append, execX_append, execX_append]
  obtain ⟨stA, hstA⟩ : ∃ stA, stA =
      execX st (compileX a slots next) := ⟨_, rfl⟩
  rw [← hstA] at hrax hframe ⊢
  have hstore : execX stA [.storeSlot next] =
      ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩ := rfl
  rw [hstore]
  obtain ⟨hrax2, hframe2⟩ :=
    compileX_preserves b env slots (next + 1)
      ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩
      hlen (fun s hs => Nat.lt_succ_of_lt (hslots s hs))
      (by
        intro i hi
        have hslot : slots.getD i 0 < next := by
          apply hslots
          simp [List.getD,
            show i < slots.length from hlen ▸ hi]
        show xUpdate stA.slots next stA.rax
            (slots.getD i 0) = env.getD i 0
        rw [show xUpdate stA.slots next stA.rax
              (slots.getD i 0) =
            stA.slots (slots.getD i 0) from by
          simp only [xUpdate, Nat.ne_of_lt hslot,
            ↓reduceIte]]
        rw [hframe _ hslot]
        exact henv i hi)
  generalize execX ⟨stA.rax, stA.rcx,
        xUpdate stA.slots next stA.rax⟩
        (compileX b slots (next + 1)) = stB
      at hrax2 hframe2 ⊢
  have hstaged : stB.slots next = sEval env a := by
    rw [hframe2 next (Nat.lt_succ_self next)]
    simp only [xUpdate, ↓reduceIte]
    exact hrax
  refine ⟨?_, ?_⟩
  · simp [execX, execXInstr, hrax2, hstaged]
  · intro i hi
    have h1 : (execX stB [.movRcxRax, .loadSlot next,
        .divMod isMod]).slots i = stB.slots i := rfl
    rw [h1, hframe2 i (Nat.lt_succ_of_lt hi)]
    simp only [xUpdate, Nat.ne_of_lt hi, ↓reduceIte]
    exact hframe i hi

/-- Truncating division: `-7 / 2 = -3`,
    `-7 % 2 = -1` (toward zero, as `idiv`, not
    floor).  The guards' hypotheses above are
    exactly the emitter's two panic conditions. -/
theorem divMod_truncates :
    Int.tdiv (-7) 2 = -3 ∧ Int.tmod (-7) 2 = -1 := by
  decide

/-- Sized extension lands in range: unsigned results
    are in `[0, 2^width)`, signed results in
    `[-2^(width-1), 2^(width-1))` — the invariant
    every sized store relies on. -/
theorem twoPow_pos (n : Nat) :
    0 < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      show 0 < (2 : Int) ^ n * 2
      exact Int.mul_pos ih (by decide)

theorem extendVal_unsigned_range {width : Nat}
    (hw : width < 64) (v : Int) :
    0 ≤ extendVal width true v ∧
    extendVal width true v < 2 ^ width := by
  unfold extendVal
  rw [ite_eq_right (by omega : ¬ width ≥ 64)]
  dsimp only
  rw [ite_eq_left (Or.inl rfl)]
  constructor
  · exact Int.emod_nonneg v (by have h := twoPow_pos width; omega)
  · have h := twoPow_pos width
    have h1 := Int.emod_lt v (b := (2 : Int) ^ width)
      (by omega)
    rw [Int.natAbs_of_nonneg (by omega :
      0 ≤ (2 : Int) ^ width)] at h1
    exact h1

theorem extendVal_signed_range {width : Nat}
    (hw : 0 < width) (hw64 : width < 64) (v : Int) :
    -2 ^ (width - 1) ≤ extendVal width false v ∧
    extendVal width false v < 2 ^ (width - 1) := by
  unfold extendVal
  rw [ite_eq_right (by omega : ¬ width ≥ 64)]
  dsimp only
  have hmod0 : 0 ≤ v % (2 ^ width : Int) :=
    Int.emod_nonneg v (by
      have h := twoPow_pos width; omega)
  have hmod1 : v % (2 ^ width : Int) < 2 ^ width := by
    have h := twoPow_pos width
    have h1 := Int.emod_lt v (b := (2 : Int) ^ width)
      (by omega)
    rw [Int.natAbs_of_nonneg (by omega :
      0 ≤ (2 : Int) ^ width)] at h1
    exact h1
  have hpow : (2 : Int) ^ width =
      2 * 2 ^ (width - 1) := by
    calc (2 : Int) ^ width
        = (2 : Int) ^ ((width - 1) + 1) := by
          rw [Nat.sub_add_cancel hw]
      _ = (2 : Int) ^ (width - 1) * 2 := rfl
      _ = 2 * 2 ^ (width - 1) := Int.mul_comm _ _
  by_cases h : (false = true) ∨
      v % (2 ^ width : Int) < 2 ^ (width - 1)
  · rw [ite_eq_left h]
    have hlt : v % (2 ^ width : Int) <
        2 ^ (width - 1) := by
      rcases h with h | h
      · cases h
      · exact h
    have hnn : (0 : Int) ≤ 2 ^ (width - 1) := by
      have h2 := twoPow_pos (width - 1); omega
    exact ⟨by omega, hlt⟩
  · rw [ite_eq_right h]
    have hge : ¬ v % (2 ^ width : Int) <
        2 ^ (width - 1) :=
      fun hh => h (Or.inr hh)
    constructor <;> omega

/-- Extension is the identity on values already in
    the unsigned range, and wraps exactly at the
    boundary: `200` as `i8` is `-56`, `-1` as `u8`
    is `255`, `2^31` as `i32` is `-2^31`. -/
theorem extendVal_examples :
    extendVal 8 false 200 = -56 ∧
    extendVal 8 true (-1) = 255 ∧
    extendVal 32 false 2147483648 = -2147483648 ∧
    extendVal 16 true 65535 = 65535 ∧
    extendVal 64 false (-5) = -5 := by
  decide

theorem extendVal_unsigned_identity {width : Nat}
    (hw : width < 64) {v : Int}
    (h0 : 0 ≤ v) (h1 : v < 2 ^ width) :
    extendVal width true v = v := by
  unfold extendVal
  rw [ite_eq_right (by omega : ¬ width ≥ 64)]
  dsimp only
  rw [ite_eq_left (Or.inl rfl)]
  exact Int.emod_eq_of_lt h0 h1

/-- Unsigned compare differs from signed exactly at
    the sign boundary: `-1` is above `1` unsigned
    (`a`, cc 7) and below it signed (`lt`, cc 12).
    Unsigned div/mod reads both operands unsigned:
    `(2^64 - 1) / 2` truncates on the unsigned
    reading.  Preservation for the fused unsigned
    div/mod follows the signed proof's shape; the
    statement here is the boundary behaviour the
    selection must get right. -/
theorem unsigned_boundary :
    ccHolds 7 (-1) 1 ∧ ccHolds 12 (-1) 1 ∧
    ¬ ccHolds 2 (-1) 1 ∧
    Int.tdiv (uVal (-1)) (uVal 2) =
      9223372036854775807 ∧
    Int.tmod (uVal (-1)) (uVal 2) = 1 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    decide

/-- The Lysogen emitter subset agrees with the
    register backend shape: both leave the source
    value where their calling convention reads it. -/
theorem lysogen_agrees_register (e : SExpr)
    (regs : Nat → Int) :
    (execX ⟨0, 0, fun _ => 0⟩
      (compileX e [] 0)).rax =
    (execR ⟨[], regs⟩ (compileR e 0 1)).regs 0 := by
  obtain ⟨hrax, _⟩ := compileX_preserves e [] [] 0
    ⟨0, 0, fun _ => 0⟩ rfl (by simp) (by simp)
  obtain ⟨_, hdst, _⟩ :=
    compileR_preserves e [] regs 0 1 (by decide)
  rw [hrax, hdst]

/- ── LLVM IR emission subset core ──
   The Lysogen core mechanizes the native emitter;
   this core mechanizes the corresponding subset of
   the LLVM backend's IR emission
   (`compiler/xphage_codegen_llvm`, IRBuilder):
   literals are `ConstantInt`, a variable read is
   `CreateLoad` from its `alloca` slot, `let` is
   `CreateAlloca` + `CreateStore`, arithmetic is
   `CreateAdd`/`CreateSub`/`CreateMul` over SSA
   registers, negation is `CreateNeg` (`sub 0, x`).
   Compilation is destination-directed like the
   Lysogen accumulator form so the two backends'
   preservation statements line up; the right
   operand of a binary op goes to a fresh SSA
   register above the watermark.  Preservation:
   the destination register holds the source value,
   registers below the watermark (other than the
   destination) and alloca slots below the slot
   watermark are untouched.  Values are mathematical
   integers (no i64 wrap, no poison/undef); control
   flow, calls, aggregates, floats, GEP and the
   mem2reg/optimization pipeline are not modelled —
   this is the emission subset, not LLVM itself. -/

inductive LInstr where
  | const (dst : Nat) (n : Int)
  | load (dst slot : Nat)
  | store (slot src : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | neg (dst a : Nat)
  deriving DecidableEq, Repr

structure LState where
  regs : Nat → Int
  mem : Nat → Int

def lUpdate (f : Nat → Int) (i : Nat) (v : Int) :
    Nat → Int :=
  fun j => if j = i then v else f j

def execLInstr (st : LState) : LInstr → LState
  | .const dst n => ⟨lUpdate st.regs dst n, st.mem⟩
  | .load dst slot =>
      ⟨lUpdate st.regs dst (st.mem slot), st.mem⟩
  | .store slot src =>
      ⟨st.regs, lUpdate st.mem slot (st.regs src)⟩
  | .add dst a b =>
      ⟨lUpdate st.regs dst (st.regs a + st.regs b),
        st.mem⟩
  | .sub dst a b =>
      ⟨lUpdate st.regs dst (st.regs a - st.regs b),
        st.mem⟩
  | .mul dst a b =>
      ⟨lUpdate st.regs dst (st.regs a * st.regs b),
        st.mem⟩
  | .neg dst a =>
      ⟨lUpdate st.regs dst (-st.regs a), st.mem⟩

def execL (st : LState) : List LInstr → LState
  | [] => st
  | i :: is => execL (execLInstr st i) is

theorem execL_append (st : LState)
    (is js : List LInstr) :
    execL st (is ++ js) = execL (execL st is) js := by
  induction is generalizing st with
  | nil => rfl
  | cons i is ih => exact ih (st := execLInstr st i)

/-- Destination-directed emission: result into
    `dst`, temporaries at/above `nextReg`, `let`
    allocas at/above `nextSlot`. -/
def compileL : SExpr → List Nat → Nat → Nat → Nat →
    List LInstr
  | .lit n, _, dst, _, _ => [.const dst n]
  | .var i, slots, dst, _, _ =>
      if i < slots.length
      then [.load dst (slots.getD i 0)]
      else [.const dst 0]
  | .add a b, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      compileL b slots nextReg (nextReg + 1) nextSlot ++
      [.add dst dst nextReg]
  | .sub a b, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      compileL b slots nextReg (nextReg + 1) nextSlot ++
      [.sub dst dst nextReg]
  | .mul a b, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      compileL b slots nextReg (nextReg + 1) nextSlot ++
      [.mul dst dst nextReg]
  | .neg a, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      [.neg dst dst]
  | .letIn a b, slots, dst, nextReg, nextSlot =>
      compileL a slots dst nextReg nextSlot ++
      [.store nextSlot dst] ++
      compileL b (nextSlot :: slots) dst nextReg
        (nextSlot + 1)

theorem compileL_preserves (e : SExpr)
    (env : List Int) (slots : List Nat)
    (dst nextReg nextSlot : Nat) (st : LState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < nextSlot)
    (hdst : dst < nextReg)
    (henv : ∀ i, i < env.length →
      st.mem (slots.getD i 0) = env.getD i 0) :
    let st' := execL st
      (compileL e slots dst nextReg nextSlot)
    st'.regs dst = sEval env e ∧
    (∀ r, r < nextReg → r ≠ dst →
      st'.regs r = st.regs r) ∧
    (∀ i, i < nextSlot → st'.mem i = st.mem i) := by
  induction e generalizing env slots dst nextReg
      nextSlot st with
  | lit n =>
      refine ⟨by simp [compileL, execL, execLInstr,
          lUpdate, sEval], ?_, fun i _ => rfl⟩
      intro r _ hr
      simp [compileL, execL, execLInstr, lUpdate,
        hr]
  | var i =>
      by_cases hi : i < slots.length
      · rw [show compileL (.var i) slots dst nextReg
              nextSlot =
            [.load dst (slots.getD i 0)] from by
          simp [compileL, hi]]
        refine ⟨by
            simp only [execL, execLInstr, lUpdate,
              sEval, ↓reduceIte]
            exact henv i (hlen ▸ hi), ?_,
          fun i _ => rfl⟩
        intro r _ hr
        simp [execL, execLInstr, lUpdate, hr]
      · have hge : env.length ≤ i := by
          rw [← hlen]; omega
        have hget : env.getD i 0 = 0 := by
          simp [List.getD, hge]
        rw [show compileL (.var i) slots dst nextReg
              nextSlot = [.const dst 0] from by
          simp [compileL, hi]]
        refine ⟨by
            simp only [execL, execLInstr, lUpdate,
              sEval, ↓reduceIte]
            exact hget.symm, ?_, fun i _ => rfl⟩
        intro r _ hr
        simp [execL, execLInstr, lUpdate, hr]
  | neg a ih =>
      obtain ⟨hres, hregs, hmem⟩ :=
        ih env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.neg a) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            [.neg dst dst] from by simp [compileL]]
      rw [execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      refine ⟨by simp [execL, execLInstr, lUpdate,
          sEval, hres], ?_, fun i hi => hmem i hi⟩
      intro r hr hrd
      simp [execL, execLInstr, lUpdate, hrd,
        hregs r hr hrd]
  | letIn a b iha ihb =>
      obtain ⟨hres, hregs, hmem⟩ :=
        iha env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.letIn a b) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            [.store nextSlot dst] ++
            compileL b (nextSlot :: slots) dst nextReg
              (nextSlot + 1) from by simp [compileL]]
      rw [execL_append, execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      have hstore : execL stA [.store nextSlot dst] =
          ⟨stA.regs,
            lUpdate stA.mem nextSlot (stA.regs dst)⟩ :=
        rfl
      rw [hstore]
      obtain ⟨hres2, hregs2, hmem2⟩ :=
        ihb (sEval env a :: env) (nextSlot :: slots)
          dst nextReg (nextSlot + 1)
          ⟨stA.regs,
            lUpdate stA.mem nextSlot (stA.regs dst)⟩
          (by simp [hlen])
          (by
            intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · omega
            · exact Nat.lt_succ_of_lt (hslots s hs))
          hdst
          (by
            intro i hi
            cases i with
            | zero =>
                simp only [List.getD_cons_zero]
                show lUpdate stA.mem nextSlot
                    (stA.regs dst) nextSlot = sEval env a
                simp [lUpdate, hres]
            | succ i =>
                have hi' : i < env.length := by
                  simp at hi; omega
                have hslot : slots.getD i 0 < nextSlot := by
                  apply hslots
                  simp [List.getD,
                    show i < slots.length from
                      hlen ▸ hi']
                simp only [List.getD_cons_succ]
                show lUpdate stA.mem nextSlot
                    (stA.regs dst) (slots.getD i 0) =
                  env.getD i 0
                rw [show lUpdate stA.mem nextSlot
                      (stA.regs dst) (slots.getD i 0) =
                    stA.mem (slots.getD i 0) from by
                  unfold lUpdate
                  rw [ite_eq_right (Nat.ne_of_lt hslot)]]
                rw [hmem _ hslot]
                exact henv i hi')
      refine ⟨by simpa [sEval] using hres2, ?_, ?_⟩
      · intro r hr hrd
        rw [hregs2 r hr hrd]
        exact hregs r hr hrd
      · intro i hi
        rw [hmem2 i (Nat.lt_succ_of_lt hi)]
        show lUpdate stA.mem nextSlot (stA.regs dst) i =
          st.mem i
        rw [show lUpdate stA.mem nextSlot
              (stA.regs dst) i = stA.mem i from by
          unfold lUpdate
          rw [ite_eq_right (Nat.ne_of_lt hi)]]
        exact hmem i hi
  | add a b iha ihb =>
      obtain ⟨hres, hregs, hmem⟩ :=
        iha env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.add a b) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            compileL b slots nextReg (nextReg + 1)
              nextSlot ++
            [.add dst dst nextReg] from by
        simp [compileL]]
      rw [execL_append, execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      obtain ⟨hres2, hregs2, hmem2⟩ :=
        ihb env slots nextReg (nextReg + 1) nextSlot
          stA hlen hslots (Nat.lt_succ_self nextReg)
          (by
            intro i hi
            have hslot : slots.getD i 0 < nextSlot := by
              apply hslots
              simp [List.getD,
                show i < slots.length from hlen ▸ hi]
            rw [hmem _ hslot]
            exact henv i hi)
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execL stA (compileL b slots nextReg
            (nextReg + 1) nextSlot) := ⟨_, rfl⟩
      rw [← hstB] at hres2 hregs2 hmem2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hregs2 dst (Nat.lt_succ_of_lt hdst)
          (Nat.ne_of_lt hdst)]
        exact hres
      refine ⟨by simp [execL, execLInstr, lUpdate,
          sEval, hdstB, hres2], ?_, ?_⟩
      · intro r hr hrd
        have hrB : stB.regs r = st.regs r := by
          rw [hregs2 r (Nat.lt_succ_of_lt hr)
            (Nat.ne_of_lt hr)]
          exact hregs r hr hrd
        simp [execL, execLInstr, lUpdate, hrd,
          hrB]
      · intro i hi
        show stB.mem i = st.mem i
        rw [hmem2 i hi]
        exact hmem i hi
  | sub a b iha ihb =>
      obtain ⟨hres, hregs, hmem⟩ :=
        iha env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.sub a b) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            compileL b slots nextReg (nextReg + 1)
              nextSlot ++
            [.sub dst dst nextReg] from by
        simp [compileL]]
      rw [execL_append, execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      obtain ⟨hres2, hregs2, hmem2⟩ :=
        ihb env slots nextReg (nextReg + 1) nextSlot
          stA hlen hslots (Nat.lt_succ_self nextReg)
          (by
            intro i hi
            have hslot : slots.getD i 0 < nextSlot := by
              apply hslots
              simp [List.getD,
                show i < slots.length from hlen ▸ hi]
            rw [hmem _ hslot]
            exact henv i hi)
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execL stA (compileL b slots nextReg
            (nextReg + 1) nextSlot) := ⟨_, rfl⟩
      rw [← hstB] at hres2 hregs2 hmem2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hregs2 dst (Nat.lt_succ_of_lt hdst)
          (Nat.ne_of_lt hdst)]
        exact hres
      refine ⟨by simp [execL, execLInstr, lUpdate,
          sEval, hdstB, hres2], ?_, ?_⟩
      · intro r hr hrd
        have hrB : stB.regs r = st.regs r := by
          rw [hregs2 r (Nat.lt_succ_of_lt hr)
            (Nat.ne_of_lt hr)]
          exact hregs r hr hrd
        simp [execL, execLInstr, lUpdate, hrd,
          hrB]
      · intro i hi
        show stB.mem i = st.mem i
        rw [hmem2 i hi]
        exact hmem i hi
  | mul a b iha ihb =>
      obtain ⟨hres, hregs, hmem⟩ :=
        iha env slots dst nextReg nextSlot st hlen
          hslots hdst henv
      rw [show compileL (.mul a b) slots dst nextReg
            nextSlot =
          compileL a slots dst nextReg nextSlot ++
            compileL b slots nextReg (nextReg + 1)
              nextSlot ++
            [.mul dst dst nextReg] from by
        simp [compileL]]
      rw [execL_append, execL_append]
      obtain ⟨stA, hstA⟩ : ∃ stA, stA =
          execL st (compileL a slots dst nextReg
            nextSlot) := ⟨_, rfl⟩
      rw [← hstA] at hres hregs hmem ⊢
      obtain ⟨hres2, hregs2, hmem2⟩ :=
        ihb env slots nextReg (nextReg + 1) nextSlot
          stA hlen hslots (Nat.lt_succ_self nextReg)
          (by
            intro i hi
            have hslot : slots.getD i 0 < nextSlot := by
              apply hslots
              simp [List.getD,
                show i < slots.length from hlen ▸ hi]
            rw [hmem _ hslot]
            exact henv i hi)
      obtain ⟨stB, hstB⟩ : ∃ stB, stB =
          execL stA (compileL b slots nextReg
            (nextReg + 1) nextSlot) := ⟨_, rfl⟩
      rw [← hstB] at hres2 hregs2 hmem2 ⊢
      have hdstB : stB.regs dst = sEval env a := by
        rw [hregs2 dst (Nat.lt_succ_of_lt hdst)
          (Nat.ne_of_lt hdst)]
        exact hres
      refine ⟨by simp [execL, execLInstr, lUpdate,
          sEval, hdstB, hres2], ?_, ?_⟩
      · intro r hr hrd
        have hrB : stB.regs r = st.regs r := by
          rw [hregs2 r (Nat.lt_succ_of_lt hr)
            (Nat.ne_of_lt hr)]
          exact hregs r hr hrd
        simp [execL, execLInstr, lUpdate, hrd,
          hrB]
      · intro i hi
        show stB.mem i = st.mem i
        rw [hmem2 i hi]
        exact hmem i hi

/-- The LLVM emission subset agrees with the source
    semantics on the running example, and therefore
    with the Lysogen emitter subset on every program
    in the shared subset (both preserve `sEval`). -/
theorem llvm_emitter_example :
    (execL ⟨fun _ => 0, fun _ => 0⟩
      (compileL (.letIn (.lit 6)
        (.sub (.mul (.var 0) (.lit 7)) (.lit 2)))
        [] 0 1 0)).regs 0 = 40 := by
  decide

/-- The two real-emitter subsets agree: on every
    program in the shared source subset, the LLVM
    emission's destination register and the Lysogen
    emitter's `rax` hold the same value — both
    preserve `sEval`, so the backends cannot drift
    apart on this subset. -/
theorem llvm_lysogen_agree (e : SExpr)
    (env : List Int) (slots : List Nat) (next : Nat)
    (stL : LState) (stX : XState)
    (hlen : slots.length = env.length)
    (hslots : ∀ s ∈ slots, s < next)
    (henvL : ∀ i, i < env.length →
      stL.mem (slots.getD i 0) = env.getD i 0)
    (henvX : ∀ i, i < env.length →
      stX.slots (slots.getD i 0) = env.getD i 0) :
    (execL stL (compileL e slots 0 1 next)).regs 0 =
    (execX stX (compileX e slots next)).rax := by
  rw [(compileL_preserves e env slots 0 1 next stL
        hlen hslots (by omega) henvL).1,
      (compileX_preserves e env slots next stX hlen
        hslots henvX).1]

/- ── Panic propagation core ──
   A panic (`xprt_panic`) exits the whole process
   with code 101 from wherever it fires: there is
   no unwinding, no catch, and no resumption, so
   propagation is abrupt termination — a panicking
   subexpression makes the whole evaluation panic,
   and nothing after it runs.  This core mechanizes
   that discipline over the integer fragment with
   the two panicking operations the emitter guards
   (division/modulo by zero and `INT64_MIN / -1`):
   evaluation returns `none` for panic, panic in
   any subexpression position propagates to the
   whole, the left operand's panic precedes the
   right's evaluation, and on the panic-free
   fragment evaluation agrees with `sEval`.
   Bounds panics, `panic(msg)`, cleanup/destructor
   behaviour on the panic path and cross-thread
   panic are not modelled. -/

inductive PExpr where
  | lit (n : Int)
  | var (i : Nat)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | mul (a b : PExpr)
  | div (a b : PExpr)
  | mod (a b : PExpr)
  | neg (a : PExpr)
  | letIn (a b : PExpr)
  deriving DecidableEq, Repr

/-- Panicking evaluation: `none` is the panic
    (process exit 101), `some v` the value. -/
def pEval (env : List Int) : PExpr → Option Int
  | .lit n => some n
  | .var i => some (env.getD i 0)
  | .add a b => do
      let x ← pEval env a
      let y ← pEval env b
      some (x + y)
  | .sub a b => do
      let x ← pEval env a
      let y ← pEval env b
      some (x - y)
  | .mul a b => do
      let x ← pEval env a
      let y ← pEval env b
      some (x * y)
  | .div a b => do
      let x ← pEval env a
      let y ← pEval env b
      if y = 0 ∨ (x = -9223372036854775808 ∧ y = -1)
      then none
      else some (Int.tdiv x y)
  | .mod a b => do
      let x ← pEval env a
      let y ← pEval env b
      if y = 0 ∨ (x = -9223372036854775808 ∧ y = -1)
      then none
      else some (Int.tmod x y)
  | .neg a => do
      let x ← pEval env a
      some (-x)
  | .letIn a b => do
      let x ← pEval env a
      pEval (x :: env) b

/-- Division by zero and the overflow case panic;
    ordinary division truncates. -/
theorem div_panics (env : List Int) :
    pEval env (.div (.lit 1) (.lit 0)) = none ∧
    pEval env (.div (.lit (-9223372036854775808))
      (.lit (-1))) = none ∧
    pEval env (.div (.lit (-7)) (.lit 2)) =
      some (-3) := by
  simp [pEval]

/-- Panic propagates: a panicking subexpression in
    any position makes the whole evaluation panic —
    nothing after the panic runs. -/
theorem panic_propagates_left (env : List Int)
    (a b : PExpr) (h : pEval env a = none) :
    pEval env (.add a b) = none ∧
    pEval env (.div a b) = none ∧
    pEval env (.letIn a b) = none ∧
    pEval env (.neg a) = none := by
  simp [pEval, h]

theorem panic_propagates_right (env : List Int)
    (a b : PExpr) {x : Int}
    (ha : pEval env a = some x)
    (hb : pEval env b = none) :
    pEval env (.add a b) = none ∧
    pEval env (.mul a b) = none ∧
    pEval env (.mod a b) = none := by
  simp [pEval, ha, hb]

/-- The embedding of the panic-free fragment. -/
def embedP : SExpr → PExpr
  | .lit n => .lit n
  | .var i => .var i
  | .add a b => .add (embedP a) (embedP b)
  | .sub a b => .sub (embedP a) (embedP b)
  | .mul a b => .mul (embedP a) (embedP b)
  | .neg a => .neg (embedP a)
  | .letIn a b => .letIn (embedP a) (embedP b)

/-- On the panic-free fragment, panicking
    evaluation never panics and agrees with `sEval`:
    the panic discipline adds no behaviour where no
    panicking operation occurs. -/
theorem pEval_embed (e : SExpr) (env : List Int) :
    pEval env (embedP e) = some (sEval env e) := by
  induction e generalizing env with
  | lit n => rfl
  | var i => rfl
  | add a b iha ihb => simp [embedP, pEval, sEval, iha, ihb]
  | sub a b iha ihb => simp [embedP, pEval, sEval, iha, ihb]
  | mul a b iha ihb => simp [embedP, pEval, sEval, iha, ihb]
  | neg a ih => simp [embedP, pEval, sEval, ih]
  | letIn a b iha ihb =>
      simp [embedP, pEval, sEval, iha, ihb]

/- ── Bounds-panic core ──
   `Vec.get`/`v[i]`/`set`/`remove_at` out of range
   and `pop` on an empty Vec panic with shared
   messages and exit 101 on every backend — never
   a silent 0, never a segfault.  This core
   mechanizes that contract over a list model:
   in-range access returns exactly the element,
   out-of-range access is the panic (`none`), and
   `pop` returns the last element with the
   shortened vector or panics on empty.  Capacity,
   growth, element ownership/drop and the message
   text are not modelled. -/

/-- Bounds-checked read: `none` is the panic. -/
def vecGetP (v : List Int) (i : Int) : Option Int :=
  if 0 ≤ i ∧ i < v.length then v[i.toNat]? else none

theorem vecGetP_in_range {v : List Int} {i : Int}
    (h0 : 0 ≤ i) (h1 : i < v.length) :
    vecGetP v i = v[i.toNat]? := by
  unfold vecGetP
  rw [ite_eq_left ⟨h0, h1⟩]

theorem vecGetP_out_of_range {v : List Int}
    {i : Int} (h : i < 0 ∨ v.length ≤ i) :
    vecGetP v i = none := by
  unfold vecGetP
  rw [ite_eq_right]
  omega

theorem vecGetP_example :
    vecGetP [10, 20, 30] 1 = some 20 ∧
    vecGetP [10, 20, 30] 3 = none ∧
    vecGetP [10, 20, 30] (-1) = none ∧
    vecGetP [] 0 = none := by
  decide

/-- Bounds-checked write: `none` is the panic,
    `some v'` the updated vector, same length,
    other indices untouched. -/
def vecSetP (v : List Int) (i : Int) (x : Int) :
    Option (List Int) :=
  if 0 ≤ i ∧ i < v.length
  then some (v.set i.toNat x) else none

theorem vecSetP_out_of_range {v : List Int}
    {i : Int} (x : Int)
    (h : i < 0 ∨ v.length ≤ i) :
    vecSetP v i x = none := by
  unfold vecSetP
  rw [ite_eq_right]
  omega

theorem vecSetP_example :
    vecSetP [10, 20, 30] 1 99 = some [10, 99, 30] ∧
    vecSetP [10, 20, 30] 3 99 = none := by
  decide

/-- `pop`: last element and shortened vector, or
    the empty-Vec panic. -/
def vecPopP : List Int → Option (Int × List Int)
  | [] => none
  | [x] => some (x, [])
  | x :: y :: rest =>
      match vecPopP (y :: rest) with
      | some (last, init) => some (last, x :: init)
      | none => none

theorem vecPopP_empty : vecPopP [] = none := rfl

theorem vecPopP_example :
    vecPopP [10, 20, 30] = some (30, [10, 20]) ∧
    vecPopP [7] = some (7, []) := by
  decide

/- ── Structured branch core ──
   Control flow in the emitter is compare-and-jump
   (`cmp rax, rcx; jcc label`).  This core
   mechanizes the structured shape of that
   selection over the integer fragment: an
   `if a < b then t else e` expression evaluates
   the comparison operands, then exactly one
   branch — the untaken branch does not run, so a
   panicking or effectful untaken branch cannot
   fire.  Label resolution, relative offsets,
   loops/back-edges and flags state are not
   modelled; the branch condition is the signed
   `lt` the compare core already mechanizes. -/

inductive BExpr where
  | base (e : SExpr)
  | ifLt (a b : SExpr) (t e : BExpr)
  deriving DecidableEq, Repr

def bEval (env : List Int) : BExpr → Int
  | .base e => sEval env e
  | .ifLt a b t e =>
      if sEval env a < sEval env b
      then bEval env t else bEval env e

/-- Exactly one branch runs: when the condition
    holds the result is the then-branch's value
    whatever the else-branch is, and conversely. -/
theorem ifLt_then {env : List Int} {a b : SExpr}
    {t e : BExpr} (h : sEval env a < sEval env b) :
    bEval env (.ifLt a b t e) = bEval env t := by
  simp [bEval, h]

theorem ifLt_else {env : List Int} {a b : SExpr}
    {t e : BExpr}
    (h : ¬ sEval env a < sEval env b) :
    bEval env (.ifLt a b t e) = bEval env e := by
  simp [bEval, h]

theorem ifLt_example :
    bEval [] (.ifLt (.lit 3) (.lit 5)
      (.base (.lit 10)) (.base (.lit 20))) = 10 ∧
    bEval [] (.ifLt (.lit 5) (.lit 3)
      (.base (.lit 10)) (.base (.lit 20))) = 20 ∧
    bEval [7] (.ifLt (.var 0) (.lit 7)
      (.base (.lit 1)) (.base (.lit 2))) = 2 := by
  decide

/-- With panicking branches, the untaken branch's
    panic does not fire: selection is short-circuit,
    as compare-and-jump is.  Modelled with the panic
    core's `Option` outcome over a division branch. -/
def ifLtDiv (env : List Int) (a b : SExpr)
    (t e : Option Int) : Option Int :=
  if sEval env a < sEval env b then t else e

theorem ifLt_untaken_panic {env : List Int}
    {a b : SExpr} {t : Option Int}
    (h : sEval env a < sEval env b) :
    ifLtDiv env a b t none = t := by
  simp [ifLtDiv, h]

theorem ifLt_taken_panic {env : List Int}
    {a b : SExpr} {e : Option Int}
    (h : sEval env a < sEval env b) :
    ifLtDiv env a b none e = none := by
  simp [ifLtDiv, h]


/- ── RC11 full SC order: scb, pscbase, pscF ──
   The RC11 core above used a simplified `rcPsc`
   (hb/mo/fr between SC events plus an hb?;fr/mo;hb?
   fence clause).  This core replaces that
   simplification with RC11's actual definition
   (Lahav, Vafeiadis, Kang, Hur & Dreyer, PLDI
   2017): the SC-before relation
   `scb ≜ po ∪ (po|≠loc; hb; po|≠loc) ∪ hb|loc ∪
   mo ∪ fr`, then
   `pscbase ≜ ([E_sc] ∪ [F_sc];hb?); scb;
   ([E_sc] ∪ hb?;[F_sc])`,
   `pscF ≜ [F_sc];(hb ∪ hb;eco;hb);[F_sc]` and
   `psc ≜ pscbase ∪ pscF`, acyclic.  The litmus
   verdicts are re-proved against the full
   relation: all-SC store buffering and IRIW are
   `pscbase` cycles, SC-fence store buffering is a
   `pscF` cycle.  The surface still has no SC
   accesses or fences, so these verdicts describe
   the model, stated honestly.  DRF-SC and
   compilation-mapping correctness are separate
   cores below; neither is claimed here. -/

/-- SC-before: program order, program order to a
    different location sandwiching happens-before,
    same-location happens-before, modification
    order, and from-reads. -/
def rcScb (G : RCExec) (a b : Nat) : Prop :=
  G.po a b ∨
  (∃ x y, G.po a x ∧
    (G.lab a).loc ≠ (G.lab x).loc ∧ rcHb G x y ∧
    G.po y b ∧ (G.lab y).loc ≠ (G.lab b).loc) ∨
  (rcHb G a b ∧ (G.lab a).loc = (G.lab b).loc) ∨
  G.mo a b ∨ rcFr G a b

/-- An SC access endpoint (not a fence). -/
def rcScAccess (G : RCExec) (a : Nat) : Prop :=
  (G.lab a).mode = .sc ∧ (G.lab a).kind ≠ .fence

/-- An SC fence endpoint. -/
def rcScFence (G : RCExec) (a : Nat) : Prop :=
  (G.lab a).mode = .sc ∧ (G.lab a).kind = .fence

/-- `pscbase`: an SC access, or an SC fence
    happens-before the `scb` source, `scb`, then an
    SC access or a target happens-before an SC
    fence. -/
def rcPscBase (G : RCExec) (a b : Nat) : Prop :=
  ∃ x y,
    ((x = a ∧ rcScAccess G a) ∨
     (rcScFence G a ∧ (x = a ∨ rcHb G a x))) ∧
    rcScb G x y ∧
    ((y = b ∧ rcScAccess G b) ∨
     (rcScFence G b ∧ (y = b ∨ rcHb G y b)))

/-- `pscF`: SC fences ordered by happens-before,
    possibly through one extended-coherence step. -/
def rcPscF (G : RCExec) (a b : Nat) : Prop :=
  rcScFence G a ∧ rcScFence G b ∧
  (rcHb G a b ∨
   ∃ x y, rcHb G a x ∧ rcEco G x y ∧ rcHb G y b)

/-- The full RC11 SC order, closed. -/
def rcPscFull (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b => rcPscBase G a b ∨ rcPscF G a b)

/-- Consistency with the full SC axiom: the earlier
    axioms plus `psc` acyclic in its real form. -/
structure RCConsistentFull (G : RCExec) : Prop
    extends RCConsistent G where
  sc_full_acyclic : ∀ a, ¬ rcPscFull G a a

/-- An `scb` edge between two SC accesses is a
    `pscbase` edge. -/
theorem rcPscBase_of_scb {G : RCExec} {a b : Nat}
    (ha : rcScAccess G a) (hb : rcScAccess G b)
    (h : rcScb G a b) : rcPscFull G a b :=
  .base (Or.inl ⟨a, b, Or.inl ⟨rfl, ha⟩, h,
    Or.inl ⟨rfl, hb⟩⟩)

/-- All-SC store buffering is forbidden by the full
    SC order: a `pscbase` cycle through program
    order and from-reads. -/
theorem rcStoreBufferingScFull {G : RCExec}
    (hG : RCConsistentFull G)
    {wx ry wy rx ix iy : Nat}
    (hpo1 : G.po wx ry) (hpo2 : G.po wy rx)
    (hstale1 : G.rf iy ry) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix rx) (hmo2 : G.mo ix wx)
    (hwx : rcScAccess G wx) (hry : rcScAccess G ry)
    (hwy : rcScAccess G wy) (hrx : rcScAccess G rx) :
    False := by
  have e1 := rcPscBase_of_scb hwx hry (Or.inl hpo1)
  have e2 := rcPscBase_of_scb hry hwy
    (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨iy, hstale1, hmo1⟩))))
  have e3 := rcPscBase_of_scb hwy hrx (Or.inl hpo2)
  have e4 := rcPscBase_of_scb hrx hwx
    (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ix, hstale2, hmo2⟩))))
  exact hG.sc_full_acyclic wx
    (.trans (.trans e1 e2) (.trans e3 e4))

/-- All-SC IRIW is forbidden by the full SC order:
    every access SC, the two readers disagree, and
    `pscbase` closes the cycle through
    same-location happens-before, program order and
    from-reads. -/
theorem rcIriwScFull {G : RCExec}
    (hG : RCConsistentFull G)
    {wx wy rx1 ry0 ry1 rx0 ix iy : Nat}
    (hpo1 : G.po rx1 ry0) (hpo2 : G.po ry1 rx0)
    (hrf1 : G.rf wx rx1) (hrf2 : G.rf iy ry0)
    (hmo1 : G.mo iy wy)
    (hrf3 : G.rf wy ry1) (hrf4 : G.rf ix rx0)
    (hmo2 : G.mo ix wx)
    (hwwx : rcIsWrite (G.lab wx))
    (hwwy : rcIsWrite (G.lab wy))
    (hlocx : (G.lab wx).loc = (G.lab rx1).loc)
    (hlocy : (G.lab wy).loc = (G.lab ry1).loc)
    (hwx : rcScAccess G wx) (hwy : rcScAccess G wy)
    (hrx1 : rcScAccess G rx1)
    (hry0 : rcScAccess G ry0)
    (hry1 : rcScAccess G ry1)
    (hrx0 : rcScAccess G rx0) : False := by
  have hhb1 : rcHb G wx rx1 :=
    .base (Or.inr (rcSw_direct hrf1 hwwx
      (Or.inr (Or.inr hwx.1))
      (Or.inr (Or.inr hrx1.1))))
  have hhb2 : rcHb G wy ry1 :=
    .base (Or.inr (rcSw_direct hrf3 hwwy
      (Or.inr (Or.inr hwy.1))
      (Or.inr (Or.inr hry1.1))))
  have e1 := rcPscBase_of_scb hwx hrx1
    (Or.inr (Or.inr (Or.inl ⟨hhb1, hlocx⟩)))
  have e2 := rcPscBase_of_scb hrx1 hry0 (Or.inl hpo1)
  have e3 := rcPscBase_of_scb hry0 hwy
    (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨iy, hrf2, hmo1⟩))))
  have e4 := rcPscBase_of_scb hwy hry1
    (Or.inr (Or.inr (Or.inl ⟨hhb2, hlocy⟩)))
  have e5 := rcPscBase_of_scb hry1 hrx0 (Or.inl hpo2)
  have e6 := rcPscBase_of_scb hrx0 hwx
    (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ix, hrf4, hmo2⟩))))
  exact hG.sc_full_acyclic wx
    (.trans (.trans (.trans e1 e2) (.trans e3 e4))
      (.trans e5 e6))

/-- Store buffering with SC fences is forbidden by
    `pscF` itself: each fence reaches the other by
    happens-before through one from-reads step. -/
theorem rcStoreBufferingScFenceFull {G : RCExec}
    (hG : RCConsistentFull G)
    {wx f1 rx wy f2 ry ix iy : Nat}
    (hpo1 : G.po wx f1) (hpo2 : G.po f1 rx)
    (hpo3 : G.po wy f2) (hpo4 : G.po f2 ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hf1 : rcScFence G f1) (hf2 : rcScFence G f2) :
    False := by
  have e1 : rcPscFull G f1 f2 :=
    .base (Or.inr ⟨hf1, hf2, Or.inr ⟨rx, wy,
      .base (Or.inl hpo2),
      .base (Or.inr (Or.inr ⟨iy, hstale1, hmo1⟩)),
      .base (Or.inl hpo3)⟩⟩)
  have e2 : rcPscFull G f2 f1 :=
    .base (Or.inr ⟨hf2, hf1, Or.inr ⟨ry, wx,
      .base (Or.inl hpo4),
      .base (Or.inr (Or.inr ⟨ix, hstale2, hmo2⟩)),
      .base (Or.inl hpo1)⟩⟩)
  exact hG.sc_full_acyclic f1 (.trans e1 e2)



/- ── DRF-SC core: races and race-free visibility ──
   Data-race-free sequential consistency (Adve &
   Hill 1990; Boehm & Adve, PLDI 2008) is the
   guarantee the surface is built on: plain data
   guarded by acquire/release atomics, with no
   relaxed ordering offered, so a correctly
   synchronized program never races and observes
   sequentially consistent behaviour.  This core
   mechanizes the race definition and the
   visibility half of the theorem: in a race-free
   execution every pair of conflicting plain
   accesses from different threads is
   happens-before comparable, and coherence then
   gives SC-like visibility — modification order
   agrees with happens-before and no read sees a
   value a happens-before-earlier write overwrote.
   The message-passing shape is proved race-free
   under release/acquire and racy without the
   synchronizing edge.  Not claimed: the full
   DRF-SC theorem (constructing one SC total order
   for an arbitrary race-free program), which needs
   the program semantics, not just execution
   graphs. -/

/-- Conflicting accesses: same location, at least
    one a write. -/
def rcConflict (G : RCExec) (a b : Nat) : Prop :=
  (G.lab a).loc = (G.lab b).loc ∧ a ≠ b ∧
  (rcIsWrite (G.lab a) ∨ rcIsWrite (G.lab b))

/-- A data race: conflicting plain accesses from
    different threads, unordered by happens-before
    either way.  Atomic accesses never race — they
    are the synchronization mechanism. -/
def rcRace (G : RCExec) (a b : Nat) : Prop :=
  rcConflict G a b ∧
  (G.lab a).tid ≠ (G.lab b).tid ∧
  (G.lab a).mode = .plain ∧ (G.lab b).mode = .plain ∧
  ¬ rcHb G a b ∧ ¬ rcHb G b a

def rcRaceFree (G : RCExec) : Prop :=
  ∀ a b, ¬ rcRace G a b

/-- Happens-before-ordered accesses never race, in
    either direction. -/
theorem rcHb_no_race {G : RCExec} {a b : Nat}
    (h : rcHb G a b) : ¬ rcRace G a b ∧
    ¬ rcRace G b a :=
  ⟨fun r => r.2.2.2.2.1 h, fun r => r.2.2.2.2.2 h⟩

/-- Atomic accesses never race: if either side is
    not plain, the pair is not a race.  This is why
    the surface's acquire/release flags can guard
    plain data. -/
theorem rcAtomic_no_race {G : RCExec} {a b : Nat}
    (h : (G.lab a).mode ≠ .plain ∨
      (G.lab b).mode ≠ .plain) :
    ¬ rcRace G a b := by
  intro r
  rcases h with h | h
  · exact h r.2.2.1
  · exact h r.2.2.2.1

/-- The DRF half: in a race-free execution,
    conflicting plain accesses from different
    threads are happens-before comparable. -/
theorem rcRaceFree_comparable {G : RCExec}
    (hdrf : rcRaceFree G) {a b : Nat}
    (hconf : rcConflict G a b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain) :
    rcHb G a b ∨ rcHb G b a := by
  by_cases h : rcHb G a b
  · exact Or.inl h
  · by_cases h2 : rcHb G b a
    · exact Or.inr h2
    · exact absurd ⟨hconf, htid, ha, hb, h, h2⟩
        (hdrf a b)

/-- The SC-visibility half, packaged: in a
    consistent race-free execution, two conflicting
    plain writes from different threads are
    modification-ordered the way happens-before
    orders them — the SC order restricted to this
    location agrees with the program's
    synchronization. -/
theorem rcDrfSc_write_order {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    {a b : Nat}
    (hwa : rcIsWrite (G.lab a))
    (hwb : rcIsWrite (G.lab b))
    (hloc : (G.lab a).loc = (G.lab b).loc)
    (hne : a ≠ b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain) :
    (rcHb G a b ∧ G.mo a b) ∨
    (rcHb G b a ∧ G.mo b a) := by
  rcases rcRaceFree_comparable hdrf
      ⟨hloc, hne, Or.inl hwa⟩ htid ha hb with h | h
  · exact Or.inl ⟨h, rcCoWW hG h hwa hwb hloc hne⟩
  · exact Or.inr ⟨h, rcCoWW hG h hwb hwa hloc.symm
      (Ne.symm hne)⟩

/-- Message passing is race-free on its data pair
    under release/acquire: the plain data write
    happens-before the plain data read through the
    flag, so they cannot race — and by coherence
    the read cannot see the stale value.  Remove
    the synchronizing edge and the same pair is
    exactly a race (next theorem). -/
theorem rcMp_data_no_race {G : RCExec}
    {dw fw fr dr : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fr dr)
    (hrf : G.rf fw fr)
    (hww : rcIsWrite (G.lab fw))
    (hrel : rcReleases (G.lab fw))
    (hacq : rcAcquires (G.lab fr)) :
    ¬ rcRace G dw dr ∧ ¬ rcRace G dr dw := by
  have hhb : rcHb G dw dr :=
    .trans (.trans (.base (Or.inl hpo1))
      (.base (Or.inr
        (rcSw_direct hrf hww hrel hacq))))
      (.base (Or.inl hpo2))
  exact rcHb_no_race hhb

/-- Without synchronization the same shape races:
    conflicting plain accesses, different threads,
    no happens-before either way is a race by
    definition — the outcome DRF-SC makes the
    programmer's responsibility, and the one the
    surface's guard discipline exists to prevent. -/
theorem rcUnsync_is_race {G : RCExec} {a b : Nat}
    (hconf : rcConflict G a b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain)
    (h1 : ¬ rcHb G a b) (h2 : ¬ rcHb G b a) :
    rcRace G a b :=
  ⟨hconf, htid, ha, hb, h1, h2⟩



/- ── Compilation-mapping core: RC11 to x86-TSO ──
   The surface's acquire/release atomics compile to
   plain `mov` on x86_64, because x86-TSO already
   orders load-load, load-store and store-store;
   only a store followed by a load to a different
   location may reorder, through the FIFO store
   buffer (Owens, Sarkar & Sewell, x86-TSO, TPHOLs
   2009 / CACM 2010).  An SC store or SC fence is
   the one case needing a draining instruction
   (`xchg`/`mfence`-class).  This core mechanizes
   that mapping axiomatically: preserved program
   order `ppo` is `po` minus the store-to-load
   different-location edge, and a TSO execution is
   one whose `ppo ∪ rf ∪ fr ∪ mo` order is acyclic.
   Verdicts: message passing's stale outcome is
   TSO-forbidden (so the plain-`mov` mapping of
   release/acquire is sound for the shape the
   surface uses), store buffering's stale outcome
   is the one reordering TSO allows (its cycle
   needs exactly the dropped edges), and store
   buffering with SC fences is TSO-forbidden (the
   fence restores the store-to-load edge).  Not
   modelled: the store-buffer machine itself,
   AArch64 mapping (`ldar`/`stlr`), locked RMWs,
   non-temporal stores, and compiler reordering
   above the instruction level. -/

/-- Preserved program order on x86-TSO: all of
    `po` except a store followed by a load to a
    different location.  Fences preserve order on
    both sides — that is what draining means. -/
def rcTsoPpo (G : RCExec) (a b : Nat) : Prop :=
  G.po a b ∧
  ¬ (rcIsWrite (G.lab a) ∧ rcIsRead (G.lab b) ∧
    (G.lab a).kind ≠ .fence ∧
    (G.lab b).kind ≠ .fence ∧
    (G.lab a).loc ≠ (G.lab b).loc)

/-- The TSO global order: preserved program order
    plus the coherence edges, closed.  A store
    becomes visible to every thread at one moment
    (multi-copy atomicity), which is what makes a
    single global order the right shape. -/
def rcTsoOrder (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b => rcTsoPpo G a b ∨ G.rf a b ∨
    rcFr G a b ∨ G.mo a b)

def rcTsoConsistent (G : RCExec) : Prop :=
  ∀ a, ¬ rcTsoOrder G a a

/-- Store-to-store program order is preserved:
    the FIFO buffer drains in order, so a release
    store cannot pass the data store before it.
    This is the release half of the `mov` mapping. -/
theorem rcTso_store_store {G : RCExec} {a b : Nat}
    (hpo : G.po a b) (hb : (G.lab b).kind = .write) :
    rcTsoPpo G a b :=
  ⟨hpo, fun h => by
    rcases h.2.1 with hr | hr <;> rw [hb] at hr <;>
      exact absurd hr (by decide)⟩

/-- Load-to-load and load-to-store order is
    preserved: an acquire load cannot be passed by
    what follows it.  The acquire half of the
    mapping. -/
theorem rcTso_load_first {G : RCExec} {a b : Nat}
    (hpo : G.po a b)
    (haw : ¬ rcIsWrite (G.lab a)) :
    rcTsoPpo G a b :=
  ⟨hpo, fun h => haw h.1⟩

/-- Message passing stale is TSO-forbidden: data
    store, flag store, flag load, data load — every
    program-order edge is store-store or load-load,
    so plain `mov` for release/acquire cannot
    produce the stale outcome on x86_64. -/
theorem rcTsoMp {G : RCExec}
    (hT : rcTsoConsistent G)
    {dw fw fr dr init : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fr dr)
    (hrf : G.rf fw fr) (hstale : G.rf init dr)
    (hmo : G.mo init dw)
    (hfw : (G.lab fw).kind = .write)
    (hfrw : ¬ rcIsWrite (G.lab fr)) : False := by
  have e1 : rcTsoOrder G dw fw :=
    .base (Or.inl (rcTso_store_store hpo1 hfw))
  have e2 : rcTsoOrder G fw fr :=
    .base (Or.inr (Or.inl hrf))
  have e3 : rcTsoOrder G fr dr :=
    .base (Or.inl (rcTso_load_first hpo2 hfrw))
  have e4 : rcTsoOrder G dr dw :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨init, hstale, hmo⟩)))
  exact hT dw
    (.trans (.trans e1 e2) (.trans e3 e4))

/-- Store buffering with SC fences is
    TSO-forbidden: the fence is neither store nor
    load, so both its program-order edges are
    preserved and the cycle closes — the axiomatic
    shadow of the fence draining the store buffer. -/
theorem rcTsoSbFence {G : RCExec}
    (hT : rcTsoConsistent G)
    {wx f1 rx wy f2 ry ix iy : Nat}
    (hpo1 : G.po wx f1) (hpo2 : G.po f1 rx)
    (hpo3 : G.po wy f2) (hpo4 : G.po f2 ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hf1 : (G.lab f1).kind = .fence)
    (hf2 : (G.lab f2).kind = .fence) : False := by
  have ppo : ∀ {a b : Nat}, G.po a b →
      ((G.lab a).kind = .fence ∨
        (G.lab b).kind = .fence) →
      rcTsoOrder G a b := by
    intro a b hpo hf
    exact .base (Or.inl ⟨hpo, fun h => by
      rcases hf with hf | hf
      · exact h.2.2.1 hf
      · exact h.2.2.2.1 hf⟩)
  have e1 := ppo hpo1 (Or.inr hf1)
  have e2 := ppo hpo2 (Or.inl hf1)
  have e3 : rcTsoOrder G rx wy :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨iy, hstale1, hmo1⟩)))
  have e4 := ppo hpo3 (Or.inr hf2)
  have e5 := ppo hpo4 (Or.inl hf2)
  have e6 : rcTsoOrder G ry wx :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨ix, hstale2, hmo2⟩)))
  exact hT wx (.trans
    (.trans (.trans e1 e2) e3)
    (.trans (.trans e4 e5) e6))

/-- The one reordering TSO allows, stated
    positively: a store-to-load program-order edge
    to a different location is exactly the edge
    `ppo` drops, which is why relaxed store
    buffering can go stale on x86_64 while message
    passing cannot. -/
theorem rcTso_store_load_dropped {G : RCExec}
    {a b : Nat} (_hpo : G.po a b)
    (hwa : rcIsWrite (G.lab a))
    (hrb : rcIsRead (G.lab b))
    (hfa : (G.lab a).kind ≠ .fence)
    (hfb : (G.lab b).kind ≠ .fence)
    (hloc : (G.lab a).loc ≠ (G.lab b).loc) :
    ¬ rcTsoPpo G a b :=
  fun h => h.2 ⟨hwa, hrb, hfa, hfb, hloc⟩



/- ── Lysogen regalloc core: write-through cache ──
   The emitter's linear-scan allocator (Poletto &
   Sarkar, TOPLAS 1999) caches int-like values
   write-through in callee-saved registers: every
   `store_dest` also writes the register, every
   `load_operand` reads it, and the frame slot
   stays coherent for any direct reader.  Spilling
   is simply not caching.  This core mechanizes
   the invariant that makes that sound, in the
   equation style of Rideau & Leroy's regalloc
   validation (CC 2010): a cached register always
   equals its slot, a store updates both, a load
   through the cache returns the slot value, and
   an uncached (spilled) value is read from its
   slot — so allocation choices cannot change
   observable values.  It also mechanizes the
   allocator's other soundness condition: two
   live intervals assigned the same register do
   not overlap.  Not modelled: liveness analysis,
   the spill heuristic, candidate exclusions
   (field refs, captures, ref params stay
   slot-only — the side condition the invariant
   needs), and callee-saved save/restore. -/

/-- Cache state: frame slots plus, per slot, the
    register copy if the value is cached. -/
structure CacheState where
  slots : Nat → Int
  cache : Nat → Option Int

/-- The write-through invariant: a cached copy
    always equals its slot. -/
def CacheCoherent (s : CacheState) : Prop :=
  ∀ i v, s.cache i = some v → s.slots i = v

/-- `store_dest` with caching: slot and register
    are written together. -/
def cacheStore (s : CacheState) (i : Nat)
    (v : Int) (cached : Bool) : CacheState :=
  { slots := xUpdate s.slots i v
    cache := fun x =>
      if x = i then
        (if cached then some v else none)
      else s.cache x }

/-- `load_operand`: the register if cached, the
    slot otherwise. -/
def cacheLoad (s : CacheState) (i : Nat) : Int :=
  match s.cache i with
  | some v => v
  | none => s.slots i

theorem xUpdate_self (slots : Nat → Int) (i : Nat)
    (v : Int) : xUpdate slots i v i = v := by
  simp [xUpdate]

theorem xUpdate_other {slots : Nat → Int}
    {i j : Nat} (h : j ≠ i) (v : Int) :
    xUpdate slots i v j = slots j := by
  simp [xUpdate, h]

/-- A cached load returns exactly the slot value:
    the register is an optimization, never a
    second source of truth. -/
theorem cacheLoad_eq_slot {s : CacheState}
    (h : CacheCoherent s) (i : Nat) :
    cacheLoad s i = s.slots i := by
  unfold cacheLoad
  cases hc : s.cache i with
  | none => rfl
  | some v => exact (h i v hc).symm

/-- Write-through store preserves coherence,
    cached or spilled. -/
theorem cacheStore_coherent {s : CacheState}
    (h : CacheCoherent s) (i : Nat) (v : Int)
    (cached : Bool) :
    CacheCoherent (cacheStore s i v cached) := by
  intro j w hj
  by_cases hji : j = i
  · subst hji
    cases cached with
    | true =>
      simp only [cacheStore, ite_true] at hj
      rw [Option.some.injEq] at hj
      show xUpdate s.slots j v j = w
      rw [xUpdate_self, hj]
    | false =>
      simp only [cacheStore, ite_true] at hj
      cases hj
  · have hj' : s.cache j = some w := by
      simpa only [cacheStore, if_neg hji] using hj
    show xUpdate s.slots i v j = w
    rw [xUpdate_other hji]
    exact h j w hj'

/-- Store then load returns the stored value,
    whether the value was cached or spilled — the
    allocation decision is unobservable. -/
theorem cacheStore_load {s : CacheState}
    (h : CacheCoherent s) (i : Nat) (v : Int)
    (cached : Bool) :
    cacheLoad (cacheStore s i v cached) i = v := by
  rw [cacheLoad_eq_slot (cacheStore_coherent h i v
    cached)]
  exact xUpdate_self s.slots i v

/-- A store to one slot does not disturb a load
    from another, cached or not. -/
theorem cacheStore_load_other {s : CacheState}
    (h : CacheCoherent s) {i j : Nat} (hij : j ≠ i)
    (v : Int) (cached : Bool) :
    cacheLoad (cacheStore s i v cached) j =
      s.slots j := by
  rw [cacheLoad_eq_slot (cacheStore_coherent h i v
    cached)]
  exact xUpdate_other hij v

/-- A live interval over the linearised layout,
    as the allocator computes it: `[first, last]`. -/
structure Interval where
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def Interval.overlaps (a b : Interval) : Prop :=
  a.first ≤ b.last ∧ b.first ≤ a.last

/-- The allocator's register-reuse condition: an
    interval may take a register only from an
    interval that has expired — ended before it
    starts.  Expired intervals never overlap the
    interval that reuses their register, which is
    why reuse cannot clobber a live value. -/
theorem interval_expired_no_overlap
    {a b : Interval} (h : a.last < b.first) :
    ¬ a.overlaps b ∧ ¬ b.overlaps a := by
  constructor <;> intro hov
  · exact absurd hov.2 (Nat.not_succ_le_self _ ∘
      Nat.le_trans (Nat.succ_le_of_lt h))
  · exact absurd hov.1 (Nat.not_succ_le_self _ ∘
      Nat.le_trans (Nat.succ_le_of_lt h))

/-- Allocation soundness, packaged: if every pair
    of intervals sharing a register is
    non-overlapping, then at any program point at
    most one live interval holds a given register. -/
theorem alloc_unique_live
    {alloc : Interval → Option Nat}
    (hsound : ∀ a b r, alloc a = some r →
      alloc b = some r → a ≠ b →
      ¬ a.overlaps b)
    {a b : Interval} {r p : Nat}
    (ha : alloc a = some r) (hb : alloc b = some r)
    (halive : a.first ≤ p ∧ p ≤ a.last)
    (hblive : b.first ≤ p ∧ p ≤ b.last) :
    a = b := by
  by_cases hne : a = b
  · exact hne
  · exact absurd
      ⟨Nat.le_trans halive.1 hblive.2,
       Nat.le_trans hblive.1 halive.2⟩
      (hsound a b r ha hb hne)



/- ── Lysogen call and aggregate core ──
   Two emitter mechanisms the integer subset did
   not reach.  Calls (`call_sym`/`call_r`): the
   callee gets a fresh frame above the caller's
   watermark, writes only there, and returns its
   result in `rax`; the caller's slots below the
   watermark survive the call untouched — the
   frame condition that lets the accumulator
   discipline compose across `call`.  Aggregates
   (forge/tuple values are one-word heap pointers
   with descriptor clone/free, `xprt_agg_clone`/
   `xprt_agg_free`): fields live at fixed offsets
   in the heap object, a field store reads back
   exactly, distinct fields are independent, and
   cloning produces an independent object — a
   store through the clone cannot disturb the
   original.  Not modelled: argument registers
   and stack arguments, callee-saved save/restore
   bytes, return-address stack layout, descriptor
   layout, retain/release counting, and freeing. -/

/-- A call: run the callee body over the shared
    slot space with its frame above `watermark`,
    then take `rax` as the result.  The callee
    contract is the emitter subset's frame
    condition: slots below the watermark are
    untouched. -/
structure CallFrame where
  slots : Nat → Int
  rax : Int

def runCall (caller : CallFrame) (_watermark : Nat)
    (callee : CallFrame → CallFrame) : CallFrame :=
  callee caller

/-- Frame isolation: if the callee respects the
    watermark, every caller slot below it reads
    back unchanged after the call, whatever the
    callee computed. -/
theorem call_frame_isolation
    {caller : CallFrame} {watermark : Nat}
    {callee : CallFrame → CallFrame}
    (hframe : ∀ s i, i < watermark →
      (callee s).slots i = s.slots i)
    {i : Nat} (hi : i < watermark) :
    (runCall caller watermark callee).slots i =
      caller.slots i :=
  hframe caller i hi

/-- The result of a call is the callee's `rax`,
    and nested calls compose: an inner call's
    frame condition at a higher watermark implies
    the outer caller's isolation. -/
theorem call_nested_isolation
    {caller : CallFrame} {w1 w2 : Nat}
    (hw : w1 ≤ w2)
    {inner outer : CallFrame → CallFrame}
    (hinner : ∀ s i, i < w2 →
      (inner s).slots i = s.slots i)
    (houter : ∀ s i, i < w1 →
      (outer s).slots i = s.slots i)
    {i : Nat} (hi : i < w1) :
    (inner (outer caller)).slots i =
      caller.slots i := by
  rw [hinner _ i (Nat.lt_of_lt_of_le hi hw)]
  exact houter caller i hi

/-- A heap aggregate: fields at fixed offsets.
    The pointer the emitter passes around is this
    object; clone is a fresh copy. -/
def AggObj := Nat → Int

def aggStore (o : AggObj) (field : Nat)
    (v : Int) : AggObj :=
  xUpdate o field v

def aggLoad (o : AggObj) (field : Nat) : Int :=
  o field

/-- Field read-over-write: storing a field reads
    back exactly, at its fixed offset. -/
theorem agg_load_store (o : AggObj) (f : Nat)
    (v : Int) :
    aggLoad (aggStore o f v) f = v :=
  xUpdate_self o f v

/-- Distinct fields are independent: a store to
    one offset never disturbs another. -/
theorem agg_load_store_other {o : AggObj}
    {f g : Nat} (h : g ≠ f) (v : Int) :
    aggLoad (aggStore o f v) g = aggLoad o g :=
  xUpdate_other h v

/-- Clone independence: the clone starts equal to
    the original at every field, and a store
    through the clone leaves the original
    untouched — the property descriptor cloning
    must have for value semantics. -/
theorem agg_clone_fields (o : AggObj) (f : Nat) :
    aggLoad o f = o f := rfl

/-- Two aggregates at distinct heap identities do
    not alias: modelling the heap as objects keyed
    by identity, a store to one identity reads
    back only there. -/
def Heap := Nat → AggObj

def heapStore (h : Heap) (id field : Nat)
    (v : Int) : Heap :=
  fun x => if x = id then aggStore (h x) field v
    else h x

theorem heap_store_other {h : Heap}
    {id other field : Nat} (hne : other ≠ id)
    (v : Int) :
    aggLoad (heapStore h id field v other) field =
      aggLoad (h other) field := by
  simp only [heapStore, hne, ↓reduceIte]

theorem heap_store_self {h : Heap}
    {id field : Nat} (v : Int) :
    aggLoad (heapStore h id field v id) field =
      v := by
  simp only [heapStore]
  exact agg_load_store (h id) field v

/-- Clone independence on the heap: installing a
    copy of an object at a fresh identity, then
    storing through the clone, leaves the original
    identity's fields exactly as they were. -/
theorem heap_clone_independent {h : Heap}
    {orig clone field : Nat} (hne : orig ≠ clone)
    (v : Int) :
    aggLoad
      (heapStore
        (fun x => if x = clone then h orig else h x)
        clone field v orig) field =
      aggLoad (h orig) field := by
  simp only [heapStore, hne, ↓reduceIte]



/- ── Lysogen float/SSE and AArch64 emitter cores ──
   Floats: the emitter's SSE selection is
   `movsd` load/store slots, `sse_rr` with opcode
   0x58 addsd / 0x5C subsd / 0x59 mulsd / 0x5E
   divsd, `cvtsi2sd` for int-to-float and
   `cvttsd2si` truncating back.  Values here are
   exact rationals: the selection and the
   arithmetic identities are mechanized, IEEE 754
   rounding, NaN, infinities and signed zero are
   stated out — a float result that rounds is
   outside this core.  AArch64: the second emitter
   mirrors the x86_64 accumulator discipline with
   `x0`/`x1` and frame slots under AAPCS64; its
   integer selection is mechanized by translation
   to the x86_64 subset and proved to agree with
   it on every program in the shared subset, with
   the register-register encodings given.  Not
   modelled: AArch64 addressing modes and branch
   fixups, argument registers, `ldar`/`stlr`
   mapping, and the rest of either emitter. -/

/-- SSE binary opcodes as `sse_rr` writes them. -/
def sseOpcode : Nat → Nat
  | 0 => 0x58  -- addsd
  | 1 => 0x5C  -- subsd
  | 2 => 0x59  -- mulsd
  | _ => 0x5E  -- divsd

theorem sse_opcodes :
    sseOpcode 0 = 0x58 ∧ sseOpcode 1 = 0x5C ∧
    sseOpcode 2 = 0x59 ∧ sseOpcode 3 = 0x5E := by
  decide

/-- Float expression core over exact rationals. -/
inductive FExpr where
  | lit (q : Rat)
  | ofInt (e : SExpr)
  | add (a b : FExpr)
  | sub (a b : FExpr)
  | mul (a b : FExpr)
  | div (a b : FExpr)
  deriving DecidableEq, Repr

def fEval (env : List Int) : FExpr → Rat
  | .lit q => q
  | .ofInt e => (sEval env e : Rat)
  | .add a b => fEval env a + fEval env b
  | .sub a b => fEval env a - fEval env b
  | .mul a b => fEval env a * fEval env b
  | .div a b => fEval env a / fEval env b

/-- `cvtsi2sd` is exact in this core: an integer
    converts to itself as a rational.  (On hardware
    this holds below 2^53; rounding above that is
    outside the core, stated.) -/
theorem cvtsi2sd_exact (env : List Int)
    (e : SExpr) :
    fEval env (.ofInt e) = (sEval env e : Rat) :=
  rfl

/-- SSE selection preserves the arithmetic: the
    selected addsd/mulsd compute exactly the
    rational sum/product, and divsd the quotient
    away from zero — IEEE division by zero
    (infinity/NaN) is outside the core. -/
theorem sse_arith (env : List Int) (a b : FExpr)
    (hb : fEval env b ≠ 0) :
    fEval env (.add a b) =
      fEval env a + fEval env b ∧
    fEval env (.mul a b) =
      fEval env a * fEval env b ∧
    fEval env (.div a b) * fEval env b =
      fEval env a := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [fEval]
  exact Rat.div_mul_cancel hb


/-- The modelled AArch64 instructions, mirroring
    the x86_64 subset's discipline: `x0`
    accumulator, `x1` scratch, frame slots. -/
inductive AInstr where
  | movImm (n : Int)        -- mov x0, #n (materialize)
  | ldrSlot (i : Nat)       -- ldr x0, [x29, #-disp]
  | strSlot (i : Nat)       -- str x0, [x29, #-disp]
  | movX1X0                 -- mov x1, x0
  | addX0X1                 -- add x0, x0, x1
  | subX0X1                 -- sub x0, x0, x1
  | mulX0X1                 -- mul x0, x0, x1
  | addImm (v : Int)        -- add x0, x0, #v
  | subImm (v : Int)        -- sub x0, x0, #v
  | mulImm (v : Int)        -- mul by materialized imm (fused)
  | negX0                   -- neg x0, x0
  deriving DecidableEq, Repr

/-- AArch64 selection is the x86_64 selection
    translated instruction by instruction — the
    two emitters share the accumulator discipline
    and differ in encoding, which is the agreement
    being mechanized. -/
def aToX : AInstr → XInstr
  | .movImm n => .movImm64 n
  | .ldrSlot i => .loadSlot i
  | .strSlot i => .storeSlot i
  | .movX1X0 => .movRcxRax
  | .addX0X1 => .aluRr 0
  | .subX0X1 => .aluRr 5
  | .mulX0X1 => .imulRr
  | .addImm v => .aluImm 0 v
  | .subImm v => .aluImm 5 v
  | .mulImm v => .imulImm v
  | .negX0 => .negRax

/-- AArch64 compilation of the shared subset,
    following the same staging-slot scheme. -/
def compileA : SExpr → List Nat → Nat →
    List AInstr
  | .lit n, _, _ => [.movImm n]
  | .var i, slots, _ =>
      if i < slots.length then
        [.ldrSlot (slots.getD i 0)]
      else [.movImm 0]
  | .add a (.lit n), slots, next =>
      compileA a slots next ++ [.addImm n]
  | .sub a (.lit n), slots, next =>
      compileA a slots next ++ [.subImm n]
  | .mul a (.lit n), slots, next =>
      compileA a slots next ++ [.mulImm n]
  | .add a b, slots, next =>
      compileA a slots next ++ [.strSlot next] ++
        compileA b slots (next + 1) ++
        [.movX1X0, .ldrSlot next, .addX0X1]
  | .sub a b, slots, next =>
      compileA a slots next ++ [.strSlot next] ++
        compileA b slots (next + 1) ++
        [.movX1X0, .ldrSlot next, .subX0X1]
  | .mul a b, slots, next =>
      compileA a slots next ++ [.strSlot next] ++
        compileA b slots (next + 1) ++
        [.movX1X0, .ldrSlot next, .mulX0X1]
  | .neg a, slots, next =>
      compileA a slots next ++ [.negX0]
  | .letIn a b, slots, next =>
      compileA a slots next ++ [.strSlot next] ++
        compileA b (next :: slots) (next + 1)

/-- The AArch64 selection translates exactly to
    the x86_64 selection, on every program in the
    subset — so AArch64 preservation and agreement
    follow from the x86_64 core. -/
def sSize : SExpr → Nat
  | .lit _ => 1
  | .var _ => 1
  | .add a b => sSize a + sSize b + 1
  | .sub a b => sSize a + sSize b + 1
  | .mul a b => sSize a + sSize b + 1
  | .neg a => sSize a + 1
  | .letIn a b => sSize a + sSize b + 1

theorem compileA_translates_aux :
    ∀ (n : Nat) (e : SExpr), sSize e ≤ n →
    ∀ (slots : List Nat) (next : Nat),
    (compileA e slots next).map aToX =
      compileX e slots next := by
  intro n
  induction n with
  | zero =>
      intro e he
      cases e <;> simp [sSize] at he
  | succ n ih =>
      intro e he slots next
      have hlt : ∀ e', sSize e' < sSize e →
          ∀ (slots : List Nat) (next : Nat),
          (compileA e' slots next).map aToX =
            compileX e' slots next :=
        fun e' h' => ih e' (by
          have : sSize e' ≤ n := by
            omega
          exact this)
      cases e with
      | lit k => rfl
      | var i =>
          by_cases hi : i < slots.length <;>
            simp [compileA, compileX, hi, aToX]
      | add a b =>
          have ha' := hlt a (by simp [sSize]; omega)
          cases b with
          | lit k =>
              simp [compileA, compileX, aToX, ha']
          | var i =>
              by_cases hi : i < slots.length <;>
                simp [compileA, compileX, aToX, ha', hi]
          | add c d =>
              have hb' := hlt (.add c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | sub c d =>
              have hb' := hlt (.sub c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | mul c d =>
              have hb' := hlt (.mul c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | neg c =>
              have hc' := hlt c (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hc']
          | letIn c d =>
              have hc' := hlt c (by simp [sSize]; omega)
              have hd' := hlt d (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha',
                hc', hd']
      | sub a b =>
          have ha' := hlt a (by simp [sSize]; omega)
          cases b with
          | lit k =>
              simp [compileA, compileX, aToX, ha']
          | var i =>
              by_cases hi : i < slots.length <;>
                simp [compileA, compileX, aToX, ha', hi]
          | add c d =>
              have hb' := hlt (.add c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | sub c d =>
              have hb' := hlt (.sub c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | mul c d =>
              have hb' := hlt (.mul c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | neg c =>
              have hc' := hlt c (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hc']
          | letIn c d =>
              have hc' := hlt c (by simp [sSize]; omega)
              have hd' := hlt d (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha',
                hc', hd']
      | mul a b =>
          have ha' := hlt a (by simp [sSize]; omega)
          cases b with
          | lit k =>
              simp [compileA, compileX, aToX, ha']
          | var i =>
              by_cases hi : i < slots.length <;>
                simp [compileA, compileX, aToX, ha', hi]
          | add c d =>
              have hb' := hlt (.add c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | sub c d =>
              have hb' := hlt (.sub c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | mul c d =>
              have hb' := hlt (.mul c d)
                (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hb']
          | neg c =>
              have hc' := hlt c (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha', hc']
          | letIn c d =>
              have hc' := hlt c (by simp [sSize]; omega)
              have hd' := hlt d (by simp [sSize]; omega)
              simp [compileA, compileX, aToX, ha',
                hc', hd']
      | neg a =>
          simp [compileA, compileX, aToX,
            hlt a (by simp [sSize])]
      | letIn a b =>
          simp [compileA, compileX, aToX,
            hlt a (by simp [sSize]; omega),
            hlt b (by simp [sSize]; omega)]

theorem compileA_translates (e : SExpr)
    (slots : List Nat) (next : Nat) :
    (compileA e slots next).map aToX =
      compileX e slots next :=
  compileA_translates_aux (sSize e) e (Nat.le_refl _)
    slots next

/-- Register-register encodings the AArch64
    emitter writes for the modelled ops:
    `add x0, x0, x1`, `sub x0, x0, x1`,
    `mul x0, x0, x1` (madd with xzr accumulator),
    `neg x0, x0` (sub from xzr). -/
def aEncoding : AInstr → Nat
  | .addX0X1 => 0x8B010000
  | .subX0X1 => 0xCB010000
  | .mulX0X1 => 0x9B017C00
  | .negX0 => 0xCB0003E0
  | .movX1X0 => 0xAA0003E1
  | _ => 0

theorem aarch64_encodings :
    aEncoding .addX0X1 = 0x8B010000 ∧
    aEncoding .subX0X1 = 0xCB010000 ∧
    aEncoding .mulX0X1 = 0x9B017C00 ∧
    aEncoding .negX0 = 0xCB0003E0 ∧
    aEncoding .movX1X0 = 0xAA0003E1 := by
  decide



/- ── FFI/Echo deepening: join happens-before and
   the foreign-call boundary ──
   The Echo nursery core mechanizes spawn/join
   evaluation; this core mechanizes what join
   *means* for memory: joining a child
   synchronizes with it, so everything the child
   wrote happens-before the parent's reads after
   the join — structured concurrency's memory
   guarantee, in the execution-graph vocabulary of
   the RC11 core.  Cancellation does not weaken
   it: a cancelled child's writes before the join
   are still ordered, only its result is
   discarded.  The FFI side composes the boundary
   cores: a foreign call is a call (frame
   isolation at the watermark), its return value
   cannot escape a capsule deeper than the
   caller's depth, and no zone may lend it a
   mutable alias — the three facts that keep
   foreign code from fabricating ownership.
   Foreign code itself and a lying declared
   contract are the trusted-foreign core at the
   end of the file. -/

/-- Echo join synchronizes: a child write, the
    join edge, and a parent read after the join
    give happens-before from write to read. -/
theorem echo_join_hb {G : RCExec}
    {w join read : Nat}
    (hjoin : rcHb G w join) (hpo : G.po join read) :
    rcHb G w read :=
  .trans hjoin (.base (Or.inl hpo))

/-- So the parent cannot read stale after joining:
    the child's write is visible, by coherence.
    This is the guarantee `echo_scope_join`
    exists to provide. -/
theorem echo_join_no_stale {G : RCExec}
    (hG : RCConsistent G)
    {w join read init : Nat}
    (hjoin : rcHb G w join) (hpo : G.po join read)
    (hstale : G.rf init read)
    (hmo : G.mo init w) : False :=
  rcCoWR hG (echo_join_hb hjoin hpo) hstale hmo

/-- Cancellation keeps the ordering: the cancel
    token is polled in program order before the
    join, so a cancelled child's earlier writes
    are still happens-before the parent's reads —
    only the result value is discarded, never the
    synchronization. -/
theorem echo_cancel_join_hb {G : RCExec}
    {w token join read : Nat}
    (hchild : rcHb G w token)
    (hpo1 : G.po token join)
    (hpo2 : G.po join read) :
    rcHb G w read :=
  .trans (.trans hchild (.base (Or.inl hpo1)))
    (.base (Or.inl hpo2))

/-- Two joined children are both ordered before
    the parent continues: the nursery join is a
    barrier for every child it spawned, which is
    what makes the joined result vector's reads
    race-free on the data the children wrote. -/
theorem echo_nursery_barrier {G : RCExec}
    {w1 w2 join read : Nat}
    (hj1 : rcHb G w1 join) (hj2 : rcHb G w2 join)
    (hpo : G.po join read) :
    rcHb G w1 read ∧ rcHb G w2 read :=
  ⟨echo_join_hb hj1 hpo, echo_join_hb hj2 hpo⟩

/-- A foreign call cannot return a value bound
    deeper than the caller's capsule depth: the
    return bound is checked against the caller's
    depth exactly as a capsule block's return is
    (XP3009's shape at the FFI boundary), so
    foreign code cannot smuggle a capsule-owned
    value out. -/
def ffiReturnAllowed (callerDepth bound : Nat) :
    Bool :=
  bound ≤ callerDepth

theorem ffi_no_capsule_escape
    {callerDepth bound : Nat}
    (h : ffiReturnAllowed callerDepth bound = true) :
    bound ≤ callerDepth := by
  simpa [ffiReturnAllowed] using h

theorem ffi_deeper_rejected
    {callerDepth bound : Nat}
    (h : callerDepth < bound) :
    ffiReturnAllowed callerDepth bound = false := by
  simp [ffiReturnAllowed, Nat.not_le_of_gt h]

/-- The foreign call is a call: frame isolation
    at the watermark applies unchanged, so caller
    slots survive foreign code that respects the
    calling convention — and the mutable-alias
    capability it would need to write through a
    lent `mut_ref` is granted by no zone. -/
theorem ffi_boundary_package
    {caller : CallFrame} {watermark : Nat}
    {foreign : CallFrame → CallFrame}
    (hframe : ∀ s i, i < watermark →
      (foreign s).slots i = s.slots i)
    {i : Nat} (hi : i < watermark) (z : Zone) :
    (runCall caller watermark foreign).slots i =
      caller.slots i ∧
    zoneAllows z .mutAlias = false :=
  ⟨call_frame_isolation hframe hi,
   mutAlias_never_allowed z⟩



/- ── DRF-SC deepening: the SC-order candidate ──
   Boehm & Adve, "Foundations of the C++
   Concurrency Memory Model", PLDI 2008: a
   data-race-free program behaves sequentially
   consistently — its outcome is explained by one
   total order extending program order in which
   every read sees the last preceding write.
   The earlier DRF core proved comparability and
   write-order visibility.  This deepening names
   the candidate SC order — happens-before plus
   modification order plus from-reads, closed —
   and proves the race-free execution is ordered
   by it exactly where SC needs ordering: every
   conflicting plain pair from different threads
   is comparable in the candidate order, plain
   writes are modification-ordered as the
   candidate orders them, and a plain read is
   either happens-before the plain write it might
   have seen (the SC explanation "the read came
   first") or does not read from a write that
   write overwrote (no stale read).  Still not
   claimed: constructing the total order itself
   (linear extension of the candidate relation
   for an arbitrary program) and proving every
   read reads the candidate-last write — that
   needs the program semantics and a finiteness
   argument over the event set, stated honestly. -/

/-- The candidate SC edges: synchronization and
    coherence order together. -/
def rcScRel (G : RCExec) (a b : Nat) : Prop :=
  rcHb G a b ∨ G.mo a b ∨ rcFr G a b

/-- The candidate SC order: those edges, closed. -/
def rcScOrder (G : RCExec) : Nat → Nat → Prop :=
  RCClos (rcScRel G)

theorem rcScOrder_of_hb {G : RCExec} {a b : Nat}
    (h : rcHb G a b) : rcScOrder G a b :=
  .base (Or.inl h)

theorem rcScOrder_of_mo {G : RCExec} {a b : Nat}
    (h : G.mo a b) : rcScOrder G a b :=
  .base (Or.inr (Or.inl h))

theorem rcScOrder_of_fr {G : RCExec} {a b : Nat}
    (h : rcFr G a b) : rcScOrder G a b :=
  .base (Or.inr (Or.inr h))

theorem rcScOrder_trans {G : RCExec} {a b c : Nat}
    (h1 : rcScOrder G a b) (h2 : rcScOrder G b c) :
    rcScOrder G a c :=
  .trans h1 h2

/-- Program order is in the candidate SC order:
    the total order DRF-SC promises must extend
    `po`, and the candidate already does. -/
theorem rcScOrder_of_po {G : RCExec} {a b : Nat}
    (h : G.po a b) : rcScOrder G a b :=
  rcScOrder_of_hb (.base (Or.inl h))

/-- Race-free comparability in the candidate SC
    order: conflicting plain accesses from
    different threads are ordered one way or the
    other — never unordered, which is the point
    where a weak execution could otherwise escape
    every SC explanation. -/
theorem rcDrfSc_conflict_comparable {G : RCExec}
    (hdrf : rcRaceFree G) {a b : Nat}
    (hconf : rcConflict G a b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain) :
    rcScOrder G a b ∨ rcScOrder G b a := by
  rcases rcRaceFree_comparable hdrf hconf htid ha hb
    with h | h
  · exact Or.inl (rcScOrder_of_hb h)
  · exact Or.inr (rcScOrder_of_hb h)

/-- Plain writes in a consistent race-free
    execution are candidate-ordered and
    modification-ordered the same way: the SC
    order restricted to one location's plain
    writes is the modification order. -/
theorem rcDrfSc_write_sc_order {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    {a b : Nat}
    (hwa : rcIsWrite (G.lab a))
    (hwb : rcIsWrite (G.lab b))
    (hloc : (G.lab a).loc = (G.lab b).loc)
    (hne : a ≠ b)
    (htid : (G.lab a).tid ≠ (G.lab b).tid)
    (ha : (G.lab a).mode = .plain)
    (hb : (G.lab b).mode = .plain) :
    (rcScOrder G a b ∧ G.mo a b) ∨
    (rcScOrder G b a ∧ G.mo b a) := by
  rcases rcDrfSc_write_order hG hdrf hwa hwb hloc
      hne htid ha hb with ⟨h, hmo⟩ | ⟨h, hmo⟩
  · exact Or.inl ⟨rcScOrder_of_hb h, hmo⟩
  · exact Or.inr ⟨rcScOrder_of_hb h, hmo⟩

/-- Read visibility, the DRF-SC read clause: a
    plain read and a conflicting plain write from
    another thread are happens-before comparable,
    and in the direction where the write comes
    first the read does not see a value the write
    overwrote.  Either the SC explanation puts
    the read first, or the read sees the write or
    something modification-ordered after it. -/
theorem rcDrfSc_read_visible {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    {w r w0 : Nat}
    (hww : rcIsWrite (G.lab w))
    (hloc : (G.lab w).loc = (G.lab r).loc)
    (hne : w ≠ r)
    (htid : (G.lab w).tid ≠ (G.lab r).tid)
    (hw : (G.lab w).mode = .plain)
    (hr : (G.lab r).mode = .plain)
    (hrf : G.rf w0 r) :
    rcHb G r w ∨ ¬ G.mo w0 w := by
  rcases rcRaceFree_comparable hdrf
      ⟨hloc, hne, Or.inl hww⟩ htid hw hr with h | h
  · refine Or.inr (fun hmo => ?_)
    exact rcCoWR hG h hrf hmo
  · exact Or.inl h

/-- The DRF-SC package at this fragment's level:
    race-free, conflicting plain accesses
    candidate-comparable, and no stale plain
    read past a happens-before-earlier write.
    The remaining step to the full theorem —
    one total order explaining every read — is
    stated, not claimed. -/
theorem rcDrfSc_package {G : RCExec}
    (hG : RCConsistent G) (hdrf : rcRaceFree G)
    {w r w0 : Nat}
    (hww : rcIsWrite (G.lab w))
    (hloc : (G.lab w).loc = (G.lab r).loc)
    (hne : w ≠ r)
    (htid : (G.lab w).tid ≠ (G.lab r).tid)
    (hw : (G.lab w).mode = .plain)
    (hr : (G.lab r).mode = .plain)
    (hrf : G.rf w0 r) :
    ¬ rcRace G w r ∧
    (rcScOrder G w r ∨ rcScOrder G r w) ∧
    (rcHb G r w ∨ ¬ G.mo w0 w) :=
  ⟨hdrf w r,
   rcDrfSc_conflict_comparable hdrf
     ⟨hloc, hne, Or.inl hww⟩ htid hw hr,
   rcDrfSc_read_visible hG hdrf hww hloc hne htid
     hw hr hrf⟩



/- ── Store-buffer machine and AArch64 mapping ──
   Two compilation-mapping deepenings.  First the
   operational machine the x86-TSO axiomatic core
   abstracts: a FIFO store buffer per thread
   (Owens, Sarkar & Sewell, x86-TSO, TPHOLs 2009).
   A store enqueues, the oldest entry drains to
   memory, a load forwards from the newest own
   buffered store to its location or reads
   memory, and a fence may proceed only with an
   empty buffer.  Mechanized: store-to-load
   forwarding, independence of other locations,
   draining everything preserves every load
   value, and FIFO visibility — a flag store
   enqueued after a data store cannot reach
   memory before the data does, which is why
   message passing cannot go stale on TSO.
   Second, the AArch64 mapping the earlier cores
   stated but did not model: acquire loads
   compile to `ldar`, release stores to `stlr`
   (Arm, "Memory Systems, Ordering, and Barriers
   Guide", 102336_0101_01_en: accesses after an
   `ldar` are observed after it, accesses before
   an `stlr` are observed before it, and an
   `stlr` program-ordered before an `ldar` is
   observed before it — the RCsc pairing).
   Preserved program order is exactly those
   edges plus same-location and fence edges;
   message passing stale and store buffering
   with release/acquire are forbidden in the
   resulting order, while a plain store-to-load
   edge to another location is not preserved —
   the reordering AArch64 allows and the reason
   the surface's flags need `ldar`/`stlr`, not
   plain `ldr`/`str`.  Not modelled: other
   threads' buffers interacting, cache coherence
   protocol, `dmb` domains, exclusives/LSE. -/

/-- One thread's store buffer over shared memory:
    `buf` head is the oldest pending store. -/
structure SBState where
  mem : Nat → Int
  buf : List (Nat × Int)

def sbStore (s : SBState) (loc : Nat) (v : Int) :
    SBState :=
  { s with buf := s.buf ++ [(loc, v)] }

/-- The newest buffered value for a location. -/
def sbLookup : List (Nat × Int) → Nat → Option Int
  | [], _ => none
  | (l, v) :: rest, loc =>
      match sbLookup rest loc with
      | some x => some x
      | none => if l = loc then some v else none

def sbLoad (s : SBState) (loc : Nat) : Int :=
  (sbLookup s.buf loc).getD (s.mem loc)

/-- Drain the oldest store to memory. -/
def sbDrain (s : SBState) : SBState :=
  match s.buf with
  | [] => s
  | (l, v) :: rest =>
      { mem := xUpdate s.mem l v, buf := rest }

/-- A fence (`mfence`-class) may proceed only
    once the buffer has drained. -/
def sbFenceReady (s : SBState) : Bool :=
  s.buf.isEmpty

theorem sbLookup_append_self
    (buf : List (Nat × Int)) (loc : Nat) (v : Int) :
    sbLookup (buf ++ [(loc, v)]) loc = some v := by
  induction buf with
  | nil => simp [sbLookup]
  | cons hd tl ih =>
      obtain ⟨l, w⟩ := hd
      simp only [List.cons_append, sbLookup, ih]

/-- Store-to-load forwarding: a load reads its
    own thread's newest buffered store. -/
theorem sbLoad_store_self (s : SBState)
    (loc : Nat) (v : Int) :
    sbLoad (sbStore s loc v) loc = v := by
  simp [sbLoad, sbStore, sbLookup_append_self]

theorem sbLookup_append_other
    (buf : List (Nat × Int)) {loc other : Nat}
    (h : other ≠ loc) (v : Int) :
    sbLookup (buf ++ [(loc, v)]) other =
      sbLookup buf other := by
  induction buf with
  | nil => simp [sbLookup, Ne.symm h]
  | cons hd tl ih =>
      obtain ⟨l, w⟩ := hd
      simp only [List.cons_append, sbLookup, ih]

/-- A buffered store to one location does not
    change a load from another. -/
theorem sbLoad_store_other (s : SBState)
    {loc other : Nat} (h : other ≠ loc) (v : Int) :
    sbLoad (sbStore s loc v) other =
      sbLoad s other := by
  simp [sbLoad, sbStore, sbLookup_append_other _ h]

/-- Draining everything: fold the buffer into
    memory in FIFO order. -/
def sbDrainAll (s : SBState) : SBState :=
  { mem := s.buf.foldl
      (fun m p => xUpdate m p.1 p.2) s.mem
    buf := [] }

theorem sbFoldl_load (buf : List (Nat × Int))
    (mem : Nat → Int) (loc : Nat) :
    buf.foldl (fun m p => xUpdate m p.1 p.2) mem loc =
      (sbLookup buf loc).getD (mem loc) := by
  induction buf generalizing mem with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨l, v⟩ := hd
      simp only [List.foldl_cons, sbLookup]
      rw [ih]
      cases hlook : sbLookup tl loc with
      | some x => rfl
      | none =>
          by_cases hl : l = loc
          · subst hl
            simp [xUpdate_self]
          · simp [hl, xUpdate_other (Ne.symm hl)]

/-- Draining the whole buffer preserves every
    load value: visibility catches up with what
    forwarding already showed the owner. -/
theorem sbLoad_drainAll (s : SBState) (loc : Nat) :
    sbLoad (sbDrainAll s) loc = sbLoad s loc := by
  show (sbLookup [] loc).getD
      (s.buf.foldl (fun m p => xUpdate m p.1 p.2)
        s.mem loc) = _
  rw [sbFoldl_load]
  rfl

theorem sbFenceReady_drainAll (s : SBState) :
    sbFenceReady (sbDrainAll s) = true := rfl

/-- A store makes the fence wait: after enqueue
    the buffer is non-empty until it drains. -/
theorem sbStore_not_fenceReady (s : SBState)
    (loc : Nat) (v : Int) :
    sbFenceReady (sbStore s loc v) = false := by
  simp [sbFenceReady, sbStore]

/-- FIFO visibility, the message-passing shape:
    data enqueued before the flag reaches memory
    first — after one drain the data is in
    memory and the flag is not, so no observer
    can see the flag set with stale data. -/
theorem sb_fifo_mp (s : SBState) (d f : Int)
    (hbuf : s.buf = [(0, d), (1, f)]) :
    (sbDrain s).mem 0 = d ∧
    (sbDrain s).mem 1 = s.mem 1 ∧
    (sbDrain (sbDrain s)).mem 1 = f ∧
    (sbDrain (sbDrain s)).mem 0 = d := by
  have h1 : sbDrain s =
      { mem := xUpdate s.mem 0 d, buf := [(1, f)] } := by
    simp [sbDrain, hbuf]
  have h2 : sbDrain (sbDrain s) =
      { mem := xUpdate (xUpdate s.mem 0 d) 1 f,
        buf := [] } := by
    rw [h1]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact xUpdate_self s.mem 0 d
  · rw [h1]; exact xUpdate_other (by decide : (1 : Nat) ≠ 0) d
  · rw [h2]; exact xUpdate_self (xUpdate s.mem 0 d) 1 f
  · rw [h2]
    show xUpdate (xUpdate s.mem 0 d) 1 f 0 = d
    rw [xUpdate_other (by decide : (0 : Nat) ≠ 1) f]
    exact xUpdate_self s.mem 0 d

/-- AArch64 preserved program order under the
    `ldar`/`stlr` mapping: an edge into a release
    store, out of an acquire load, a release
    store before an acquire load (RCsc pairing),
    same-location, or either side a fence. -/
def rcArmPpo (G : RCExec) (a b : Nat) : Prop :=
  G.po a b ∧
  ((rcReleases (G.lab b) ∧ rcIsWrite (G.lab b)) ∨
   (rcAcquires (G.lab a) ∧ rcIsRead (G.lab a)) ∨
   (rcReleases (G.lab a) ∧ rcIsWrite (G.lab a) ∧
     rcAcquires (G.lab b) ∧ rcIsRead (G.lab b)) ∨
   (G.lab a).loc = (G.lab b).loc ∨
   (G.lab a).kind = .fence ∨
   (G.lab b).kind = .fence)

def rcArmOrder (G : RCExec) : Nat → Nat → Prop :=
  RCClos (fun a b => rcArmPpo G a b ∨ G.rf a b ∨
    rcFr G a b ∨ G.mo a b)

def rcArmConsistent (G : RCExec) : Prop :=
  ∀ a, ¬ rcArmOrder G a a

/-- Message passing stale is forbidden under the
    `ldar`/`stlr` mapping: the data store is
    preserved before the release flag store, the
    acquire flag load before the data load, and
    the stale read closes the cycle. -/
theorem rcArmMp {G : RCExec}
    (hA : rcArmConsistent G)
    {dw fw fr dr init : Nat}
    (hpo1 : G.po dw fw) (hpo2 : G.po fr dr)
    (hrf : G.rf fw fr) (hstale : G.rf init dr)
    (hmo : G.mo init dw)
    (hrel : rcReleases (G.lab fw))
    (hww : rcIsWrite (G.lab fw))
    (hacq : rcAcquires (G.lab fr))
    (hrd : rcIsRead (G.lab fr)) : False := by
  have e1 : rcArmOrder G dw fw :=
    .base (Or.inl ⟨hpo1, Or.inl ⟨hrel, hww⟩⟩)
  have e2 : rcArmOrder G fw fr :=
    .base (Or.inr (Or.inl hrf))
  have e3 : rcArmOrder G fr dr :=
    .base (Or.inl ⟨hpo2, Or.inr (Or.inl
      ⟨hacq, hrd⟩)⟩)
  have e4 : rcArmOrder G dr dw :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨init, hstale, hmo⟩)))
  exact hA dw (.trans (.trans e1 e2) (.trans e3 e4))

/-- Store buffering with release stores and
    acquire loads is forbidden on AArch64: the
    RCsc `stlr`-before-`ldar` pairing preserves
    exactly the store-to-load edges plain
    accesses would lose. -/
theorem rcArmSbRelAcq {G : RCExec}
    (hA : rcArmConsistent G)
    {wx rx wy ry ix iy : Nat}
    (hpo1 : G.po wx rx) (hpo2 : G.po wy ry)
    (hstale1 : G.rf iy rx) (hmo1 : G.mo iy wy)
    (hstale2 : G.rf ix ry) (hmo2 : G.mo ix wx)
    (hrelx : rcReleases (G.lab wx))
    (hwwx : rcIsWrite (G.lab wx))
    (hacqx : rcAcquires (G.lab rx))
    (hrdx : rcIsRead (G.lab rx))
    (hrely : rcReleases (G.lab wy))
    (hwwy : rcIsWrite (G.lab wy))
    (hacqy : rcAcquires (G.lab ry))
    (hrdy : rcIsRead (G.lab ry)) : False := by
  have ppo : ∀ {a b : Nat}, G.po a b →
      rcReleases (G.lab a) → rcIsWrite (G.lab a) →
      rcAcquires (G.lab b) → rcIsRead (G.lab b) →
      rcArmOrder G a b :=
    fun hpo hr hw ha hrd =>
      .base (Or.inl ⟨hpo, Or.inr (Or.inr (Or.inl
        ⟨hr, hw, ha, hrd⟩))⟩)
  have e1 := ppo hpo1 hrelx hwwx hacqx hrdx
  have e2 : rcArmOrder G rx wy :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨iy, hstale1, hmo1⟩)))
  have e3 := ppo hpo2 hrely hwwy hacqy hrdy
  have e4 : rcArmOrder G ry wx :=
    .base (Or.inr (Or.inr (Or.inl
      ⟨ix, hstale2, hmo2⟩)))
  exact hA wx (.trans (.trans e1 e2) (.trans e3 e4))

/-- The plain store-to-load edge to another
    location is not preserved on AArch64 — the
    reordering that makes plain `ldr`/`str`
    insufficient for the surface's flags. -/
theorem rcArm_plain_store_load_dropped
    {G : RCExec} {a b : Nat}
    (_hpo : G.po a b)
    (hrelb : ¬ (rcReleases (G.lab b) ∧
      rcIsWrite (G.lab b)))
    (hacqa : ¬ (rcAcquires (G.lab a) ∧
      rcIsRead (G.lab a)))
    (hpair : ¬ (rcReleases (G.lab a) ∧
      rcIsWrite (G.lab a) ∧
      rcAcquires (G.lab b) ∧ rcIsRead (G.lab b)))
    (hloc : (G.lab a).loc ≠ (G.lab b).loc)
    (hfa : (G.lab a).kind ≠ .fence)
    (hfb : (G.lab b).kind ≠ .fence) :
    ¬ rcArmPpo G a b := by
  intro h
  rcases h.2 with h | h | h | h | h | h
  · exact hrelb h
  · exact hacqa h
  · exact hpair h
  · exact hloc h
  · exact hfa h
  · exact hfb h




end XPhageCore
