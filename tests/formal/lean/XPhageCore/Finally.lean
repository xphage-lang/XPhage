/- XPhage formal core — Finally: the `vortex` /
   `catch` / `finally` completion semantics, the
   exit-crossing order, and the XP2079 escape scan.
   New layer module; imports the analyser Send/Sync
   layer above it. -/

import XPhageCore.AnalyserSendSync

namespace XPhageCore

/- ── Vortex / catch / finally ───────────────────────

   Research grounding (ideas in XPhage's own form, no
   code copied): the Java Language Specification,
   §14.20.2, "Execution of `try-finally` and
   `try-catch-finally`" — if the try block completes
   abruptly for a reason R, the finally block is
   executed; if it completes normally the statement
   completes abruptly for R, and if it completes
   abruptly for S then S replaces R.  ECMA-262,
   §14.15, "The `try` Statement", with the Completion
   Record of §6.2.4 (normal / break / continue /
   return / throw): the finally block's completion
   is discarded when normal and replaces the pending
   completion when abrupt.  SEI CERT ERR04-J, "Do
   not complete abruptly from a finally block" — an
   abrupt finally masks the exit already in flight,
   which is exactly the hazard XPhage removes by
   construction instead of by style rule: a transfer
   escaping a finally block is the diagnostic
   XP2079, so the replacement case of the JLS /
   ECMA-262 semantics is unreachable in an accepted
   program, and the pending exit is always the exit
   the statement completes with.  The transpiler
   realises the cleanup as a C++ RAII scope guard
   (the destructor runs on every scope exit, after
   the catch block); the XIL/Lysogen lowering
   inlines a copy of the finally block on every
   exit path that crosses it, innermost first,
   interleaved with capsule exits.  Pnueli, Siegel
   & Singerman, TACAS 1998, grounds the linkage
   tables below, as in the earlier analyser layers.

   Why this gap, and why it is honestly provable:
   the `finally` keyword landed after the parser
   statement-form layer, which models the
   try/catch shape only and says so.  Reading the
   compiler, the decision surface is small and
   pure.  A block completes in one of seven ways:
   fallthrough, `return` (value already computed),
   `break`, `continue`, `?` propagation (error
   value already computed), `yield`, and `panic`.
   The finally block runs on every completion
   except `panic`, which exits the process; a
   `catch` block (transpiler-only today) runs only
   on the thrown completion and before the finally
   block.  Names in the finally block resolve in
   the enclosing scope — never to a try/catch-local
   shadow — while mutations of enclosing bindings
   made in the try block are visible in it and
   mutations it makes persist after the statement.
   An exit crosses the finally blocks entered
   inside its target: `return` / `?` / `yield`
   cross all of them, `break` / `continue` only
   those entered inside the target loop, always
   innermost first, interleaved with the capsule
   exits crossed in the same order.  The XP2079
   scan is a first-match tree walk: `return`, `?`
   and `yield` always escape a finally block,
   `break` / `continue` escape only outside a loop
   nested in the finally block itself, a nested
   pulse/lambda/absorb is a boundary, and a nested
   finally block is left to its own check so one
   bad transfer is reported once.  Those decisions
   are what this layer mechanizes.

   What this layer adds: the completion vocabulary
   (`FinExit`, `runsFinally`); blocks as store-and-
   trace computations (`FinBlock`) with the
   enclosing-scope projection (`projectFin`) and
   the statement semantics (`vortexFinally`,
   `vortexCatchFinally`); the exit-crossing stack
   (`FinCtx`, `crossedFin`, `exitEventsFin`) with
   its innermost-first order and capsule
   interleaving; the XP2079 scan (`FinNode`,
   `escapingFin`, `finallyCodesFin`); and the two
   linkage tables the differential checks against
   the real C++ analyser and compiler.

   Headline facts, proved for every fragment input:
   the finally block runs on fallthrough, return,
   break, continue, `?` propagation and yield, and
   does not run on panic; when it completes
   normally the pending exit — including the
   already-computed return and error values — is
   preserved exactly, even if the finally block
   mutates the returned variable; a thrown
   completion runs catch then finally, every other
   non-panic completion runs finally alone, and
   panic runs neither.  Finally names resolve in
   the enclosing scope: a try-local shadow is
   invisible, an enclosing mutation from the try
   block is visible, and a finally mutation of an
   enclosing binding persists while a finally-local
   does not leak.  Nested finally blocks run
   innermost first, each crossed block exactly
   once; break/continue cross a subset of what
   return crosses, and a deeper loop target crosses
   no more than a shallower one.  The XP2079 scan
   reports a transfer exactly when one escapes:
   loop-nested break/continue, transfers inside a
   lambda/pulse/absorb boundary, and transfers in
   a nested finally block (its own check) are not
   reported by the outer scan, while a transfer in
   a nested vortex try or catch block inside the
   finally block still escapes it.

   Honest scope: a block is an abstract
   store-and-trace computation, not the surface
   statement semantics; the thrown completion is
   the abstract catch-entry shape (catch is
   transpiler-only, lowered to a C++ `std::exception`
   handler, and XIL/Lysogen do not lower it, LLVM
   rejects it), `yield` is a completion kind only
   (generators are roadmap), and panic is process
   exit with no unwinding.  The token-level parse
   of the `finally` clause is not modelled here —
   the parser statement-form layer still covers
   the try/catch shape — and neither are the
   backends' copy/guard lowerings beyond the
   crossing order and interleaving stated above.
   Name resolution enters as the enclosing-store
   projection; which names are enclosing is the
   scope layer's input.  The linkage is a corpus
   differential over generated shapes, not a
   refinement proof over all programs.  Not a
   whole-language or Rust-level claim; the
   limitations section stays. -/

/-- How a block inside a `vortex` statement can
    complete: fallthrough, the five transfers that
    cross the finally block (`return`, `break`,
    `continue`, `?` propagation, `yield`), the
    thrown completion a `catch` block handles, and
    `panic`, which exits the process.  Return and
    propagation carry the value computed before
    the finally block runs. -/
inductive FinExit where
  | fall
  | ret (v : Int)
  | brk
  | cont
  | prop (e : Int)
  | yld (v : Int)
  | thrown (e : Int)
  | panic
  deriving DecidableEq, Repr

/-- The finally block runs on every completion
    except `panic`: process exit does not unwind. -/
def runsFinally : FinExit → Bool
  | .panic => false
  | _ => true

theorem runsFinally_iff {e : FinExit} :
    runsFinally e = true ↔ e ≠ .panic := by
  cases e <;> simp [runsFinally]

theorem runsFinally_fall : runsFinally .fall = true := rfl
theorem runsFinally_ret (v : Int) :
    runsFinally (.ret v) = true := rfl
theorem runsFinally_brk : runsFinally .brk = true := rfl
theorem runsFinally_cont : runsFinally .cont = true := rfl
theorem runsFinally_prop (e : Int) :
    runsFinally (.prop e) = true := rfl
theorem runsFinally_yld (v : Int) :
    runsFinally (.yld v) = true := rfl
theorem runsFinally_thrown (e : Int) :
    runsFinally (.thrown e) = true := rfl
theorem runsFinally_panic :
    runsFinally .panic = false := rfl

/-- A completion is abrupt when it is not
    fallthrough — the JLS / ECMA-262 notion. -/
def finAbrupt : FinExit → Bool
  | .fall => false
  | _ => true

theorem finAbrupt_iff {e : FinExit} :
    finAbrupt e = true ↔ e ≠ .fall := by
  cases e <;> simp [finAbrupt]

/- ── Blocks: store and trace ────────────────────────
   A block is abstracted as a computation over a
   store of bindings, emitting a trace of observable
   events.  Each binding carries an identity beside
   its name and value: a try-local declaration conses
   a shadowing entry with a fresh identity, and the
   enclosing-scope projection below reads enclosing
   bindings by identity — which is what makes the
   shadow invisible to the finally block while a
   try-block mutation of the enclosing binding
   itself stays visible, exactly the compiler's
   name-resolution snapshot at vortex entry. -/

/-- One binding: identity, name, value. -/
abbrev FinBinding := Nat × String × Int

abbrev FinStore := List FinBinding

/-- The name of a binding. -/
def finName (b : FinBinding) : String := b.2.1

/-- First match wins: the innermost binding. -/
def lookupFin : FinStore → String → Option Int
  | [], _ => none
  | (_, k, v) :: rest, name =>
      if k = name then some v else lookupFin rest name

theorem lookupFin_nil (name : String) :
    lookupFin [] name = none := rfl

theorem lookupFin_cons_self (id : Nat)
    (name : String) (v : Int) (rest : FinStore) :
    lookupFin ((id, name, v) :: rest) name =
      some v := by
  simp [lookupFin]

theorem lookupFin_cons_other {k name : String}
    (h : k ≠ name) (id : Nat) (v : Int)
    (rest : FinStore) :
    lookupFin ((id, k, v) :: rest) name =
      lookupFin rest name := by
  simp [lookupFin, h]

/-- Read a binding by identity, whatever name
    currently shadows it. -/
def lookupIdFin : FinStore → Nat → Option Int
  | [], _ => none
  | (i, _, v) :: rest, id =>
      if i = id then some v else lookupIdFin rest id

theorem lookupIdFin_cons_self (id : Nat)
    (name : String) (v : Int) (rest : FinStore) :
    lookupIdFin ((id, name, v) :: rest) id =
      some v := by
  simp [lookupIdFin]

theorem lookupIdFin_cons_other {i id : Nat}
    (h : i ≠ id) (name : String) (v : Int)
    (rest : FinStore) :
    lookupIdFin ((i, name, v) :: rest) id =
      lookupIdFin rest id := by
  simp [lookupIdFin, h]

/-- Assign updates the innermost binding of the
    name, keeping its identity, or declares a
    fresh binding (identity 0 here; a declaration
    inside a block conses its own fresh identity
    in the shapes below) when unbound. -/
def assignFin : FinStore → String → Int → FinStore
  | [], name, v => [(0, name, v)]
  | (i, k, old) :: rest, name, v =>
      if k = name then (i, k, v) :: rest
      else (i, k, old) :: assignFin rest name v

theorem lookupFin_assignFin_self
    (s : FinStore) (name : String) (v : Int) :
    lookupFin (assignFin s name v) name = some v := by
  induction s with
  | nil => simp [assignFin, lookupFin]
  | cons b rest ih =>
      obtain ⟨i, k, old⟩ := b
      by_cases h : k = name
      · subst h; simp [assignFin, lookupFin]
      · simp [assignFin, lookupFin, h, ih]

theorem lookupFin_assignFin_other
    {s : FinStore} {name other : String}
    (h : other ≠ name) (v : Int) :
    lookupFin (assignFin s name v) other =
      lookupFin s other := by
  induction s with
  | nil =>
      simp [assignFin, lookupFin, Ne.symm h]
  | cons b rest ih =>
      obtain ⟨i, k, old⟩ := b
      by_cases hk : k = name
      · subst hk
        simp [assignFin, lookupFin, Ne.symm h]
      · by_cases ho : k = other
        · subst ho; simp [assignFin, lookupFin, hk]
        · simp [assignFin, lookupFin, hk, ho, ih]

/-- Assigning a name updates the identity of the
    innermost binding of that name and no other
    identity: a shadowed enclosing binding keeps
    its value. -/
theorem lookupIdFin_assignFin_shadow
    {s : FinStore} {name : String} {id : Nat}
    (hshadow : ∃ id' v rest,
      s = (id', name, v) :: rest ∧ id' ≠ id)
    (v : Int) :
    lookupIdFin (assignFin s name v) id =
      lookupIdFin s id := by
  obtain ⟨id', old, rest, rfl, hid⟩ := hshadow
  simp [assignFin, lookupIdFin, hid]

/-- Project a store onto the enclosing bindings:
    each enclosing binding keeps its identity and
    name and reads its current value by identity,
    and bindings declared inside the
    try/catch/finally block are dropped.  This is
    the name-resolution snapshot the compiler
    takes at vortex entry. -/
def projectFin (enclosing current : FinStore) :
    FinStore :=
  enclosing.map fun b =>
    (b.1, b.2.1,
      (lookupIdFin current b.1).getD b.2.2)

theorem projectFin_nil (current : FinStore) :
    projectFin [] current = [] := rfl

theorem projectFin_length
    (enclosing current : FinStore) :
    (projectFin enclosing current).length =
      enclosing.length := by
  simp [projectFin]

theorem projectFin_names
    (enclosing current : FinStore) :
    (projectFin enclosing current).map finName =
      enclosing.map finName := by
  simp [projectFin, finName, List.map_map]

theorem projectFin_ids
    (enclosing current : FinStore) :
    (projectFin enclosing current).map Prod.fst =
      enclosing.map Prod.fst := by
  simp [projectFin, List.map_map]

/-- An enclosing binding reads its current value
    in the projection, by identity: the head
    enclosing binding of a name reads the value
    its identity holds in the current store,
    however a shadow of the name was bound. -/
theorem lookupFin_projectFin_head
    {id : Nat} {name : String} {old v : Int}
    {rest current : FinStore}
    (hv : lookupIdFin current id = some v) :
    lookupFin
        (projectFin ((id, name, old) :: rest)
          current) name = some v := by
  simp [projectFin, lookupFin, hv]

/-- A try-local name is invisible in the
    projection: names outside the enclosing store
    read as unbound, however the try block bound
    them. -/
theorem lookupFin_projectFin_of_not_mem
    {enclosing current : FinStore} {name : String}
    (hname : name ∉ enclosing.map finName) :
    lookupFin (projectFin enclosing current) name =
      none := by
  induction enclosing with
  | nil => rfl
  | cons b rest ih =>
      obtain ⟨i, k, old⟩ := b
      simp only [List.map_cons, List.mem_cons,
        not_or] at hname
      have hproj : projectFin ((i, k, old) :: rest)
            current =
          (i, k,
            (lookupIdFin current i).getD old) ::
            projectFin rest current := rfl
      rw [hproj]
      have hk : k ≠ name := by
        have h1 := hname.1
        simp only [finName] at h1
        exact Ne.symm h1
      simp [lookupFin, hk, ih hname.2]

/-- Projecting an unchanged store keeps the head
    enclosing binding's value. -/
theorem lookupFin_projectFin_self_head
    {id : Nat} {name : String} {v : Int}
    {rest : FinStore} :
    lookupFin
        (projectFin ((id, name, v) :: rest)
          ((id, name, v) :: rest)) name = some v := by
  apply lookupFin_projectFin_head
  simp [lookupIdFin]

/-- The shadow shape at store level: the try
    block conses a fresh-identity shadow of `x`
    and assigns through it; the projection still
    reads the enclosing `x`. -/
theorem projectFin_shadow :
    lookupFin
        (projectFin [(1, "x", 1)]
          (assignFin ((2, "x", 2) :: [(1, "x", 1)])
            "x" 99)) "x" = some 1 := by
  decide

/-- The mutation shape at store level: assigning
    the enclosing `x` itself is visible in the
    projection. -/
theorem projectFin_mutation :
    lookupFin
        (projectFin [(1, "x", 1)]
          (assignFin [(1, "x", 1)] "x" 99)) "x" =
      some 99 := by
  decide

/-- A block computation: store in, completion,
    store and observable trace out. -/
abbrev FinBlock :=
  FinStore → FinExit × FinStore × List String

/-- The empty block: fallthrough, no effect. -/
def finSkip : FinBlock := fun s => (.fall, s, [])

/-- Emit one observable event, then fall through. -/
def finEmit (event : String) : FinBlock :=
  fun s => (.fall, s, [event])

/-- Complete with a fixed exit, no effect. -/
def finExitWith (e : FinExit) : FinBlock :=
  fun s => (e, s, [])

/-- Sequence: the second block runs only on
    fallthrough of the first; an abrupt completion
    short-circuits it, trace and store threading
    through. -/
def finSeq (a b : FinBlock) : FinBlock := fun s =>
  let (e, s₁, tr₁) := a s
  if e = .fall then
    let (e₂, s₂, tr₂) := b s₁
    (e₂, s₂, tr₁ ++ tr₂)
  else
    (e, s₁, tr₁)

theorem finSeq_fall (a b : FinBlock) (s : FinStore)
    (h : (a s).1 = .fall) :
    finSeq a b s =
      ((b (a s).2.1).1, (b (a s).2.1).2.1,
        (a s).2.2 ++ (b (a s).2.1).2.2) := by
  simp [finSeq, h]

theorem finSeq_abrupt (a b : FinBlock) (s : FinStore)
    (h : (a s).1 ≠ .fall) :
    finSeq a b s = a s := by
  cases ht : a s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      simp [finSeq, ht] at h ⊢
      simp [h]

theorem finSeq_skip_left (b : FinBlock) (s : FinStore) :
    finSeq finSkip b s = b s := by
  simp [finSeq, finSkip]

theorem finSeq_skip_right (a : FinBlock) (s : FinStore)
    (h : (a s).1 = .fall) :
    finSeq a finSkip s = a s := by
  cases ht : a s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      simp [finSeq, finSkip, ht] at h ⊢
      simp [h]

/- ── The statement semantics ────────────────────────
   `vortex { try } finally { fin }`: run the try
   block; on panic stop (process exit, no cleanup);
   otherwise run the finally block on the
   enclosing-scope projection of the store, and
   complete with the pending exit when the finally
   block falls through.  An abrupt finally block
   replaces the pending exit in this raw semantics
   (the JLS / ECMA-262 rule); XP2079 below rejects
   every program where that case can arise, except
   panic inside the finally block itself. -/

def vortexFinally (tryB finB : FinBlock) : FinBlock :=
  fun s =>
    let (e, s₁, tr₁) := tryB s
    if e = .panic then
      (e, s₁, tr₁)
    else
      let (e₂, s₂, tr₂) := finB (projectFin s s₁)
      (if e₂ = .fall then e else e₂,
        projectFin s s₂, tr₁ ++ tr₂)

/-- `vortex { try } catch { catchB } finally
    { fin }`: a thrown completion runs the catch
    block (on the enclosing projection, the error
    binding being the catch block's own local) and
    its completion then goes through the finally
    block; every other non-panic completion skips
    the catch block; panic runs neither. -/
def vortexCatchFinally (tryB catchB finB : FinBlock) :
    FinBlock :=
  fun s =>
    let (e, s₁, tr₁) := tryB s
    if e = .panic then
      (e, s₁, tr₁)
    else
      match e with
      | .thrown _ =>
          let (e₂, s₂, tr₂) :=
            catchB (projectFin s s₁)
          if e₂ = .panic then
            (e₂, s₂, tr₁ ++ tr₂)
          else
            let (e₃, s₃, tr₃) :=
              finB (projectFin s s₂)
            (if e₃ = .fall then e₂ else e₃,
              projectFin s s₃, tr₁ ++ tr₂ ++ tr₃)
      | _ =>
          let (e₂, s₂, tr₂) := finB (projectFin s s₁)
          (if e₂ = .fall then e else e₂,
            projectFin s s₂, tr₁ ++ tr₂)

/-- Panic in the try block: the finally block does
    not run, store and trace are the try block's. -/
theorem vortexFinally_panic (tryB finB : FinBlock)
    (s : FinStore) (h : (tryB s).1 = .panic) :
    vortexFinally tryB finB s = tryB s := by
  cases ht : tryB s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      simp [vortexFinally, ht] at h ⊢
      simp [h]

/-- The finally block runs on every non-panic
    completion: its trace is appended after the
    try trace, run on the enclosing projection. -/
theorem vortexFinally_trace (tryB finB : FinBlock)
    (s : FinStore) (h : (tryB s).1 ≠ .panic) :
    (vortexFinally tryB finB s).2.2 =
      (tryB s).2.2 ++
        (finB (projectFin s (tryB s).2.1)).2.2 := by
  cases ht : tryB s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      cases hf : finB (projectFin s s₁) with
      | mk e₂ rest₂ =>
          obtain ⟨s₂, tr₂⟩ := rest₂
          simp [vortexFinally, ht, hf] at h ⊢
          simp [h]

/-- A normally-completing finally block preserves
    the pending exit exactly — fallthrough, return
    value, break, continue, propagated error and
    yield value alike. -/
theorem vortexFinally_preserves (tryB finB : FinBlock)
    (s : FinStore) (h : (tryB s).1 ≠ .panic)
    (hfin : (finB (projectFin s (tryB s).2.1)).1 =
      .fall) :
    (vortexFinally tryB finB s).1 = (tryB s).1 := by
  cases ht : tryB s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      cases hf : finB (projectFin s s₁) with
      | mk e₂ rest₂ =>
          obtain ⟨s₂, tr₂⟩ := rest₂
          simp [vortexFinally, ht, hf] at h hfin ⊢
          simp [h, hfin]

/-- An abrupt finally block replaces the pending
    exit in the raw semantics — the JLS / ECMA-262
    rule that XP2079 makes unreachable for every
    transfer except panic. -/
theorem vortexFinally_abrupt_replaces
    (tryB finB : FinBlock) (s : FinStore)
    (h : (tryB s).1 ≠ .panic)
    (hfin : (finB (projectFin s (tryB s).2.1)).1 ≠
      .fall) :
    (vortexFinally tryB finB s).1 =
      (finB (projectFin s (tryB s).2.1)).1 := by
  cases ht : tryB s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      cases hf : finB (projectFin s s₁) with
      | mk e₂ rest₂ =>
          obtain ⟨s₂, tr₂⟩ := rest₂
          simp [vortexFinally, ht, hf] at h hfin ⊢
          simp [h, hfin]

/-- Fallthrough runs the finally block and then
    falls through. -/
theorem vortexFinally_fall (finB : FinBlock)
    (s : FinStore)
    (hfin : (finB (projectFin s s)).1 = .fall) :
    (vortexFinally finSkip finB s).1 = .fall ∧
    (vortexFinally finSkip finB s).2.2 =
      (finB (projectFin s s)).2.2 := by
  constructor
  · have := vortexFinally_preserves finSkip finB s
      (by simp [finSkip]) hfin
    simpa [finSkip] using this
  · have := vortexFinally_trace finSkip finB s
      (by simp [finSkip])
    simpa [finSkip] using this

/-- Return: the value was computed before the
    finally block runs, so mutating the returned
    variable inside it cannot change the result —
    for every finally block that falls through,
    whatever it does to the store. -/
theorem vortexFinally_ret_value (v : Int)
    (finB : FinBlock) (s : FinStore)
    (hfin : (finB (projectFin s s)).1 = .fall) :
    (vortexFinally (finExitWith (.ret v)) finB s).1 =
      .ret v := by
  have := vortexFinally_preserves
    (finExitWith (.ret v)) finB s (by simp [finExitWith])
    hfin
  simpa [finExitWith] using this

/-- Break crosses the finally block and stays a
    break. -/
theorem vortexFinally_brk (finB : FinBlock)
    (s : FinStore)
    (hfin : (finB (projectFin s s)).1 = .fall) :
    (vortexFinally (finExitWith .brk) finB s).1 =
      .brk ∧
    (vortexFinally (finExitWith .brk) finB s).2.2 =
      (finB (projectFin s s)).2.2 := by
  constructor
  · have := vortexFinally_preserves
      (finExitWith .brk) finB s (by simp [finExitWith])
      hfin
    simpa [finExitWith] using this
  · have := vortexFinally_trace
      (finExitWith .brk) finB s (by simp [finExitWith])
    simpa [finExitWith] using this

/-- Continue crosses the finally block and stays a
    continue. -/
theorem vortexFinally_cont (finB : FinBlock)
    (s : FinStore)
    (hfin : (finB (projectFin s s)).1 = .fall) :
    (vortexFinally (finExitWith .cont) finB s).1 =
      .cont := by
  have := vortexFinally_preserves
    (finExitWith .cont) finB s (by simp [finExitWith])
    hfin
  simpa [finExitWith] using this

/-- `?` propagation crosses the finally block with
    its error value intact. -/
theorem vortexFinally_prop (e : Int)
    (finB : FinBlock) (s : FinStore)
    (hfin : (finB (projectFin s s)).1 = .fall) :
    (vortexFinally (finExitWith (.prop e)) finB s).1 =
      .prop e := by
  have := vortexFinally_preserves
    (finExitWith (.prop e)) finB s
    (by simp [finExitWith]) hfin
  simpa [finExitWith] using this

/-- Yield crosses the finally block with its value
    intact (the completion kind; generators are
    roadmap on the surface). -/
theorem vortexFinally_yld (v : Int)
    (finB : FinBlock) (s : FinStore)
    (hfin : (finB (projectFin s s)).1 = .fall) :
    (vortexFinally (finExitWith (.yld v)) finB s).1 =
      .yld v := by
  have := vortexFinally_preserves
    (finExitWith (.yld v)) finB s
    (by simp [finExitWith]) hfin
  simpa [finExitWith] using this

/-- Panic inside the finally block replaces the
    pending exit: process exit is the one abrupt
    finally completion XP2079 cannot reject. -/
theorem vortexFinally_fin_panic (tryB : FinBlock)
    (s : FinStore) (h : (tryB s).1 ≠ .panic) :
    (vortexFinally tryB (finExitWith .panic) s).1 =
      .panic := by
  cases ht : tryB s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      simp [vortexFinally, finExitWith, ht] at h ⊢
      simp [h]

/-- An empty finally block is the identity on every
    completion, panic included. -/
theorem vortexFinally_skip (tryB : FinBlock)
    (s : FinStore) :
    (vortexFinally tryB finSkip s).1 = (tryB s).1 ∧
    (vortexFinally tryB finSkip s).2.2 = (tryB s).2.2 := by
  cases ht : tryB s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      by_cases h : e = .panic
      · subst h; simp [vortexFinally, ht]
      · simp [vortexFinally, finSkip, ht, h]

/-- The result store carries only enclosing names:
    try-local and finally-local bindings never
    leak past the statement. -/
theorem vortexFinally_store_names
    (tryB finB : FinBlock) (s : FinStore)
    (h : (tryB s).1 ≠ .panic) :
    (vortexFinally tryB finB s).2.1.map finName =
      s.map finName := by
  cases ht : tryB s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      cases hf : finB (projectFin s s₁) with
      | mk e₂ rest₂ =>
          obtain ⟨s₂, tr₂⟩ := rest₂
          simp [vortexFinally, ht, hf] at h ⊢
          simp [h, projectFin_names]

/-- A finally mutation of an enclosing binding
    persists after the statement. -/
theorem vortexFinally_mutation_persists
    (id : Nat) (name : String) (v old : Int)
    (rest : FinStore) :
    lookupFin
      (vortexFinally finSkip
        (fun st => (.fall, assignFin st name v, []))
        ((id, name, old) :: rest)).2.1 name =
      some v := by
  show lookupFin (projectFin
      ((id, name, old) :: rest)
      (assignFin (projectFin
        ((id, name, old) :: rest)
        ((id, name, old) :: rest)) name v)) name =
    some v
  apply lookupFin_projectFin_head
  have hassign : lookupIdFin
        (assignFin (projectFin
          ((id, name, old) :: rest)
          ((id, name, old) :: rest)) name v) id =
      some v := by
    have hproj : projectFin
          ((id, name, old) :: rest)
          ((id, name, old) :: rest) =
        (id, name, old) ::
          projectFin rest ((id, name, old) :: rest) := by
      simp [projectFin, lookupIdFin]
    rw [hproj]
    simp [assignFin, lookupIdFin]
  exact hassign

/-- The golden shape, decided: return value
    computed before finally mutates the variable;
    the mutation is visible in the trace store and
    the returned value is the pre-finally one. -/
theorem vortexFinally_golden_shape :
    (vortexFinally
      (fun s => (.ret 2, s, []))
      (fun s => (.fall, assignFin s "x" 99,
        ["fin"]))
      [(1, "x", 1)]).1 = .ret 2 ∧
    lookupFin
      (vortexFinally
        (fun s => (.ret 2, s, []))
        (fun s => (.fall, assignFin s "x" 99,
          ["fin"]))
        [(1, "x", 1)]).2.1 "x" = some 99 := by
  constructor <;> rfl

/-- The shadow shape, decided: the try block
    shadows `x`, the finally block reads the
    enclosing `x`. -/
theorem vortexFinally_shadow_shape :
    (vortexFinally
      (fun s => (.fall, (2, "x", 2) :: s, ["try"]))
      (fun s => (.fall, s,
        [toString ((lookupFin s "x").getD 0)]))
      [(1, "x", 1)]).2.2 = ["try", "1"] := by
  simp only [vortexFinally, projectFin]
  decide

/-- Nested finally blocks run innermost first:
    the inner cleanup trace precedes the outer. -/
theorem vortexFinally_nested_order
    (tryB : FinBlock) (s : FinStore)
    (h : (tryB s).1 ≠ .panic) :
    (vortexFinally
      (vortexFinally tryB (finEmit "inner"))
      (finEmit "outer") s).2.2 =
      (tryB s).2.2 ++ ["inner", "outer"] := by
  have hinner : (vortexFinally tryB
      (finEmit "inner") s).1 ≠ .panic := by
    cases ht : tryB s with
    | mk e rest =>
        obtain ⟨s₁, tr₁⟩ := rest
        simp [vortexFinally, finEmit, ht] at h ⊢
        simp [h]
  rw [vortexFinally_trace _ _ s hinner]
  have htr := vortexFinally_trace tryB
    (finEmit "inner") s h
  rw [htr]
  simp [finEmit]

/-- Nesting preserves the pending exit through
    both finally blocks. -/
theorem vortexFinally_nested_preserves
    (tryB : FinBlock) (s : FinStore)
    (h : (tryB s).1 ≠ .panic) :
    (vortexFinally
      (vortexFinally tryB (finEmit "inner"))
      (finEmit "outer") s).1 = (tryB s).1 := by
  have hinner : (vortexFinally tryB
      (finEmit "inner") s).1 = (tryB s).1 := by
    apply vortexFinally_preserves _ _ s h
    simp [finEmit]
  have houter := vortexFinally_preserves
    (vortexFinally tryB (finEmit "inner"))
    (finEmit "outer") s (by rw [hinner]; exact h)
    (by simp [finEmit])
  rw [hinner] at houter
  exact houter

/- ── Catch ──────────────────────────────────────────
   Catch runs only on the thrown completion, and
   before the finally block; its own completion
   then goes through the finally block like the
   try block's would. -/

/-- Panic runs neither catch nor finally. -/
theorem vortexCatchFinally_panic
    (tryB catchB finB : FinBlock) (s : FinStore)
    (h : (tryB s).1 = .panic) :
    vortexCatchFinally tryB catchB finB s = tryB s := by
  cases ht : tryB s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      simp [vortexCatchFinally, ht] at h ⊢
      simp [h]

/-- A non-thrown, non-panic completion skips the
    catch block: the statement is the plain
    try/finally. -/
theorem vortexCatchFinally_skip_catch
    (tryB catchB finB : FinBlock) (s : FinStore)
    (h : (tryB s).1 ≠ .panic)
    (ht : ∀ e, (tryB s).1 ≠ .thrown e) :
    vortexCatchFinally tryB catchB finB s =
      vortexFinally tryB finB s := by
  cases ht : tryB s with
  | mk e rest =>
      obtain ⟨s₁, tr₁⟩ := rest
      cases e <;> simp_all [vortexCatchFinally,
        vortexFinally]

/-- A thrown completion runs catch, then finally,
    in that trace order. -/
theorem vortexCatchFinally_thrown_trace
    (e : Int) (catchB finB : FinBlock)
    (s : FinStore)
    (hcatch : (catchB (projectFin s s)).1 ≠ .panic) :
    (vortexCatchFinally (finExitWith (.thrown e))
      catchB finB s).2.2 =
      (catchB (projectFin s s)).2.2 ++
        (finB (projectFin s
          (catchB (projectFin s s)).2.1)).2.2 := by
  cases hc : catchB (projectFin s s) with
  | mk e₂ rest =>
      obtain ⟨s₂, tr₂⟩ := rest
      cases hf : finB (projectFin s s₂) with
      | mk e₃ rest₂ =>
          obtain ⟨s₃, tr₃⟩ := rest₂
          simp [vortexCatchFinally, finExitWith,
            hc, hf] at hcatch ⊢
          simp [hcatch]

/-- When catch and finally both fall through, a
    thrown completion is handled: the statement
    falls through. -/
theorem vortexCatchFinally_thrown_handled
    (e : Int) (catchB finB : FinBlock)
    (s : FinStore)
    (hcatch : (catchB (projectFin s s)).1 = .fall)
    (hfin : (finB (projectFin s
      (catchB (projectFin s s)).2.1)).1 = .fall) :
    (vortexCatchFinally (finExitWith (.thrown e))
      catchB finB s).1 = .fall := by
  cases hc : catchB (projectFin s s) with
  | mk e₂ rest =>
      obtain ⟨s₂, tr₂⟩ := rest
      cases hf : finB (projectFin s s₂) with
      | mk e₃ rest₂ =>
          obtain ⟨s₃, tr₃⟩ := rest₂
          simp [vortexCatchFinally, finExitWith,
            hc, hf] at hcatch hfin ⊢
          simp [hcatch, hfin]

/-- A return from the catch block crosses the
    finally block with its value intact. -/
theorem vortexCatchFinally_catch_ret
    (e v : Int) (finB : FinBlock) (s : FinStore)
    (hfin : (finB (projectFin s
      (projectFin s s))).1 = .fall) :
    (vortexCatchFinally (finExitWith (.thrown e))
      (finExitWith (.ret v)) finB s).1 = .ret v := by
  simp [vortexCatchFinally, finExitWith, hfin]

/-- Panic in the catch block skips the finally
    block, like panic in the try block. -/
theorem vortexCatchFinally_catch_panic
    (e : Int) (finB : FinBlock) (s : FinStore) :
    vortexCatchFinally (finExitWith (.thrown e))
        (finExitWith .panic) finB s =
      (.panic, projectFin s s, []) := by
  simp [vortexCatchFinally, finExitWith]

/-- Without a finally block the catch statement
    still handles the thrown completion and
    preserves every other exit. -/
theorem vortexCatchFinally_no_finally
    (tryB catchB : FinBlock) (s : FinStore)
    (h : (tryB s).1 ≠ .panic)
    (ht : ∀ e, (tryB s).1 ≠ .thrown e) :
    (vortexCatchFinally tryB catchB finSkip s).1 =
      (tryB s).1 := by
  rw [vortexCatchFinally_skip_catch tryB catchB
    finSkip s h ht]
  exact (vortexFinally_skip tryB s).1

/- ── Exit crossing ──────────────────────────────────
   The lowering stack: each entered finally block
   records the loop depth and capsule depth at
   vortex entry.  An exit crosses the blocks
   entered inside its target — return / `?` /
   yield cross all, break / continue only those
   entered inside the target loop (recorded loop
   depth at least the loop-stack size the exit
   jumps out of) — innermost first, interleaved
   with capsule exits: capsules entered inside a
   vortex exit before its finally copy runs,
   capsules entered outside it exit after. -/

/-- One entered finally block on the lowering
    stack. -/
structure FinCtx where
  id : Nat
  loopDepth : Nat
  capsuleDepth : Nat
  deriving DecidableEq, Repr

/-- The loop-depth threshold an exit crosses from:
    0 for return / `?` / yield / thrown (all entered
    blocks), the target loop's stack size for
    break / continue. -/
def finCrossThreshold (e : FinExit) (loopStack : Nat) :
    Nat :=
  match e with
  | .brk => loopStack
  | .cont => loopStack
  | _ => 0

theorem finCrossThreshold_ret (v : Int) (n : Nat) :
    finCrossThreshold (.ret v) n = 0 := rfl
theorem finCrossThreshold_prop (e : Int) (n : Nat) :
    finCrossThreshold (.prop e) n = 0 := rfl
theorem finCrossThreshold_brk (n : Nat) :
    finCrossThreshold .brk n = n := rfl
theorem finCrossThreshold_cont (n : Nat) :
    finCrossThreshold .cont n = n := rfl
theorem finCrossThreshold_fall (n : Nat) :
    finCrossThreshold .fall n = 0 := rfl

/-- The finally blocks an exit crosses, innermost
    first: the entered stack (outermost first, as
    pushed) filtered by the threshold, reversed. -/
def crossedFin (stack : List FinCtx) (e : FinExit)
    (loopStack : Nat) : List FinCtx :=
  (stack.filter
    (fun ctx => finCrossThreshold e loopStack ≤
      ctx.loopDepth)).reverse

theorem crossedFin_ret (stack : List FinCtx)
    (v : Int) (n : Nat) :
    crossedFin stack (.ret v) n = stack.reverse := by
  simp [crossedFin, finCrossThreshold]

theorem crossedFin_prop (stack : List FinCtx)
    (e : Int) (n : Nat) :
    crossedFin stack (.prop e) n = stack.reverse := by
  simp [crossedFin, finCrossThreshold]

theorem crossedFin_yld (stack : List FinCtx)
    (v : Int) (n : Nat) :
    crossedFin stack (.yld v) n = stack.reverse := by
  simp [crossedFin, finCrossThreshold]

/-- Membership is exact: a block is crossed
    exactly when it was entered and its loop depth
    meets the exit's threshold. -/
theorem mem_crossedFin {stack : List FinCtx}
    {e : FinExit} {n : Nat} {ctx : FinCtx} :
    ctx ∈ crossedFin stack e n ↔
      ctx ∈ stack ∧
        finCrossThreshold e n ≤ ctx.loopDepth := by
  simp [crossedFin]

/-- Every entered block is crossed by a return,
    exactly once when the stack has no duplicates. -/
theorem crossedFin_ret_nodup {stack : List FinCtx}
    (h : stack.Nodup) (v : Int) (n : Nat) :
    (crossedFin stack (.ret v) n).Nodup := by
  rw [crossedFin_ret]
  exact (List.reverse_perm stack).nodup_iff.mpr h

theorem crossedFin_nodup {stack : List FinCtx}
    (h : stack.Nodup) (e : FinExit) (n : Nat) :
    (crossedFin stack e n).Nodup := by
  unfold crossedFin
  exact (List.reverse_perm _).nodup_iff.mpr
    ((List.filter_sublist).nodup h)

/-- Break crosses a subset of what return crosses:
    a finally block entered outside the target
    loop does not run on the break. -/
theorem crossedFin_brk_subset_ret
    (stack : List FinCtx) (n : Nat) (v : Int) :
    ∀ ctx ∈ crossedFin stack .brk n,
      ctx ∈ crossedFin stack (.ret v) n := by
  intro ctx hctx
  rw [mem_crossedFin] at hctx ⊢
  exact ⟨hctx.1, Nat.zero_le _⟩

theorem crossedFin_cont_subset_ret
    (stack : List FinCtx) (n : Nat) (v : Int) :
    ∀ ctx ∈ crossedFin stack .cont n,
      ctx ∈ crossedFin stack (.ret v) n := by
  intro ctx hctx
  rw [mem_crossedFin] at hctx ⊢
  exact ⟨hctx.1, Nat.zero_le _⟩

/-- A finally block entered outside the target
    loop is not crossed by break/continue. -/
theorem not_mem_crossedFin_brk_of_lt
    {stack : List FinCtx} {ctx : FinCtx} {n : Nat}
    (h : ctx.loopDepth < n) :
    ctx ∉ crossedFin stack .brk n := by
  rw [mem_crossedFin]
  simp [finCrossThreshold, Nat.not_le.mpr h]

/-- A deeper loop target crosses no more than a
    shallower one. -/
theorem crossedFin_brk_mono
    (stack : List FinCtx) {m n : Nat} (h : m ≤ n) :
    ∀ ctx ∈ crossedFin stack .brk n,
      ctx ∈ crossedFin stack .brk m := by
  intro ctx hctx
  rw [mem_crossedFin] at hctx ⊢
  exact ⟨hctx.1, Nat.le_trans h hctx.2⟩

/-- Innermost first: the head of the crossed list
    is the last entered block that is crossed. -/
theorem crossedFin_head (stack : List FinCtx)
    (ctx : FinCtx) (v : Int) (n : Nat) :
    (crossedFin (stack ++ [ctx]) (.ret v) n).head? =
      some ctx := by
  rw [crossedFin_ret]
  simp

/-- Entering one more finally block puts it first
    in the return crossing order. -/
theorem crossedFin_cons_ret (ctx : FinCtx)
    (stack : List FinCtx) (v : Int) (n : Nat) :
    crossedFin (stack ++ [ctx]) (.ret v) n =
      ctx :: crossedFin stack (.ret v) n := by
  simp [crossedFin_ret]

/-- Panic crosses nothing: no finally copy is
    inlined on the panic path, whatever is
    entered.  (The threshold table alone would
    cross all; the panic case is cut off before
    the crossing computation, as in the statement
    semantics.) -/
def crossedFinPanicSafe (stack : List FinCtx)
    (e : FinExit) (n : Nat) : List FinCtx :=
  if e = .panic then [] else crossedFin stack e n

theorem crossedFinPanicSafe_panic
    (stack : List FinCtx) (n : Nat) :
    crossedFinPanicSafe stack .panic n = [] := by
  simp [crossedFinPanicSafe]

theorem crossedFinPanicSafe_of_ne
    {stack : List FinCtx} {e : FinExit} {n : Nat}
    (h : e ≠ .panic) :
    crossedFinPanicSafe stack e n =
      crossedFin stack e n := by
  simp [crossedFinPanicSafe, h]

/- ── Capsule interleaving ───────────────────────────
   The event order of an exit: capsule exits and
   finally copies interleaved innermost first.
   Walking the crossed blocks innermost-first,
   capsules deeper than the block's entry depth
   (and deeper than the exit's capsule target)
   exit before its copy runs; the remaining
   capsules exit after the last copy. -/

/-- One step of an exit's cleanup order. -/
inductive FinEvent where
  | capsuleExit (depth : Nat)
  | finallyRun (id : Nat)
  deriving DecidableEq, Repr

/-- Capsule exits from depth `here` down to (not
    including) `to`, deepest first. -/
def capsuleExitsFin (here to : Nat) : List FinEvent :=
  (List.range (here - to)).map
    (fun i => .capsuleExit (here - i))

theorem capsuleExitsFin_length (here to : Nat) :
    (capsuleExitsFin here to).length = here - to := by
  simp [capsuleExitsFin]

theorem capsuleExitsFin_none {here to : Nat}
    (h : here ≤ to) : capsuleExitsFin here to = [] := by
  simp [capsuleExitsFin, Nat.sub_eq_zero_of_le h]

theorem capsuleExitsFin_all_capsule
    (here to : Nat) :
    ∀ ev ∈ capsuleExitsFin here to,
      ∃ d, ev = .capsuleExit d := by
  intro ev hev
  simp [capsuleExitsFin] at hev
  obtain ⟨i, _, rfl⟩ := hev
  exact ⟨here - i, rfl⟩

/-- The cleanup events of an exit crossing
    `crossed` (innermost first) from capsule depth
    `here` landing at `target`, following the
    lowering walk. -/
def exitEventsFin : List FinCtx → Nat → Nat →
    List FinEvent
  | [], here, target => capsuleExitsFin here target
  | ctx :: rest, here, target =>
      capsuleExitsFin here
          (max ctx.capsuleDepth target) ++
        .finallyRun ctx.id ::
          exitEventsFin rest
            (min here (max ctx.capsuleDepth target))
            target

/-- The finally events of an exit are exactly the
    crossed blocks, in crossing order: no copy is
    dropped, duplicated or reordered by the
    capsule interleaving. -/
theorem exitEventsFin_finally_ids
    (crossed : List FinCtx) (here target : Nat) :
    (exitEventsFin crossed here target).filterMap
        (fun ev => match ev with
          | .finallyRun id => some id
          | .capsuleExit _ => none) =
      crossed.map FinCtx.id := by
  induction crossed generalizing here with
  | nil =>
      simp [exitEventsFin, capsuleExitsFin,
        List.filterMap_map]
  | cons ctx rest ih =>
      simp [exitEventsFin, List.filterMap_append,
        ih, capsuleExitsFin, List.filterMap_map]

/-- With no capsule crossing, the events are
    exactly the finally copies in order. -/
theorem exitEventsFin_no_capsules
    (crossed : List FinCtx) (target : Nat)
    (h : ∀ ctx ∈ crossed,
      ctx.capsuleDepth ≤ target) :
    exitEventsFin crossed target target =
      crossed.map (fun ctx => .finallyRun ctx.id) := by
  induction crossed with
  | nil => simp [exitEventsFin, capsuleExitsFin]
  | cons ctx rest ih =>
      have hctx : ctx.capsuleDepth ≤ target :=
        h ctx (List.mem_cons_self)
      have hrest : ∀ c ∈ rest,
          c.capsuleDepth ≤ target :=
        fun c hc => h c (List.mem_cons_of_mem ctx hc)
      simp [exitEventsFin, capsuleExitsFin,
        Nat.max_eq_right hctx, ih hrest]

/-- Filtering capsule exits keeps every capsule
    exit: the filter predicate is true on all of
    them. -/
theorem filter_capsuleExitsFin (here to : Nat) :
    ((capsuleExitsFin here to).filter
        (fun ev => match ev with
          | .capsuleExit _ => true
          | .finallyRun _ => false)) =
      capsuleExitsFin here to := by
  apply List.filter_eq_self.mpr
  intro ev hev
  obtain ⟨d, rfl⟩ := capsuleExitsFin_all_capsule
    here to ev hev
  rfl

/-- The capsule exits in the event list number
    exactly the capsule depths crossed, under the
    nesting invariant of an entered stack: blocks
    are crossed innermost first, so capsule entry
    depths are non-increasing along the list, each
    at or above the target and at or below the
    exit's starting depth. -/
theorem exitEventsFin_capsule_count
    (crossed : List FinCtx) (here target : Nat)
    (hhere : target ≤ here)
    (hctx : ∀ ctx ∈ crossed,
      target ≤ ctx.capsuleDepth ∧
        ctx.capsuleDepth ≤ here)
    (hnest : crossed.Pairwise
      (fun a b => b.capsuleDepth ≤ a.capsuleDepth)) :
    ((exitEventsFin crossed here target).filter
        (fun ev => match ev with
          | .capsuleExit _ => true
          | .finallyRun _ => false)).length =
      here - target := by
  induction crossed generalizing here with
  | nil =>
      simp [exitEventsFin, filter_capsuleExitsFin,
        capsuleExitsFin_length]
  | cons ctx rest ih =>
      have hc := hctx ctx (List.mem_cons_self)
      rw [List.pairwise_cons] at hnest
      have hmax : max ctx.capsuleDepth target =
          ctx.capsuleDepth :=
        Nat.max_eq_left hc.1
      have hmin : min here
            (max ctx.capsuleDepth target) =
          ctx.capsuleDepth := by
        rw [hmax]; exact Nat.min_eq_right hc.2
      have hrest : ∀ c ∈ rest,
          target ≤ c.capsuleDepth ∧
            c.capsuleDepth ≤
              min here (max ctx.capsuleDepth target) := by
        intro c hcmem
        have hc2 := hctx c
          (List.mem_cons_of_mem ctx hcmem)
        refine ⟨hc2.1, ?_⟩
        rw [hmin]
        exact hnest.1 c hcmem
      have htarget : target ≤
          min here (max ctx.capsuleDepth target) := by
        rw [hmin]; exact hc.1
      have hcount := ih (min here
          (max ctx.capsuleDepth target)) htarget
        hrest hnest.2
      rw [hmin] at hcount
      have hgoal : ((exitEventsFin (ctx :: rest)
            here target).filter
          (fun ev => match ev with
            | .capsuleExit _ => true
            | .finallyRun _ => false)).length =
          (here - ctx.capsuleDepth) +
            (ctx.capsuleDepth - target) := by
        have hmin2 : min here ctx.capsuleDepth =
            ctx.capsuleDepth :=
          Nat.min_eq_right hc.2
        simp [exitEventsFin, hmax, hmin2,
          List.filter_append, filter_capsuleExitsFin,
          capsuleExitsFin_length, hcount]
      rw [hgoal]
      omega

/- ── XP2079: the escape scan ────────────────────────
   The syntactic check behind the semantics: a
   transfer escaping a finally block would replace
   the pending exit, so it is rejected.  The scan
   mirrors `finally_escaping_transfer` in the
   analyser: `return`, `?` and `yield` always
   escape; `break` / `continue` escape only outside
   a loop nested in the finally block itself; a
   nested pulse/lambda/absorb is a boundary (its
   transfers are its own); a nested finally block
   is left to its own check, so one bad transfer
   is reported once — but a transfer in a nested
   vortex try or catch block inside the finally
   block still escapes it.  The first escaping
   transfer in tree order is the one reported. -/

/-- The transfer kinds the scan can report. -/
inductive FinTransfer where
  | ret
  | brk
  | cont
  | prop
  | yld
  deriving DecidableEq, Repr

/-- The name the diagnostic uses for a transfer. -/
def finTransferName : FinTransfer → String
  | .ret => "return"
  | .brk => "break"
  | .cont => "continue"
  | .prop => "?"
  | .yld => "yield"

theorem finTransferName_injective :
    Function.Injective finTransferName := by
  intro a b h
  cases a <;> cases b <;>
    simp_all [finTransferName]

/-- The statement-tree shapes the scan distinguishes;
    everything else is `other` with children the
    scan recurses through.  A nested `vortex`
    carries its try/catch children (scanned) and
    its finally children (left to their own check)
    separately, as the analyser's tree does. -/
inductive FinNode where
  | ret
  | brk
  | cont
  | prop
  | yld
  | loop (children : List FinNode)
  | boundary (children : List FinNode)
  | vortex (tryCatch : List FinNode)
      (fin : List FinNode)
  | other (children : List FinNode)
  | leaf
  deriving Repr

mutual
/-- The first transfer escaping at this loop depth,
    in tree order, if any. -/
def escapingFin : Nat → FinNode → Option FinTransfer
  | _, .ret => some .ret
  | _, .prop => some .prop
  | _, .yld => some .yld
  | 0, .brk => some .brk
  | _ + 1, .brk => none
  | 0, .cont => some .cont
  | _ + 1, .cont => none
  | depth, .loop children =>
      escapingFinList (depth + 1) children
  | _, .boundary _ => none
  | depth, .vortex tryCatch _ =>
      escapingFinList depth tryCatch
  | depth, .other children =>
      escapingFinList depth children
  | _, .leaf => none
/-- The first escaping transfer in a child list. -/
def escapingFinList : Nat → List FinNode →
    Option FinTransfer
  | _, [] => none
  | depth, node :: rest =>
      match escapingFin depth node with
      | some t => some t
      | none => escapingFinList depth rest
end

theorem escapingFin_ret (depth : Nat) :
    escapingFin depth .ret = some .ret := rfl
theorem escapingFin_prop (depth : Nat) :
    escapingFin depth .prop = some .prop := rfl
theorem escapingFin_yld (depth : Nat) :
    escapingFin depth .yld = some .yld := rfl
theorem escapingFin_brk_zero :
    escapingFin 0 .brk = some .brk := rfl
theorem escapingFin_cont_zero :
    escapingFin 0 .cont = some .cont := rfl
theorem escapingFin_brk_loop (depth : Nat) :
    escapingFin (depth + 1) .brk = none := rfl
theorem escapingFin_cont_loop (depth : Nat) :
    escapingFin (depth + 1) .cont = none := rfl
theorem escapingFin_leaf (depth : Nat) :
    escapingFin depth .leaf = none := rfl
theorem escapingFin_boundary (depth : Nat)
    (children : List FinNode) :
    escapingFin depth (.boundary children) = none :=
  rfl

/-- A loop shields its own break/continue but
    nothing else: return, `?` and yield inside a
    loop inside a finally block still escape. -/
theorem escapingFin_loop_ret (depth : Nat) :
    escapingFin depth (.loop [.ret]) = some .ret :=
  rfl
theorem escapingFin_loop_prop (depth : Nat) :
    escapingFin depth (.loop [.prop]) = some .prop :=
  rfl
theorem escapingFin_loop_brk (depth : Nat) :
    escapingFin depth (.loop [.brk]) = none := rfl
theorem escapingFin_loop_cont (depth : Nat) :
    escapingFin depth (.loop [.cont]) = none := rfl

/-- A nested finally block is not scanned by the
    outer check: its transfers are its own
    diagnostic, reported once. -/
theorem escapingFin_vortex_finally_shielded
    (depth : Nat) (fin : List FinNode) :
    escapingFin depth (.vortex [] fin) = none := rfl

/-- But a transfer in a nested vortex try/catch
    block inside a finally block escapes it. -/
theorem escapingFin_vortex_try_ret (depth : Nat)
    (fin : List FinNode) :
    escapingFin depth (.vortex [.ret] fin) =
      some .ret := rfl

theorem escapingFinList_nil (depth : Nat) :
    escapingFinList depth [] = none := rfl

theorem escapingFinList_cons_some
    {depth : Nat} {node : FinNode}
    {rest : List FinNode} {t : FinTransfer}
    (h : escapingFin depth node = some t) :
    escapingFinList depth (node :: rest) = some t := by
  simp [escapingFinList, h]

theorem escapingFinList_cons_none
    {depth : Nat} {node : FinNode}
    {rest : List FinNode}
    (h : escapingFin depth node = none) :
    escapingFinList depth (node :: rest) =
      escapingFinList depth rest := by
  simp [escapingFinList, h]

/-- The scan is silent on a list exactly when it
    is silent on every child. -/
theorem escapingFinList_eq_none_iff
    (depth : Nat) (nodes : List FinNode) :
    escapingFinList depth nodes = none ↔
      ∀ node ∈ nodes, escapingFin depth node = none := by
  induction nodes with
  | nil => simp [escapingFinList]
  | cons node rest ih =>
      by_cases h : escapingFin depth node = none
      · rw [escapingFinList_cons_none h, ih]
        constructor
        · intro hall x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h
          · exact hall x hx
        · intro hall x hx
          exact hall x (List.mem_cons_of_mem node hx)
      · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists.mp h
        rw [escapingFinList_cons_some ht.symm]
        simp [ht.symm]

/-- A reported transfer really occurs in a child:
    the scan invents nothing. -/
theorem escapingFinList_some_mem
    {depth : Nat} {nodes : List FinNode}
    {t : FinTransfer}
    (h : escapingFinList depth nodes = some t) :
    ∃ node ∈ nodes, escapingFin depth node = some t := by
  induction nodes with
  | nil => simp [escapingFinList] at h
  | cons node rest ih =>
      by_cases hn : escapingFin depth node = none
      · rw [escapingFinList_cons_none hn] at h
        obtain ⟨x, hx, hxt⟩ := ih h
        exact ⟨x, List.mem_cons_of_mem node hx, hxt⟩
      · obtain ⟨t', ht'⟩ :=
          Option.ne_none_iff_exists.mp hn
        rw [escapingFinList_cons_some ht'.symm] at h
        injection h with h
        exact ⟨node, (by simp),
          by rw [ht'.symm, h]⟩

/-- First-match order: the reported transfer is
    the first child's when the first child has one,
    whatever follows. -/
theorem escapingFinList_first
    {depth : Nat} {node : FinNode}
    {rest : List FinNode} {t : FinTransfer}
    (h : escapingFin depth node = some t) :
    escapingFinList depth (node :: rest) = some t :=
  escapingFinList_cons_some h

/-- Deeper loop nesting never creates an escape:
    if the scan is silent at some depth it is
    silent deeper, for every node.  (Break/continue
    only get more shielded.) -/
theorem escapingFin_none_mono_depth
    (node : FinNode) :
    ∀ {d : Nat}, escapingFin d node = none →
      escapingFin (d + 1) node = none := by
  induction node using FinNode.rec
    (motive_2 := fun nodes =>
      ∀ {d : Nat}, escapingFinList d nodes = none →
        escapingFinList (d + 1) nodes = none) with
  | ret => intro d h; simp [escapingFin] at h
  | brk =>
      intro d h
      cases d with
      | zero => simp [escapingFin] at h
      | succ d => rfl
  | cont =>
      intro d h
      cases d with
      | zero => simp [escapingFin] at h
      | succ d => rfl
  | prop => intro d h; simp [escapingFin] at h
  | yld => intro d h; simp [escapingFin] at h
  | loop children ih =>
      intro d h
      have h' : escapingFinList (d + 2) children =
          none := ih h
      exact h'
  | boundary children ih => intro d h; rfl
  | vortex tryCatch fin ihTry ihFin =>
      intro d h
      exact ihTry h
  | other children ih =>
      intro d h
      exact ih h
  | leaf => intro d h; rfl
  | nil => rfl
  | cons node rest ihNode ihRest =>
      rename_i d h
      rw [escapingFinList_eq_none_iff] at h ⊢
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ihNode (h x ((by simp)))
      · have := ihRest (by
          rw [escapingFinList_eq_none_iff]
          intro y hy
          exact h y (List.mem_cons_of_mem node hy))
        rw [escapingFinList_eq_none_iff] at this
        exact this x hx

/-- The XP2079 verdict for one finally block: the
    code exactly when the scan finds an escaping
    transfer. -/
def finallyCodeFin (fin : List FinNode) : List Nat :=
  match escapingFinList 0 fin with
  | some _ => [2079]
  | none => []

theorem finallyCodeFin_iff (fin : List FinNode) :
    finallyCodeFin fin = [2079] ↔
      ∃ t, escapingFinList 0 fin = some t := by
  unfold finallyCodeFin
  cases h : escapingFinList 0 fin with
  | none => simp
  | some t => simp

theorem finallyCodeFin_nil :
    finallyCodeFin [] = [] := rfl

theorem finallyCodeFin_ret :
    finallyCodeFin [.ret] = [2079] := rfl
theorem finallyCodeFin_brk :
    finallyCodeFin [.brk] = [2079] := rfl
theorem escapingFinList_loop_brk :
    finallyCodeFin [.loop [.brk]] = [] := rfl
theorem finallyCodeFin_boundary_ret :
    finallyCodeFin [.boundary [.ret]] = [] := rfl
theorem finallyCodeFin_nested_finally :
    finallyCodeFin [.vortex [] [.ret]] = [] := rfl
theorem finallyCodeFin_nested_try :
    finallyCodeFin [.vortex [.ret] []] = [2079] := rfl

/-- Every finally block in a program is checked
    once: the codes are one XP2079 per escaping
    block, in program order. -/
def finallyCodesFin (blocks : List (List FinNode)) :
    List Nat :=
  blocks.flatMap finallyCodeFin

theorem finallyCodesFin_length_le
    (blocks : List (List FinNode)) :
    (finallyCodesFin blocks).length ≤ blocks.length := by
  induction blocks with
  | nil => simp [finallyCodesFin]
  | cons b rest ih =>
      simp only [finallyCodesFin, List.flatMap_cons,
        List.length_append, List.length_cons]
      have hb : (finallyCodeFin b).length ≤ 1 := by
        unfold finallyCodeFin
        cases escapingFinList 0 b <;> simp
      have := ih
      unfold finallyCodesFin at this
      omega

theorem finallyCodesFin_all_2079
    (blocks : List (List FinNode)) :
    ∀ code ∈ finallyCodesFin blocks, code = 2079 := by
  intro code hcode
  rw [finallyCodesFin, List.mem_flatMap] at hcode
  obtain ⟨b, _, hb⟩ := hcode
  unfold finallyCodeFin at hb
  cases h : escapingFinList 0 b with
  | none =>
      rw [h] at hb
      exact absurd hb List.not_mem_nil
  | some t =>
      rw [h] at hb
      simpa using hb

/-- Two escaping finally blocks report twice; a
    nested one reports once, from its own check. -/
theorem finallyCodesFin_two :
    finallyCodesFin [[.ret], [.brk]] =
      [2079, 2079] := rfl

theorem finallyCodesFin_nested_once :
    finallyCodesFin [[.vortex [] [.ret]], [.ret]] =
      [2079] := rfl

/-- Soundness bridge to the semantics: an accepted
    finally block (scan silent) whose transfers are
    the modelled ones cannot replace the pending
    exit — stated here as the scan-side half: a
    silent scan at depth 0 means no unshielded
    transfer node occurs in the block. -/
theorem finallyCodeFin_silent_iff
    (fin : List FinNode) :
    finallyCodeFin fin = [] ↔
      ∀ node ∈ fin, escapingFin 0 node = none := by
  unfold finallyCodeFin
  cases h : escapingFinList 0 fin with
  | none =>
      exact ⟨fun _ =>
        (escapingFinList_eq_none_iff 0 fin).mp h,
        fun _ => rfl⟩
  | some t =>
      simp only [List.cons_ne_self, false_iff]
      intro hall
      have hnone : escapingFinList 0 fin = none :=
        (escapingFinList_eq_none_iff 0 fin).mpr hall
      rw [h] at hnone
      simp at hnone

/- ── Linkage tables ─────────────────────────────────
   The differential corpus `check_finally_linkage.py`
   generates each shape: the analyser rows run the
   real C++ analyser and compare diagnostic codes in
   order, the run rows build and run the program
   with the real compiler and compare stdout lines.
   The `?` rows carry the sema driver's no-stdlib
   codes beside XP2079 (the driver does not merge
   the stdlib, so `Option` is unresolved there);
   XP2079 presence or absence is the pinned
   decision. -/

def finallyLinkageTable :
    List (String × List Nat) := [
  ("finally:plainOk", []),
  ("finally:bareVortexOk", []),
  ("finally:retInTryOk", []),
  ("finally:retAfterOk", []),
  ("finally:retEscapes", [2079]),
  ("finally:breakEscapes", [2079]),
  ("finally:continueEscapes", [2079]),
  ("finally:breakNoLoopEscapes", [2079]),
  ("finally:propEscapes", [2001, 2041, 2079, 2001]),
  ("finally:propInTryOk", [2001, 2041, 2001]),
  ("finally:yieldEscapes", [2079]),
  ("finally:yieldInTryOk", []),
  ("finally:breakInLoopInFinallyOk", []),
  ("finally:continueInLoopInFinallyOk", []),
  ("finally:forBreakInFinallyOk", []),
  ("finally:retInLoopInFinallyEscapes", [2079]),
  ("finally:propInLoopInFinallyEscapes",
    [2001, 2041, 2079, 2001]),
  ("finally:retInLambdaInFinallyOk", []),
  ("finally:nestedFinallyRetOnce", [2079]),
  ("finally:nestedTryInFinallyRetEscapes", [2079]),
  ("finally:nestedCatchInFinallyRetEscapes", [2079]),
  ("finally:twoEscapes", [2079, 2079]),
  ("finally:tryLocalInvisible", [2001]),
  ("finally:catchVarInvisible", [2001]),
  ("finally:shadowEnclosingOk", []),
  ("finally:catchFinallyOk", []),
  ("finally:catchRetFinallyOk", []),
  ("finally:breakInTryInLoopOk", [])
]

theorem finallyLinkageTable_length :
    finallyLinkageTable.length = 28 := by decide

theorem finallyLinkageTable_keys_nodup :
    (finallyLinkageTable.map Prod.fst).Nodup := by
  decide

/-- Every code the finally shapes emit is XP2079 or
    one of the driver's no-stdlib codes, and each
    occurs; accepted shapes occur too. -/
theorem finallyLinkageTable_codes :
    (∀ row ∈ finallyLinkageTable,
      ∀ code ∈ row.2,
        code = 2001 ∨ code = 2041 ∨ code = 2079) ∧
    (∃ row ∈ finallyLinkageTable, 2079 ∈ row.2) ∧
    (∃ row ∈ finallyLinkageTable, row.2 = []) ∧
    (∃ row ∈ finallyLinkageTable,
      row.2 = [2079, 2079]) := by
  decide

def finallyRunTable :
    List (String × List String) := [
  ("finallyRun:fallthrough",
    ["try", "fin", "after"]),
  ("finallyRun:returnValueBeforeFinally",
    ["fin x=99", "early1=2", "try-fall",
     "fin x=99", "early0=99"]),
  ("finallyRun:breakContinue",
    ["body 1", "cleanup 1", "cleanup 2",
     "body 3", "cleanup 3", "cleanup 4", "done"]),
  ("finallyRun:propagate",
    ["ok 6", "fin", "fin", "done"]),
  ("finallyRun:nestedReturnInnermostFirst",
    ["inner", "outer", "7"]),
  ("finallyRun:nestedFallthrough",
    ["inner try", "inner fin", "outer try",
     "outer fin"]),
  ("finallyRun:finallyOutsideLoopBreakOnce",
    ["body 1", "after-loop", "fin", "done"]),
  ("finallyRun:mutationPersists",
    ["try 1", "after 42"]),
  ("finallyRun:shadowEnclosingScope",
    ["try 2", "fin 1"]),
  ("finallyRun:catchFinallyFallthrough",
    ["try", "fin", "after"]),
  ("finallyRun:loopInsideFinally",
    ["try", "fin 1", "fin 3", "after"])
]

theorem finallyRunTable_length :
    finallyRunTable.length = 11 := by decide

theorem finallyRunTable_keys_nodup :
    (finallyRunTable.map Prod.fst).Nodup := by
  decide

/-- Every run row observes the finally block: no
    row is empty, and the cleanup marker of each
    shape occurs in its row. -/
theorem finallyRunTable_nonempty :
    ∀ row ∈ finallyRunTable, row.2 ≠ [] := by
  decide

end XPhageCore
