/- XPhage formal core — Optimisation: copy/dead/inline/LICM/scheduling/SCCP/SSA passes.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.Parser

namespace XPhageCore

/- ── Copy propagation across statements ──

   The constant-propagation section above
   propagates a register whose value is a known
   literal; its honest-scope note names the next
   gap: a copy of an unknown register does not
   propagate.  This section adds that pass for
   the single-thread fragment: a forward
   known-copy environment threaded through
   sequencing, branches and bounded repeats,
   substituting the source register at every use
   of its copy.  Of the remaining optimization
   gaps this is the one the fragment fits best:
   inlining has no call form to inline in
   `OpStmt`, and dead-assignment elimination
   cannot keep this model's exact observation
   (final registers are observable, so a dead
   assignment is not removable here); copy
   propagation keeps the exact relation.

   Primary sources for the shape.  Gary A.
   Kildall, "A unified approach to global
   program optimization", POPL 1973: global
   optimization facts form a pool at each
   program point, a statement's transfer
   function generates and kills facts, and the
   pool at a merge is the intersection of the
   pools on the incoming paths, so only facts
   true on every path are used.  The pass below
   is that shape at fragment scale: the pool is
   the copy environment, assignment and reads
   kill, and the join keeps a copy fact only
   when both arms agree on it.  Mooly Sagiv,
   Thomas Reps & Susan Horwitz, "Precise
   interprocedural dataflow analysis via graph
   reachability", POPL 1995: copy-constant
   propagation is the analysis that interprets
   statements of the form `x := y` (and
   `x := c`) precisely; here the copy half is
   modelled on its own, intraprocedurally, and
   composed with the constant half below.
   Patrick Cousot & Radhia Cousot, POPL 1977,
   cited above: `CopyAgree` — every recorded
   copy really holds its source's value — is
   the soundness relation the abstract state
   must satisfy, proved preserved by every
   statement.  Ron Cytron et al., TOPLAS 1991
   (SSA), cited above, for what is still not
   modelled: in SSA form a copy is a renaming
   and propagation is substitution of the single
   definition; no SSA form, phi nodes or sparse
   worklist are modelled here.  Xavier Leroy,
   CACM 2009, for passes proved
   semantics-preserving and composed: the
   copy-then-constant pipeline below reuses each
   pass's preservation proof.  The rules and
   proofs are written in this file's own style;
   no code is taken from those works.

   Model.  `CopyEnv` maps a register to the
   source register it provably copies, or
   `none`.  `copyExpr` substitutes the source at
   every use and folds with the existing
   `optFoldAdd`/`optFoldEq`.  `copyOp env s`
   returns the transformed statement and the
   outgoing environment: an assignment whose
   substituted right-hand side is a register
   records the copy (the right-hand side is
   substituted first, so a chain `a := b;
   c := a` records `c` as a copy of `b`
   directly — chains formed by the pass
   collapse at the assignment), any other
   assignment records nothing, and every
   assignment or read kills not only its
   target's copy fact but every fact naming the
   target as source, since those copies no
   longer hold the target's new value; writes
   propagate into the written expression;
   sequencing threads the environment; a
   literal folded condition keeps only the
   selected branch and its outgoing
   environment; a non-literal condition
   transforms both arms and joins their
   environments by intersection; `repeatN`
   unrolls one analysed iteration at a time,
   as in the constant pass.  The copy
   assignment itself is kept: only uses are
   substituted.

   What is proved: substitution preserves every
   expression value under an agreeing
   environment; the join keeps exactly the copy
   facts both arms agree on; killing is sound
   for the target and its dependents; the pass
   preserves runs exactly in both directions —
   same trace, same final registers, same final
   memory — and the outgoing environment agrees
   with the final register file, so propagation
   is sound at every program point it reaches;
   from the empty environment agreement is free;
   the pass preserves the
   never-reads-the-scratch discipline under an
   environment that never names the scratch as
   a source, so an optimized elaborated program
   still meets lowering's hypothesis by
   derivation; the copy-then-constant pipeline
   preserves runs exactly; and concrete
   examples: a copy chain collapsing into a
   write, reassigning a source killing its
   copies, a read killing copies of its target,
   joins keeping agreed copies and losing
   disagreed ones, and the composed pipeline
   turning a copied constant into a literal.

   Honest scope.  This is a modelled pass for
   the modelled fragment, not the real
   optimizer: no SSA construction, sparse
   worklist or phi nodes, no copy-assignment
   removal or dead-assignment elimination
   (final registers are observable in this
   model, so the copy itself stays; removing it
   would need a liveness-based observation this
   model does not make), no copy coalescing or
   register allocation, no inlining (the
   fragment has no call form), loop-invariant
   code motion, strength reduction or
   instruction scheduling, no propagation over
   the concurrent layer (fences, spawn/join,
   locks) or into the unbounded-loop layer, the
   environment facts are one-step equalities
   (an arbitrary agreeing starting environment
   is substituted one step, not chased), and
   `repeatN` is unrolled in the transformed
   program, which a real pass would not do for
   large counts.  Dead-assignment elimination,
   inlining, LICM, scheduling and the full
   Wegman–Zadeck SCCP remain unmodelled.  No
   whole-language or Rust-level claim is made;
   the limitations section stays. -/

/-- Known-copy environment: `some x` means the
    register provably holds the same value as
    register `x` here. -/
abbrev CopyEnv := Nat → Option Nat

/-- The environment agrees with a register file:
    every recorded copy really holds its
    source's value. -/
def CopyAgree (env : CopyEnv) (regs : OpRegs) :
    Prop :=
  ∀ r x, env r = some x → regs r = regs x

/-- Kill every copy fact an assignment or read
    to `r` invalidates: `r`'s own fact, and
    every fact naming `r` as its source, since
    those copies hold `r`'s old value. -/
def copyKill (env : CopyEnv) (r : Nat) :
    CopyEnv :=
  fun q => if q = r ∨ env q = some r then none
    else env q

/-- Join at a control-flow merge: a copy fact
    survives only when both sides record the
    same source — Kildall's intersection of
    pools, reusing the constant pass's join. -/
def copyJoin (a b : CopyEnv) : CopyEnv :=
  constJoin a b

theorem copyJoin_some_iff {a b : CopyEnv}
    {r x : Nat} :
    copyJoin a b r = some x ↔
      a r = some x ∧ b r = some x :=
  constJoin_some_iff

/-- Substitute copy sources, then fold. -/
def copyExpr (env : CopyEnv) : OpExpr → OpExpr
  | .lit n => .lit n
  | .reg r =>
      match env r with
      | some x => .reg x
      | none => .reg r
  | .add a b =>
      optFoldAdd (copyExpr env a) (copyExpr env b)
  | .eq a b =>
      optFoldEq (copyExpr env a) (copyExpr env b)

theorem opEval_copyExpr {env : CopyEnv}
    {regs : OpRegs}
    (hagree : CopyAgree env regs) (e : OpExpr) :
    opEval regs (copyExpr env e) =
      opEval regs e := by
  induction e with
  | lit n => rfl
  | reg r =>
      simp only [copyExpr]
      split
      · rename_i x h
        simp [opEval, hagree r x h]
      · rfl
  | add a b iha ihb =>
      simp only [copyExpr, opEval_optFoldAdd,
        iha, ihb, opEval]
  | eq a b iha ihb =>
      simp only [copyExpr, opEval_optFoldEq,
        opEval, iha, ihb]

/-- The outgoing environment of an assignment:
    a substituted right-hand side that is a
    register records the copy after killing;
    anything else only kills. -/
def copyAssignEnv (env : CopyEnv) (r : Nat) :
    OpExpr → CopyEnv
  | .reg x =>
      constUpdate (copyKill env r) r (some x)
  | _ => copyKill env r

/-- Killing is sound: facts that survive name
    neither the target nor the target as source,
    so both sides of the equality are untouched
    by the update. -/
theorem copyKill_agree {env : CopyEnv}
    {regs : OpRegs}
    (hagree : CopyAgree env regs) {r v : Nat} :
    CopyAgree (copyKill env r)
      (opUpdate regs r v) := by
  intro q x hq
  unfold copyKill at hq
  split at hq
  · cases hq
  · rename_i hne
    have hqr : q ≠ r :=
      fun h => hne (Or.inl h)
    have hsrc : env q ≠ some r :=
      fun h => hne (Or.inr h)
    have hx : x ≠ r :=
      fun hxr => hsrc (by rw [hq, hxr])
    rw [opUpdate_ne hqr, opUpdate_ne hx]
    exact hagree q x hq

/-- Recording a copy is sound: after the
    assignment the target holds the substituted
    right-hand side's value, which for a
    register right-hand side is the source's
    value, and every surviving fact is sound by
    the kill lemma. -/
theorem copyAssignEnv_agree {env : CopyEnv}
    {regs : OpRegs}
    (hagree : CopyAgree env regs)
    {r : Nat} {e : OpExpr} :
    CopyAgree
      (copyAssignEnv env r (copyExpr env e))
      (opUpdate regs r (opEval regs e)) := by
  have hval : opEval regs (copyExpr env e) =
      opEval regs e :=
    opEval_copyExpr hagree e
  cases hce : copyExpr env e with
  | reg x =>
      show CopyAgree
        (constUpdate (copyKill env r) r
          (some x)) _
      intro q y hq
      by_cases hqr : q = r
      · subst hqr
        rw [constUpdate_self] at hq
        injection hq with hy
        subst hy
        rw [opUpdate_self]
        by_cases hxr : x = q
        · subst hxr
          rw [opUpdate_self]
        · rw [opUpdate_ne hxr]
          rw [hce] at hval
          exact hval.symm
      · rw [constUpdate_ne hqr] at hq
        exact copyKill_agree
          (v := opEval regs e) hagree q y hq
  | lit n =>
      exact copyKill_agree hagree
  | add a b =>
      exact copyKill_agree hagree
  | eq a b =>
      exact copyKill_agree hagree

theorem copyJoin_agree_left {a b : CopyEnv}
    {regs : OpRegs}
    (ha : CopyAgree a regs) :
    CopyAgree (copyJoin a b) regs := by
  intro r x h
  exact ha r x (copyJoin_some_iff.mp h).1

theorem copyJoin_agree_right {a b : CopyEnv}
    {regs : OpRegs}
    (hb : CopyAgree b regs) :
    CopyAgree (copyJoin a b) regs := by
  intro r x h
  exact hb r x (copyJoin_some_iff.mp h).2

/-- One forward copy-propagation pass: transform
    the statement and compute the outgoing
    known-copy environment. -/
def copyOp (env : CopyEnv) : OpStmt →
    OpStmt × CopyEnv
  | .skip => (.skip, env)
  | .assign r e =>
      let e' := copyExpr env e
      (.assign r e', copyAssignEnv env r e')
  | .plainWrite loc e =>
      (.plainWrite loc (copyExpr env e), env)
  | .plainRead loc r =>
      (.plainRead loc r, copyKill env r)
  | .acquireRead loc r =>
      (.acquireRead loc r, copyKill env r)
  | .releaseWrite loc e =>
      (.releaseWrite loc (copyExpr env e), env)
  | .seq s1 s2 =>
      let (s1', env1) := copyOp env s1
      let (s2', env2) := copyOp env1 s2
      (.seq s1' s2', env2)
  | .ifElse e s1 s2 =>
      let e' := copyExpr env e
      match e' with
      | .lit 0 => copyOp env s2
      | .lit (_ + 1) => copyOp env s1
      | _ =>
          let (s1', env1) := copyOp env s1
          let (s2', env2) := copyOp env s2
          (.ifElse e' s1' s2', copyJoin env1 env2)
  | .repeatN 0 _ => (.skip, env)
  | .repeatN (n + 1) s =>
      -- unroll one analysed iteration at a time:
      -- each iteration is propagated with the
      -- copies actually known at its entry
      let (s', env1) := copyOp env s
      let (rest, env2) :=
        copyOp env1 (.repeatN n s)
      (.seq s' rest, env2)

theorem copyOp_skip (env : CopyEnv) :
    copyOp env .skip = (.skip, env) := by
  simp [copyOp]

theorem copyOp_assign (env : CopyEnv) (r : Nat)
    (e : OpExpr) :
    copyOp env (.assign r e) =
      (.assign r (copyExpr env e),
       copyAssignEnv env r (copyExpr env e)) := by
  simp [copyOp]

theorem copyOp_plainWrite (env : CopyEnv)
    (loc : Nat) (e : OpExpr) :
    copyOp env (.plainWrite loc e) =
      (.plainWrite loc (copyExpr env e), env) := by
  simp [copyOp]

theorem copyOp_plainRead (env : CopyEnv)
    (loc r : Nat) :
    copyOp env (.plainRead loc r) =
      (.plainRead loc r, copyKill env r) := by
  simp [copyOp]

theorem copyOp_acquireRead (env : CopyEnv)
    (loc r : Nat) :
    copyOp env (.acquireRead loc r) =
      (.acquireRead loc r, copyKill env r) := by
  simp [copyOp]

theorem copyOp_releaseWrite (env : CopyEnv)
    (loc : Nat) (e : OpExpr) :
    copyOp env (.releaseWrite loc e) =
      (.releaseWrite loc (copyExpr env e), env) := by
  simp [copyOp]

theorem copyOp_seq (env : CopyEnv)
    (s1 s2 : OpStmt) :
    copyOp env (.seq s1 s2) =
      (.seq (copyOp env s1).1
          (copyOp (copyOp env s1).2 s2).1,
       (copyOp (copyOp env s1).2 s2).2) := by
  simp [copyOp]

theorem copyOp_ifElse (env : CopyEnv) (e : OpExpr)
    (s1 s2 : OpStmt) :
    copyOp env (.ifElse e s1 s2) =
      match copyExpr env e with
      | .lit 0 => copyOp env s2
      | .lit (_ + 1) => copyOp env s1
      | _ => (.ifElse (copyExpr env e)
                (copyOp env s1).1
                (copyOp env s2).1,
              copyJoin (copyOp env s1).2
                (copyOp env s2).2) := by
  simp [copyOp]

theorem copyOp_repeatZero (env : CopyEnv)
    (s : OpStmt) :
    copyOp env (.repeatN 0 s) = (.skip, env) := by
  simp [copyOp]

theorem copyOp_repeatSucc (env : CopyEnv)
    (n : Nat) (s : OpStmt) :
    copyOp env (.repeatN (n + 1) s) =
      (.seq (copyOp env s).1
          (copyOp (copyOp env s).2
            (.repeatN n s)).1,
       (copyOp (copyOp env s).2
          (.repeatN n s)).2) := by
  simp [copyOp]

theorem copyOp_sound {tid : Nat} {s : OpStmt}
    {env : CopyEnv} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : CopyAgree env regs)
    (h : OpRun tid s regs mem trace regs' mem') :
    OpRun tid (copyOp env s).1 regs mem trace
      regs' mem' ∧
    CopyAgree (copyOp env s).2 regs' := by
  induction s generalizing env regs mem trace
      regs' mem' with
  | skip =>
      cases h
      rw [copyOp_skip]
      exact ⟨.skip, hagree⟩
  | assign r e =>
      cases h
      rw [copyOp_assign]
      constructor
      · show OpRun tid
          (.assign r (copyExpr env e)) _ _ _ _ _
        rw [← opEval_copyExpr hagree e]
        exact .assign
      · exact copyAssignEnv_agree hagree
  | plainWrite loc e =>
      cases h
      rw [copyOp_plainWrite]
      constructor
      · show OpRun tid
          (.plainWrite loc (copyExpr env e))
          _ _ _ _ _
        rw [← opEval_copyExpr hagree e]
        exact .plainWrite
      · exact hagree
  | plainRead loc r =>
      cases h
      rw [copyOp_plainRead]
      exact ⟨.plainRead, copyKill_agree hagree⟩
  | acquireRead loc r =>
      cases h
      rw [copyOp_acquireRead]
      exact ⟨.acquireRead, copyKill_agree hagree⟩
  | releaseWrite loc e =>
      cases h
      rw [copyOp_releaseWrite]
      constructor
      · show OpRun tid
          (.releaseWrite loc (copyExpr env e))
          _ _ _ _ _
        rw [← opEval_copyExpr hagree e]
        exact .releaseWrite
      · exact hagree
  | seq s1 s2 ih1 ih2 =>
      cases h with
      | seq h1 h2 =>
          rw [copyOp_seq]
          obtain ⟨h1', hagree1⟩ := ih1 hagree h1
          obtain ⟨h2', hagree2⟩ := ih2 hagree1 h2
          exact ⟨.seq h1' h2', hagree2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      rw [copyOp_ifElse]
      have hval :
          opEval regs (copyExpr env e) =
            opEval regs e :=
        opEval_copyExpr hagree e
      match he : copyExpr env e with
      | .lit 0 =>
          have h0 : opEval regs e = 0 := by
            rw [← hval, he]; rfl
          cases h with
          | ifThen hne _ => exact absurd h0 hne
          | ifElseBranch _ h2 => exact ih2 hagree h2
      | .lit (n + 1) =>
          have hne : opEval regs e ≠ 0 := by
            rw [← hval, he]; simp [opEval]
          cases h with
          | ifThen _ h1 => exact ih1 hagree h1
          | ifElseBranch h0 _ => exact absurd h0 hne
      | .reg r =>
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ :=
                ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                copyJoin_agree_left hagree1⟩
              rw [← he, hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ :=
                ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                copyJoin_agree_right hagree2⟩
              rw [← he, hval]; exact h0
      | .add a b =>
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ :=
                ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                copyJoin_agree_left hagree1⟩
              rw [← he, hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ :=
                ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                copyJoin_agree_right hagree2⟩
              rw [← he, hval]; exact h0
      | .eq a b =>
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ :=
                ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                copyJoin_agree_left hagree1⟩
              rw [← he, hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ :=
                ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                copyJoin_agree_right hagree2⟩
              rw [← he, hval]; exact h0
  | repeatN n s ih =>
      induction n generalizing env regs mem trace
          regs' mem' with
      | zero =>
          cases h
          rw [copyOp_repeatZero]
          exact ⟨.skip, hagree⟩
      | succ n ihn =>
          cases h with
          | repeatSucc h1 h2 =>
              rw [copyOp_repeatSucc]
              obtain ⟨h1', hagree1⟩ := ih hagree h1
              obtain ⟨h2', hagree2⟩ :=
                ihn hagree1 h2
              exact ⟨.seq h1' h2', hagree2⟩

theorem copyOp_complete {tid : Nat} {s : OpStmt}
    {env : CopyEnv} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : CopyAgree env regs)
    (h : OpRun tid (copyOp env s).1 regs mem trace
      regs' mem') :
    OpRun tid s regs mem trace regs' mem' ∧
    CopyAgree (copyOp env s).2 regs' := by
  induction s generalizing env regs mem trace
      regs' mem' with
  | skip =>
      rw [copyOp_skip] at h
      rw [copyOp_skip]
      cases h
      exact ⟨.skip, hagree⟩
  | assign r e =>
      rw [copyOp_assign] at h
      rw [copyOp_assign]
      cases h
      rw [opEval_copyExpr hagree e]
      constructor
      · show OpRun tid (.assign r e) _ _ _ _ _
        exact .assign
      · exact copyAssignEnv_agree hagree
  | plainWrite loc e =>
      rw [copyOp_plainWrite] at h
      rw [copyOp_plainWrite]
      cases h
      rw [opEval_copyExpr hagree e]
      constructor
      · show OpRun tid (.plainWrite loc e)
          _ _ _ _ _
        exact .plainWrite
      · exact hagree
  | plainRead loc r =>
      rw [copyOp_plainRead] at h
      rw [copyOp_plainRead]
      cases h
      exact ⟨.plainRead, copyKill_agree hagree⟩
  | acquireRead loc r =>
      rw [copyOp_acquireRead] at h
      rw [copyOp_acquireRead]
      cases h
      exact ⟨.acquireRead, copyKill_agree hagree⟩
  | releaseWrite loc e =>
      rw [copyOp_releaseWrite] at h
      rw [copyOp_releaseWrite]
      cases h
      rw [opEval_copyExpr hagree e]
      constructor
      · show OpRun tid (.releaseWrite loc e)
          _ _ _ _ _
        exact .releaseWrite
      · exact hagree
  | seq s1 s2 ih1 ih2 =>
      rw [copyOp_seq] at h
      rw [copyOp_seq]
      cases h with
      | seq h1 h2 =>
          obtain ⟨h1', hagree1⟩ := ih1 hagree h1
          obtain ⟨h2', hagree2⟩ := ih2 hagree1 h2
          exact ⟨.seq h1' h2', hagree2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      rw [copyOp_ifElse] at h
      have hval :
          opEval regs (copyExpr env e) =
            opEval regs e :=
        opEval_copyExpr hagree e
      match he : copyExpr env e with
      | .lit 0 =>
          have h0 : opEval regs e = 0 := by
            rw [← hval, he]; rfl
          rw [he] at h
          rw [copyOp_ifElse, he]
          obtain ⟨h2, hagree2⟩ := ih2 hagree h
          exact ⟨.ifElseBranch h0 h2, hagree2⟩
      | .lit (n + 1) =>
          have hne : opEval regs e ≠ 0 := by
            rw [← hval, he]; simp [opEval]
          rw [he] at h
          rw [copyOp_ifElse, he]
          obtain ⟨h1, hagree1⟩ := ih1 hagree h
          exact ⟨.ifThen hne h1, hagree1⟩
      | .reg r =>
          rw [he] at h
          rw [copyOp_ifElse, he]
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ :=
                ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                copyJoin_agree_left hagree1⟩
              rw [← hval, he]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ :=
                ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                copyJoin_agree_right hagree2⟩
              rw [← hval, he]; exact h0
      | .add a b =>
          rw [he] at h
          rw [copyOp_ifElse, he]
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ :=
                ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                copyJoin_agree_left hagree1⟩
              rw [← hval, he]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ :=
                ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                copyJoin_agree_right hagree2⟩
              rw [← hval, he]; exact h0
      | .eq a b =>
          rw [he] at h
          rw [copyOp_ifElse, he]
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ :=
                ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                copyJoin_agree_left hagree1⟩
              rw [← hval, he]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ :=
                ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                copyJoin_agree_right hagree2⟩
              rw [← hval, he]; exact h0
  | repeatN n s ih =>
      induction n generalizing env regs mem trace
          regs' mem' with
      | zero =>
          rw [copyOp_repeatZero] at h
          rw [copyOp_repeatZero]
          cases h
          exact ⟨.repeatZero, hagree⟩
      | succ n ihn =>
          rw [copyOp_repeatSucc] at h
          rw [copyOp_repeatSucc]
          cases h with
          | seq h1 h2 =>
              obtain ⟨h1', hagree1⟩ := ih hagree h1
              obtain ⟨h2', hagree2⟩ :=
                ihn hagree1 h2
              exact ⟨.repeatSucc h1' h2', hagree2⟩

/-- Copy propagation preserves runs exactly,
    from any agreeing environment. -/
theorem copyOp_run_iff {tid : Nat} {s : OpStmt}
    {env : CopyEnv} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : CopyAgree env regs) :
    OpRun tid (copyOp env s).1 regs mem trace
        regs' mem' ↔
      OpRun tid s regs mem trace regs' mem' :=
  ⟨fun h => (copyOp_complete hagree h).1,
   fun h => (copyOp_sound hagree h).1⟩

/-- From the empty environment no register is a
    known copy, so agreement is free. -/
theorem copyAgree_empty (regs : OpRegs) :
    CopyAgree (fun _ => none) regs := by
  intro r x h; cases h

/-- The environment never names the reserved
    scratch register as a copy source, so
    substitution cannot introduce a scratch
    read. -/
def CopyEnvNoTmp (tmp : Nat) (env : CopyEnv) :
    Prop :=
  ∀ r x, env r = some x → x ≠ tmp

theorem copyKill_noTmp {tmp : Nat}
    {env : CopyEnv} {r : Nat}
    (henv : CopyEnvNoTmp tmp env) :
    CopyEnvNoTmp tmp (copyKill env r) := by
  intro q x hq
  unfold copyKill at hq
  split at hq
  · cases hq
  · exact henv q x hq

theorem copyJoin_noTmp {tmp : Nat}
    {a b : CopyEnv}
    (ha : CopyEnvNoTmp tmp a) :
    CopyEnvNoTmp tmp (copyJoin a b) := by
  intro r x h
  exact ha r x (copyJoin_some_iff.mp h).1

/-- Substitution never introduces a read of the
    reserved scratch register, under an
    environment that never names it as a
    source. -/
theorem copyExpr_noTmp {tmp : Nat}
    {env : CopyEnv} {e : OpExpr}
    (henv : CopyEnvNoTmp tmp env)
    (h : ExprNoTmp tmp e) :
    ExprNoTmp tmp (copyExpr env e) := by
  induction e with
  | lit n => trivial
  | reg r =>
      simp only [copyExpr]
      split
      · rename_i x hr
        exact henv r x hr
      · exact h
  | add a b iha ihb =>
      have ha := iha h.1
      have hb := ihb h.2
      unfold copyExpr optFoldAdd
      split
      · trivial
      · exact hb
      · exact ha
      · exact ⟨ha, hb⟩
  | eq a b iha ihb =>
      have ha := iha h.1
      have hb := ihb h.2
      unfold copyExpr optFoldEq
      split
      · trivial
      · exact ⟨ha, hb⟩

theorem copyAssignEnv_noTmp {tmp : Nat}
    {env : CopyEnv} {r : Nat} {e : OpExpr}
    (henv : CopyEnvNoTmp tmp env)
    (h : ExprNoTmp tmp (copyExpr env e)) :
    CopyEnvNoTmp tmp
      (copyAssignEnv env r (copyExpr env e)) := by
  cases hce : copyExpr env e with
  | reg x =>
      show CopyEnvNoTmp tmp
        (constUpdate (copyKill env r) r (some x))
      intro q y hq
      by_cases hqr : q = r
      · subst hqr
        rw [constUpdate_self] at hq
        injection hq with hy
        subst hy
        rw [hce] at h
        exact h
      · rw [constUpdate_ne hqr] at hq
        exact copyKill_noTmp henv q y hq
  | lit n =>
      exact copyKill_noTmp henv
  | add a b =>
      exact copyKill_noTmp henv
  | eq a b =>
      exact copyKill_noTmp henv

/-- Copy propagation preserves the
    never-reads-the-scratch discipline, and its
    outgoing environment keeps the scratch out
    of source position, so the discipline is
    maintained at every program point. -/
theorem copyOp_noTmp {tmp : Nat} {env : CopyEnv}
    {s : OpStmt}
    (henv : CopyEnvNoTmp tmp env)
    (h : OpNoTmp tmp s) :
    OpNoTmp tmp (copyOp env s).1 ∧
    CopyEnvNoTmp tmp (copyOp env s).2 := by
  induction s generalizing env with
  | skip =>
      rw [copyOp_skip]
      exact ⟨trivial, henv⟩
  | assign r e =>
      rw [copyOp_assign]
      exact ⟨copyExpr_noTmp henv h,
        copyAssignEnv_noTmp henv
          (copyExpr_noTmp henv h)⟩
  | plainWrite loc e =>
      rw [copyOp_plainWrite]
      exact ⟨copyExpr_noTmp henv h, henv⟩
  | plainRead loc r =>
      rw [copyOp_plainRead]
      exact ⟨trivial, copyKill_noTmp henv⟩
  | acquireRead loc r =>
      rw [copyOp_acquireRead]
      exact ⟨trivial, copyKill_noTmp henv⟩
  | releaseWrite loc e =>
      rw [copyOp_releaseWrite]
      exact ⟨copyExpr_noTmp henv h, henv⟩
  | seq s1 s2 ih1 ih2 =>
      rw [copyOp_seq]
      obtain ⟨h1, henv1⟩ := ih1 henv h.1
      obtain ⟨h2, henv2⟩ := ih2 henv1 h.2
      exact ⟨⟨h1, h2⟩, henv2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      rw [copyOp_ifElse]
      have he' := copyExpr_noTmp henv h.1
      match he : copyExpr env e with
      | .lit 0 => exact ih2 henv h.2.2
      | .lit (_ + 1) => exact ih1 henv h.2.1
      | .reg r =>
          obtain ⟨h1, henv1⟩ := ih1 henv h.2.1
          obtain ⟨h2, _⟩ := ih2 henv h.2.2
          refine ⟨⟨?_, h1, h2⟩,
            copyJoin_noTmp henv1⟩
          rw [← he]; exact he'
      | .add a b =>
          obtain ⟨h1, henv1⟩ := ih1 henv h.2.1
          obtain ⟨h2, _⟩ := ih2 henv h.2.2
          refine ⟨⟨?_, h1, h2⟩,
            copyJoin_noTmp henv1⟩
          rw [← he]; exact he'
      | .eq a b =>
          obtain ⟨h1, henv1⟩ := ih1 henv h.2.1
          obtain ⟨h2, _⟩ := ih2 henv h.2.2
          refine ⟨⟨?_, h1, h2⟩,
            copyJoin_noTmp henv1⟩
          rw [← he]; exact he'
  | repeatN n s ih =>
      induction n generalizing env with
      | zero =>
          rw [copyOp_repeatZero]
          exact ⟨trivial, henv⟩
      | succ n ihn =>
          rw [copyOp_repeatSucc]
          obtain ⟨h1, henv1⟩ := ih henv h
          obtain ⟨h2, henv2⟩ := ihn henv1 h
          exact ⟨⟨h1, h2⟩, henv2⟩

/-- The copy-then-constant pipeline: copy
    propagation first, so a copied constant
    becomes a direct constant use the second
    pass folds.  Each pass starts from its empty
    environment. -/
def copyConstPipeline (s : OpStmt) : OpStmt :=
  (cpOp (fun _ => none)
    (copyOp (fun _ => none) s).1).1

/-- The composed pipeline preserves runs
    exactly: each pass's preservation proof is
    reused, not redone. -/
theorem copyConstPipeline_run_iff {tid : Nat}
    {s : OpStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess} :
    OpRun tid (copyConstPipeline s) regs mem
        trace regs' mem' ↔
      OpRun tid s regs mem trace regs' mem' :=
  (cpOp_run_iff (constAgree_empty regs)).trans
    (copyOp_run_iff (copyAgree_empty regs))

/-- Example: a copy chain collapses — `c := a`
    after `a := b` records `c` as a copy of `b`
    directly, and both uses in the write become
    the source. -/
example :
    (copyOp (fun _ => none)
      (.seq (.assign 1 (.reg 0))
        (.seq (.assign 2 (.reg 1))
          (.plainWrite 9
            (.add (.reg 2) (.reg 1)))))).1 =
    .seq (.assign 1 (.reg 0))
      (.seq (.assign 2 (.reg 0))
        (.plainWrite 9
          (.add (.reg 0) (.reg 0)))) := by
  simp [copyOp, copyExpr, copyAssignEnv,
    copyKill, constUpdate, optFoldAdd]

/-- Example: reassigning a source kills its
    copies, so the later use is not substituted
    with the source's new value. -/
example :
    (copyOp (fun _ => none)
      (.seq (.assign 1 (.reg 0))
        (.seq (.assign 0 (.lit 5))
          (.plainWrite 9 (.reg 1))))).1 =
    .seq (.assign 1 (.reg 0))
      (.seq (.assign 0 (.lit 5))
        (.plainWrite 9 (.reg 1))) ∧
    (copyOp (fun _ => none)
      (.seq (.assign 1 (.reg 0))
        (.assign 0 (.lit 5)))).2 1 = none := by
  constructor <;>
    simp [copyOp, copyExpr, copyAssignEnv,
      copyKill, constUpdate]

/-- Example: a read into a source kills copies
    of it — the observed value is unknown at
    compile time. -/
example :
    (copyOp (fun _ => none)
      (.seq (.assign 1 (.reg 0))
        (.plainRead 7 0))).2 1 = none := by
  simp [copyOp, copyExpr, copyAssignEnv,
    copyKill, constUpdate]

/-- Example: branches that agree on a copy keep
    it at the join; branches that disagree lose
    it. -/
example :
    (copyOp (fun _ => none)
      (.ifElse (.reg 3)
        (.assign 1 (.reg 0))
        (.assign 1 (.reg 0)))).2 1 = some 0 ∧
    (copyOp (fun _ => none)
      (.ifElse (.reg 3)
        (.assign 1 (.reg 0))
        (.assign 1 (.reg 2)))).2 1 = none := by
  constructor <;>
    simp [copyOp, copyExpr, copyAssignEnv,
      copyJoin, constJoin, constUpdate]

/-- Example: the composed pipeline turns a
    copied constant into a literal in the write,
    while the copy assignment itself stays. -/
example :
    copyConstPipeline
      (.seq (.assign 0 (.lit 2))
        (.seq (.assign 1 (.reg 0))
          (.plainWrite 9 (.reg 1)))) =
    .seq (.assign 0 (.lit 2))
      (.seq (.assign 1 (.lit 2))
        (.plainWrite 9 (.lit 2))) := by
  simp [copyConstPipeline, copyOp, copyExpr,
    copyAssignEnv, copyKill, cpOp, cpExpr,
    constUpdate, exprConst]

/- ── Dead-assignment elimination ──

   The copy-propagation section above keeps the
   copy assignment itself, and its honest-scope
   note names why: final registers are
   observable in this model, so under the exact
   observation (same trace, same final
   registers, same final memory) a dead
   assignment is not removable.  This section
   makes the observation weakening explicit
   and proves the pass under it: a backward
   liveness analysis computes, for a given
   live-out set, the registers whose incoming
   values the statement may still read, and an
   assignment whose target is not live-out is
   replaced by `skip`.  Writes, reads,
   acquire reads and release writes are never
   removed — they are the observable trace —
   and neither are branch conditions.  The
   preserved observation is: same trace, same
   final memory, and the same value in every
   live-out register; dead registers may
   differ, which is exactly the freedom the
   pass uses.

   Primary sources for the shape.  Gary A.
   Kildall, "A unified approach to global
   program optimization", POPL 1973, cited
   above: liveness is the backward instance of
   that framework — facts flow from a
   statement's successors to its entry, an
   assignment kills its target and generates
   the registers its right-hand side uses, and
   at a merge the pool is the union of the
   pools on the outgoing paths, since a
   register live on either path is live
   before the branch.  The pass below is that
   shape at fragment scale: `liveIn` is the
   backward transfer function and `dae`
   removes exactly the assignments the
   analysis proves dead.  Xavier Leroy,
   "Formal verification of a realistic
   compiler", CACM 2009 (CompCert), cited
   above: dead-code elimination there is
   proved against an observable-behaviour
   semantics in which only external events
   and final observable state count, not
   every register — the weakened observation
   here (`RegAgree` on the live-out set, same
   trace, same memory) is that idea stated
   for this fragment, and the two directions
   below are its preservation statement.
   Patrick Cousot & Radhia Cousot, POPL 1977,
   cited above: agreement on the live-in set
   is the soundness relation between the
   original and transformed register files,
   proved to imply agreement on the live-out
   set after the run.  The rules and proofs
   are written in this file's own style; no
   code is taken from those works.

   Model.  A `LiveRegs` is a decidable set of
   registers (distinct from the CFG-level
   `LiveSet` fixpoint modelled earlier).  `exprUses e` is the registers
   an expression reads.  `liveIn liveOut s`
   is the backward analysis: an assignment
   generates its right-hand side's uses and
   kills its target, a read kills its target
   (the observed value is defined there, not
   read from the register file), a write
   generates its expression's uses, a branch
   generates its condition's uses and unions
   both arms' live-in sets, sequencing feeds
   the second statement's live-in set as the
   first's live-out set, and `repeatN`
   unrolls one analysed iteration at a time,
   as in the constant and copy passes, so
   each iteration is analysed with the
   live-out set its successor iteration
   actually needs.  `dae liveOut s` replaces
   an assignment to a register outside
   `liveOut` by `skip` and recurses with the
   live-out set each substatement's
   continuation requires; every other
   statement form is kept verbatim.

   What is proved: expression values depend
   only on the registers the expression uses;
   both directions of preservation under the
   weakened observation — from register files
   agreeing on the live-in set, an original
   run is matched by a transformed run with
   the same trace and final memory and
   agreement on the live-out set, and a
   transformed run is matched by an original
   run likewise, so the pass neither loses
   nor invents observable behaviour; the
   same-input corollaries (same trace, same
   final memory, same live-out values); the
   composed copy-then-dead-assignment
   pipeline, in which the copy assignment
   the copy pass had to keep is removed
   exactly when its target is dead; the
   never-reads-the-scratch discipline is
   preserved, since removal introduces no
   reads; and concrete examples: an
   overwritten assignment removed, writes
   and reads kept even when nothing is live,
   branch assignments kept or removed by
   whether the continuation reads the target,
   and per-iteration liveness inside an
   unrolled repeat removing a different
   assignment in each iteration.

   Honest scope.  This is a modelled pass for
   the modelled fragment, not the real
   optimizer: liveness is computed by
   structural recursion with `repeatN`
   unrolled (no fixpoint iteration over a
   control-flow graph, no unbounded-loop
   layer, where liveness would need a least
   fixpoint), only assignments are removed
   (no dead-branch or unreachable-code
   elimination beyond the folded conditions
   of the earlier passes, no store-to-load
   forwarding), the live-out set is supplied
   by the caller rather than derived from a
   whole-program observation, and there is
   no propagation over the concurrent layer
   (fences, spawn/join, locks), where another
   thread could observe a register this
   analysis calls dead.  Inlining, LICM,
   scheduling and the full Wegman–Zadeck
   SCCP remain unmodelled.  No whole-language
   or Rust-level claim is made; the
   limitations section stays. -/

/-- A set of registers that may still be read:
    `live r = true` means register `r` is
    live. -/
abbrev LiveRegs := Nat → Bool

/-- The registers an expression reads. -/
def exprUses : OpExpr → LiveRegs
  | .lit _ => fun _ => false
  | .reg r => fun q => decide (q = r)
  | .add a b =>
      fun q => exprUses a q || exprUses b q
  | .eq a b =>
      fun q => exprUses a q || exprUses b q

theorem exprUses_reg_self (r : Nat) :
    exprUses (.reg r) r = true := by
  simp [exprUses]

theorem exprUses_lit (n q : Nat) :
    exprUses (.lit n) q = false :=
  rfl

/-- Union of live sets: live on either path
    is live before the merge. -/
def liveUnion (a b : LiveRegs) : LiveRegs :=
  fun r => a r || b r

/-- Kill a register: an assignment or read
    defines it, so its incoming value is not
    needed for that definition. -/
def liveKill (live : LiveRegs) (r : Nat) :
    LiveRegs :=
  fun q => if q = r then false else live q

/-- Backward liveness: the registers whose
    incoming values `s` may read, given the
    registers live after `s`.  Assignment and
    reads kill their target, expressions
    generate their uses, branches union. -/
def liveIn (liveOut : LiveRegs) : OpStmt →
    LiveRegs
  | .skip => liveOut
  | .assign r e =>
      liveUnion (exprUses e) (liveKill liveOut r)
  | .plainWrite _ e =>
      liveUnion (exprUses e) liveOut
  | .plainRead _ r => liveKill liveOut r
  | .acquireRead _ r => liveKill liveOut r
  | .releaseWrite _ e =>
      liveUnion (exprUses e) liveOut
  | .seq s1 s2 => liveIn (liveIn liveOut s2) s1
  | .ifElse e s1 s2 =>
      liveUnion (exprUses e)
        (liveUnion (liveIn liveOut s1)
          (liveIn liveOut s2))
  | .repeatN 0 _ => liveOut
  | .repeatN (n + 1) s =>
      liveIn (liveIn liveOut (.repeatN n s)) s

/-- Dead-assignment elimination: an assignment
    whose target is not live-out becomes
    `skip`; writes, reads, acquire reads,
    release writes and branch conditions are
    never removed.  Substatements are
    transformed under the live-out set their
    continuation requires, and `repeatN`
    unrolls one analysed iteration at a time,
    as in the constant and copy passes. -/
def dae (liveOut : LiveRegs) : OpStmt → OpStmt
  | .skip => .skip
  | .assign r e =>
      if liveOut r then .assign r e else .skip
  | .plainWrite loc e => .plainWrite loc e
  | .plainRead loc r => .plainRead loc r
  | .acquireRead loc r => .acquireRead loc r
  | .releaseWrite loc e => .releaseWrite loc e
  | .seq s1 s2 =>
      .seq (dae (liveIn liveOut s2) s1)
        (dae liveOut s2)
  | .ifElse e s1 s2 =>
      .ifElse e (dae liveOut s1) (dae liveOut s2)
  | .repeatN 0 _ => .skip
  | .repeatN (n + 1) s =>
      .seq (dae (liveIn liveOut (.repeatN n s)) s)
        (dae liveOut (.repeatN n s))

theorem dae_skip (liveOut : LiveRegs) :
    dae liveOut .skip = .skip := by
  simp [dae]

theorem dae_assign (liveOut : LiveRegs)
    (r : Nat) (e : OpExpr) :
    dae liveOut (.assign r e) =
      if liveOut r then .assign r e
      else .skip := by
  simp [dae]

theorem dae_plainWrite (liveOut : LiveRegs)
    (loc : Nat) (e : OpExpr) :
    dae liveOut (.plainWrite loc e) =
      .plainWrite loc e := by
  simp [dae]

theorem dae_plainRead (liveOut : LiveRegs)
    (loc r : Nat) :
    dae liveOut (.plainRead loc r) =
      .plainRead loc r := by
  simp [dae]

theorem dae_acquireRead (liveOut : LiveRegs)
    (loc r : Nat) :
    dae liveOut (.acquireRead loc r) =
      .acquireRead loc r := by
  simp [dae]

theorem dae_releaseWrite (liveOut : LiveRegs)
    (loc : Nat) (e : OpExpr) :
    dae liveOut (.releaseWrite loc e) =
      .releaseWrite loc e := by
  simp [dae]

theorem dae_seq (liveOut : LiveRegs)
    (s1 s2 : OpStmt) :
    dae liveOut (.seq s1 s2) =
      .seq (dae (liveIn liveOut s2) s1)
        (dae liveOut s2) := by
  simp [dae]

theorem dae_ifElse (liveOut : LiveRegs)
    (e : OpExpr) (s1 s2 : OpStmt) :
    dae liveOut (.ifElse e s1 s2) =
      .ifElse e (dae liveOut s1)
        (dae liveOut s2) := by
  simp [dae]

theorem dae_repeatZero (liveOut : LiveRegs)
    (s : OpStmt) :
    dae liveOut (.repeatN 0 s) = .skip := by
  simp [dae]

theorem dae_repeatSucc (liveOut : LiveRegs)
    (n : Nat) (s : OpStmt) :
    dae liveOut (.repeatN (n + 1) s) =
      .seq (dae (liveIn liveOut (.repeatN n s)) s)
        (dae liveOut (.repeatN n s)) := by
  simp [dae]

theorem liveIn_skip (liveOut : LiveRegs) :
    liveIn liveOut .skip = liveOut := by
  simp [liveIn]

theorem liveIn_seq (liveOut : LiveRegs)
    (s1 s2 : OpStmt) :
    liveIn liveOut (.seq s1 s2) =
      liveIn (liveIn liveOut s2) s1 := by
  simp [liveIn]

theorem liveIn_repeatZero (liveOut : LiveRegs)
    (s : OpStmt) :
    liveIn liveOut (.repeatN 0 s) = liveOut := by
  simp [liveIn]

theorem liveIn_repeatSucc (liveOut : LiveRegs)
    (n : Nat) (s : OpStmt) :
    liveIn liveOut (.repeatN (n + 1) s) =
      liveIn (liveIn liveOut (.repeatN n s)) s := by
  simp [liveIn]

/-- Two register files agree on a live set:
    every live register holds the same value
    in both.  This is the weakened observation
    dead-assignment elimination preserves. -/
def RegAgree (live : LiveRegs)
    (a b : OpRegs) : Prop :=
  ∀ r, live r = true → a r = b r

theorem regAgree_refl (live : LiveRegs)
    (regs : OpRegs) :
    RegAgree live regs regs :=
  fun _ _ => rfl

/-- Agreement on a larger live set implies
    agreement on any subset of it. -/
theorem regAgree_mono {live live' : LiveRegs}
    {a b : OpRegs}
    (hsub : ∀ r, live' r = true →
      live r = true)
    (hagree : RegAgree live a b) :
    RegAgree live' a b :=
  fun r hr => hagree r (hsub r hr)

/-- An expression's value depends only on the
    registers it uses. -/
theorem opEval_congr_of_agree {a b : OpRegs}
    {e : OpExpr}
    (hagree : RegAgree (exprUses e) a b) :
    opEval a e = opEval b e := by
  induction e with
  | lit n => rfl
  | reg r =>
      exact hagree r (exprUses_reg_self r)
  | add x y ihx ihy =>
      have hx : RegAgree (exprUses x) a b :=
        regAgree_mono
          (fun q hq => by
            simp [exprUses, liveUnion, hq])
          hagree
      have hy : RegAgree (exprUses y) a b :=
        regAgree_mono
          (fun q hq => by
            simp [exprUses, liveUnion, hq])
          hagree
      simp [opEval, ihx hx, ihy hy]
  | eq x y ihx ihy =>
      have hx : RegAgree (exprUses x) a b :=
        regAgree_mono
          (fun q hq => by
            simp [exprUses, liveUnion, hq])
          hagree
      have hy : RegAgree (exprUses y) a b :=
        regAgree_mono
          (fun q hq => by
            simp [exprUses, liveUnion, hq])
          hagree
      simp [opEval, ihx hx, ihy hy]

/-- Soundness: from register files agreeing on
    the live-in set, every original run is
    matched by a transformed run with the same
    trace, the same final memory, and
    agreement on the live-out set. -/
theorem dae_sound {tid : Nat} {s : OpStmt}
    {liveOut : LiveRegs}
    {regs regs0 regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : RegAgree (liveIn liveOut s)
      regs regs0)
    (h : OpRun tid s regs mem trace regs' mem') :
    ∃ regs'',
      OpRun tid (dae liveOut s) regs0 mem trace
        regs'' mem' ∧
      RegAgree liveOut regs' regs'' := by
  induction s generalizing liveOut regs regs0
      mem trace regs' mem' with
  | skip =>
      cases h
      rw [dae_skip]
      rw [liveIn_skip] at hagree
      exact ⟨regs0, .skip, hagree⟩
  | assign r e =>
      cases h
      by_cases hlive : liveOut r = true
      · have hval : opEval regs e =
            opEval regs0 e :=
          opEval_congr_of_agree
            (regAgree_mono
              (fun q hq => by
                simp [liveIn, liveUnion, hq])
              hagree)
        refine ⟨opUpdate regs0 r
            (opEval regs e), ?_, ?_⟩
        · rw [dae_assign]
          simp only [hlive, if_true]
          rw [hval]
          exact .assign
        · intro q hq
          by_cases hqr : q = r
          · subst hqr
            rw [opUpdate_self, opUpdate_self]
          · rw [opUpdate_ne hqr,
              opUpdate_ne hqr]
            exact hagree q (by
              simp [liveIn, liveUnion, liveKill,
                hqr, hq])
      · have hdead : liveOut r = false :=
          Bool.not_eq_true _ |>.mp hlive
        refine ⟨regs0, ?_, ?_⟩
        · rw [dae_assign]
          simp only [hdead, if_false]
          exact .skip
        · intro q hq
          have hqr : q ≠ r := by
            intro hqr
            subst hqr
            rw [hdead] at hq
            cases hq
          rw [opUpdate_ne hqr]
          exact hagree q (by
            simp [liveIn, liveUnion, liveKill,
              hqr, hq])
  | plainWrite loc e =>
      cases h
      have hval : opEval regs e =
          opEval regs0 e :=
        opEval_congr_of_agree
          (regAgree_mono
            (fun q hq => by
              simp [liveIn, liveUnion, hq])
            hagree)
      refine ⟨regs0, ?_, ?_⟩
      · rw [dae_plainWrite, hval]
        exact .plainWrite
      · exact regAgree_mono
          (fun q hq => by
            simp [liveIn, liveUnion, hq])
          hagree
  | plainRead loc r =>
      cases h
      rw [dae_plainRead]
      refine ⟨opUpdate regs0 r _, .plainRead,
        ?_⟩
      intro q hq
      by_cases hqr : q = r
      · subst hqr
        rw [opUpdate_self, opUpdate_self]
      · rw [opUpdate_ne hqr, opUpdate_ne hqr]
        exact hagree q (by
          simp [liveIn, liveKill, hqr, hq])
  | acquireRead loc r =>
      cases h
      rw [dae_acquireRead]
      refine ⟨opUpdate regs0 r _, .acquireRead,
        ?_⟩
      intro q hq
      by_cases hqr : q = r
      · subst hqr
        rw [opUpdate_self, opUpdate_self]
      · rw [opUpdate_ne hqr, opUpdate_ne hqr]
        exact hagree q (by
          simp [liveIn, liveKill, hqr, hq])
  | releaseWrite loc e =>
      cases h
      have hval : opEval regs e =
          opEval regs0 e :=
        opEval_congr_of_agree
          (regAgree_mono
            (fun q hq => by
              simp [liveIn, liveUnion, hq])
            hagree)
      refine ⟨regs0, ?_, ?_⟩
      · rw [dae_releaseWrite, hval]
        exact .releaseWrite
      · exact regAgree_mono
          (fun q hq => by
            simp [liveIn, liveUnion, hq])
          hagree
  | seq s1 s2 ih1 ih2 =>
      cases h with
      | seq h1 h2 =>
          rw [liveIn_seq] at hagree
          obtain ⟨regs1'', hr1, ha1⟩ :=
            ih1 hagree h1
          obtain ⟨regs2'', hr2, ha2⟩ :=
            ih2 ha1 h2
          rw [dae_seq]
          exact ⟨regs2'', .seq hr1 hr2, ha2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      have hval : opEval regs e =
          opEval regs0 e :=
        opEval_congr_of_agree
          (regAgree_mono
            (fun q hq => by
              simp [liveIn, liveUnion, hq])
            hagree)
      cases h with
      | ifThen hne h1 =>
          obtain ⟨regs'', hr, ha⟩ :=
            ih1 (liveOut := liveOut)
            (regAgree_mono
              (fun q hq => by
                simp [liveIn, liveUnion, hq])
              hagree) h1
          rw [dae_ifElse]
          exact ⟨regs'',
            .ifThen (by rw [← hval]; exact hne)
              hr, ha⟩
      | ifElseBranch h0 h2 =>
          obtain ⟨regs'', hr, ha⟩ :=
            ih2 (liveOut := liveOut)
            (regAgree_mono
              (fun q hq => by
                simp [liveIn, liveUnion, hq])
              hagree) h2
          rw [dae_ifElse]
          exact ⟨regs'',
            .ifElseBranch
              (by rw [← hval]; exact h0) hr, ha⟩
  | repeatN n s ih =>
      induction n generalizing liveOut regs regs0
          mem trace regs' mem' with
      | zero =>
          cases h
          rw [dae_repeatZero]
          rw [liveIn_repeatZero] at hagree
          exact ⟨regs0, .skip, hagree⟩
      | succ n ihn =>
          cases h with
          | repeatSucc h1 h2 =>
              rw [liveIn_repeatSucc] at hagree
              obtain ⟨regs1'', hr1, ha1⟩ :=
                ih hagree h1
              obtain ⟨regs2'', hr2, ha2⟩ :=
                ihn ha1 h2
              rw [dae_repeatSucc]
              exact ⟨regs2'', .seq hr1 hr2, ha2⟩

/-- Completeness: from register files agreeing
    on the live-in set, every transformed run
    is matched by an original run with the
    same trace, the same final memory, and
    agreement on the live-out set — the pass
    invents no observable behaviour. -/
theorem dae_complete {tid : Nat} {s : OpStmt}
    {liveOut : LiveRegs}
    {regs regs0 regs'' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : RegAgree (liveIn liveOut s)
      regs regs0)
    (h : OpRun tid (dae liveOut s) regs0 mem
      trace regs'' mem') :
    ∃ regs',
      OpRun tid s regs mem trace regs' mem' ∧
      RegAgree liveOut regs' regs'' := by
  induction s generalizing liveOut regs regs0
      mem trace regs'' mem' with
  | skip =>
      rw [dae_skip] at h
      cases h
      rw [liveIn_skip] at hagree
      exact ⟨regs, .skip, hagree⟩
  | assign r e =>
      by_cases hlive : liveOut r = true
      · rw [dae_assign] at h
        simp only [hlive, if_true] at h
        cases h
        have hval : opEval regs e =
            opEval regs0 e :=
          opEval_congr_of_agree
            (regAgree_mono
              (fun q hq => by
                simp [liveIn, liveUnion, hq])
              hagree)
        refine ⟨opUpdate regs r
            (opEval regs e), .assign, ?_⟩
        intro q hq
        by_cases hqr : q = r
        · subst hqr
          rw [opUpdate_self, opUpdate_self, hval]
        · rw [opUpdate_ne hqr, opUpdate_ne hqr]
          exact hagree q (by
            simp [liveIn, liveUnion, liveKill,
              hqr, hq])
      · have hdead : liveOut r = false :=
          Bool.not_eq_true _ |>.mp hlive
        rw [dae_assign] at h
        simp only [hdead, if_false] at h
        cases h
        refine ⟨opUpdate regs r
            (opEval regs e), .assign, ?_⟩
        intro q hq
        have hqr : q ≠ r := by
          intro hqr
          subst hqr
          rw [hdead] at hq
          cases hq
        rw [opUpdate_ne hqr]
        exact hagree q (by
          simp [liveIn, liveUnion, liveKill,
            hqr, hq])
  | plainWrite loc e =>
      rw [dae_plainWrite] at h
      cases h
      have hval : opEval regs e =
          opEval regs0 e :=
        opEval_congr_of_agree
          (regAgree_mono
            (fun q hq => by
              simp [liveIn, liveUnion, hq])
            hagree)
      refine ⟨regs, ?_, ?_⟩
      · show OpRun tid (.plainWrite loc e) regs
          mem [.plainWrite tid loc
            (opEval regs0 e)] regs
          (opUpdate mem loc (opEval regs0 e))
        rw [← hval]
        exact .plainWrite
      · exact regAgree_mono
          (fun q hq => by
            simp [liveIn, liveUnion, hq])
          hagree
  | plainRead loc r =>
      rw [dae_plainRead] at h
      cases h
      refine ⟨opUpdate regs r _, .plainRead,
        ?_⟩
      intro q hq
      by_cases hqr : q = r
      · subst hqr
        rw [opUpdate_self, opUpdate_self]
      · rw [opUpdate_ne hqr, opUpdate_ne hqr]
        exact hagree q (by
          simp [liveIn, liveKill, hqr, hq])
  | acquireRead loc r =>
      rw [dae_acquireRead] at h
      cases h
      refine ⟨opUpdate regs r _, .acquireRead,
        ?_⟩
      intro q hq
      by_cases hqr : q = r
      · subst hqr
        rw [opUpdate_self, opUpdate_self]
      · rw [opUpdate_ne hqr, opUpdate_ne hqr]
        exact hagree q (by
          simp [liveIn, liveKill, hqr, hq])
  | releaseWrite loc e =>
      rw [dae_releaseWrite] at h
      cases h
      have hval : opEval regs e =
          opEval regs0 e :=
        opEval_congr_of_agree
          (regAgree_mono
            (fun q hq => by
              simp [liveIn, liveUnion, hq])
            hagree)
      refine ⟨regs, ?_, ?_⟩
      · show OpRun tid (.releaseWrite loc e)
          regs mem [.releaseWrite tid loc
            (opEval regs0 e)] regs
          (opUpdate mem loc (opEval regs0 e))
        rw [← hval]
        exact .releaseWrite
      · exact regAgree_mono
          (fun q hq => by
            simp [liveIn, liveUnion, hq])
          hagree
  | seq s1 s2 ih1 ih2 =>
      rw [dae_seq] at h
      cases h with
      | seq h1 h2 =>
          rw [liveIn_seq] at hagree
          obtain ⟨regs1', hr1, ha1⟩ :=
            ih1 hagree h1
          obtain ⟨regs2', hr2, ha2⟩ :=
            ih2 ha1 h2
          exact ⟨regs2', .seq hr1 hr2, ha2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      have hval : opEval regs e =
          opEval regs0 e :=
        opEval_congr_of_agree
          (regAgree_mono
            (fun q hq => by
              simp [liveIn, liveUnion, hq])
            hagree)
      rw [dae_ifElse] at h
      cases h with
      | ifThen hne h1 =>
          obtain ⟨regs', hr, ha⟩ :=
            ih1 (liveOut := liveOut)
            (regAgree_mono
              (fun q hq => by
                simp [liveIn, liveUnion, hq])
              hagree) h1
          exact ⟨regs',
            .ifThen (by rw [hval]; exact hne)
              hr, ha⟩
      | ifElseBranch h0 h2 =>
          obtain ⟨regs', hr, ha⟩ :=
            ih2 (liveOut := liveOut)
            (regAgree_mono
              (fun q hq => by
                simp [liveIn, liveUnion, hq])
              hagree) h2
          exact ⟨regs',
            .ifElseBranch
              (by rw [hval]; exact h0) hr, ha⟩
  | repeatN n s ih =>
      induction n generalizing liveOut regs regs0
          mem trace regs'' mem' with
      | zero =>
          rw [dae_repeatZero] at h
          cases h
          rw [liveIn_repeatZero] at hagree
          exact ⟨regs, .repeatZero, hagree⟩
      | succ n ihn =>
          rw [dae_repeatSucc] at h
          cases h with
          | seq h1 h2 =>
              rw [liveIn_repeatSucc] at hagree
              obtain ⟨regs1', hr1, ha1⟩ :=
                ih hagree h1
              obtain ⟨regs2', hr2, ha2⟩ :=
                ihn ha1 h2
              exact ⟨regs2',
                .repeatSucc hr1 hr2, ha2⟩

/-- Same-input observation preservation: the
    transformed program, run from the same
    register file, emits the same trace, ends
    in the same memory, and agrees on every
    live-out register. -/
theorem dae_observation {tid : Nat}
    {s : OpStmt} {liveOut : LiveRegs}
    {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem') :
    ∃ regs'',
      OpRun tid (dae liveOut s) regs mem trace
        regs'' mem' ∧
      RegAgree liveOut regs' regs'' :=
  dae_sound (regAgree_refl _ regs) h

/-- Same-input observation preservation, other
    direction: a transformed run is matched
    by an original run with the same trace,
    final memory and live-out values. -/
theorem dae_observation_complete {tid : Nat}
    {s : OpStmt} {liveOut : LiveRegs}
    {regs regs'' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (h : OpRun tid (dae liveOut s) regs mem
      trace regs'' mem') :
    ∃ regs',
      OpRun tid s regs mem trace regs' mem' ∧
      RegAgree liveOut regs' regs'' :=
  dae_complete (regAgree_refl _ regs) h

/-- The copy-then-dead-assignment pipeline:
    copy propagation substitutes the source at
    every use, and dead-assignment elimination
    then removes the copy assignment itself
    exactly when its target is dead — the
    removal the copy pass alone could not
    make under the exact observation. -/
theorem copyDae_sound {tid : Nat} {s : OpStmt}
    {env : CopyEnv} {liveOut : LiveRegs}
    {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : CopyAgree env regs)
    (h : OpRun tid s regs mem trace regs' mem') :
    ∃ regs'',
      OpRun tid (dae liveOut (copyOp env s).1)
        regs mem trace regs'' mem' ∧
      RegAgree liveOut regs' regs'' :=
  dae_sound (regAgree_refl _ regs)
    (copyOp_sound hagree h).1

theorem copyDae_complete {tid : Nat}
    {s : OpStmt} {env : CopyEnv}
    {liveOut : LiveRegs}
    {regs regs'' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : CopyAgree env regs)
    (h : OpRun tid (dae liveOut (copyOp env s).1)
      regs mem trace regs'' mem') :
    ∃ regs',
      OpRun tid s regs mem trace regs' mem' ∧
      RegAgree liveOut regs' regs'' := by
  obtain ⟨regs', hr, ha⟩ :=
    dae_complete (regAgree_refl _ regs) h
  exact ⟨regs', (copyOp_complete hagree hr).1,
    ha⟩

/-- Elimination preserves the
    never-reads-the-scratch discipline:
    removing assignments introduces no reads,
    so an optimized elaborated program still
    meets lowering's hypothesis by derivation. -/
theorem dae_opNoTmp {tmp : Nat} {s : OpStmt}
    (h : OpNoTmp tmp s) (liveOut : LiveRegs) :
    OpNoTmp tmp (dae liveOut s) := by
  induction s generalizing liveOut with
  | skip => rw [dae_skip]; trivial
  | assign r e =>
      rw [dae_assign]
      split
      · exact h
      · trivial
  | plainWrite loc e => rw [dae_plainWrite]; exact h
  | plainRead loc r => rw [dae_plainRead]; trivial
  | acquireRead loc r =>
      rw [dae_acquireRead]; trivial
  | releaseWrite loc e =>
      rw [dae_releaseWrite]; exact h
  | seq s1 s2 ih1 ih2 =>
      rw [dae_seq]
      exact ⟨ih1 h.1 _, ih2 h.2 _⟩
  | ifElse e s1 s2 ih1 ih2 =>
      rw [dae_ifElse]
      exact ⟨h.1, ih1 h.2.1 _, ih2 h.2.2 _⟩
  | repeatN n s ih =>
      induction n generalizing liveOut with
      | zero => rw [dae_repeatZero]; trivial
      | succ n ihn =>
          rw [dae_repeatSucc]
          exact ⟨ih h _, ihn h _⟩

/-- Example: an overwritten assignment is
    dead — only the second value of register
    1 is live-out, so the first assignment is
    removed. -/
example :
    dae (fun r => decide (r = 1))
      (.seq (.assign 1 (.lit 5))
        (.assign 1 (.lit 7))) =
    .seq .skip (.assign 1 (.lit 7)) := by
  simp [dae, liveIn, liveUnion, liveKill,
    exprUses]

/-- Example: writes, reads, acquire reads and
    release writes are never removed, even
    when no register is live-out — they are
    the observable trace. -/
example :
    dae (fun _ => false)
      (.seq (.plainWrite 9 (.reg 1))
        (.seq (.plainRead 7 2)
          (.seq (.acquireRead 7 3)
            (.releaseWrite 9 (.reg 2))))) =
    .seq (.plainWrite 9 (.reg 1))
      (.seq (.plainRead 7 2)
        (.seq (.acquireRead 7 3)
          (.releaseWrite 9 (.reg 2)))) := by
  simp [dae]

/-- Example: branch assignments are kept when
    the continuation reads the target and
    removed in both arms when it does not. -/
example :
    dae (fun _ => false)
      (.seq
        (.ifElse (.reg 0)
          (.assign 1 (.lit 5))
          (.assign 1 (.lit 6)))
        (.plainWrite 9 (.reg 1))) =
    .seq
      (.ifElse (.reg 0)
        (.assign 1 (.lit 5))
        (.assign 1 (.lit 6)))
      (.plainWrite 9 (.reg 1)) ∧
    dae (fun _ => false)
      (.seq
        (.ifElse (.reg 0)
          (.assign 1 (.lit 5))
          (.assign 1 (.lit 6)))
        (.plainWrite 9 (.lit 0))) =
    .seq (.ifElse (.reg 0) .skip .skip)
      (.plainWrite 9 (.lit 0)) := by
  constructor <;>
    simp [dae, liveIn, liveUnion, liveKill,
      exprUses]

/-- Example: per-iteration liveness in an
    unrolled repeat — register 2 is live-out,
    so the first iteration's assignment to 2
    is overwritten by the second and removed,
    while the second iteration's assignment
    to 1 feeds nothing and is removed. -/
example :
    dae (fun r => decide (r = 2))
      (.repeatN 2
        (.seq (.assign 1 (.reg 1))
          (.assign 2 (.lit 3)))) =
    .seq (.seq (.assign 1 (.reg 1)) .skip)
      (.seq (.seq .skip (.assign 2 (.lit 3)))
        .skip) := by
  simp [dae, liveIn, liveUnion, liveKill,
    exprUses]

/- ── Inlining small pulses ──

   The copy-propagation section above notes
   inlining has no call form to inline in
   `OpStmt`.  This section adds the smallest
   call form that makes the question
   meaningful and proves the pass for it: a
   `CallStmt` is the single-thread fragment
   extended with `call body`, a zero-argument
   pulse whose body is an `OpStmt` sharing
   the caller's register file, and the pass
   splices the body in place of the call
   when the body is small enough.  A call
   whose body exceeds the size bound is kept
   as a call, as a real inliner keeps large
   callees out of line.

   Primary sources for the shape.  Steven S.
   Muchnick, "Advanced Compiler Design and
   Implementation", Morgan Kaufmann 1997,
   chapter 15 (procedure optimization):
   inlining replaces a call site with the
   callee body, gated by a size threshold so
   code growth stays bounded, and must
   preserve the observable behaviour of the
   call.  The pass below is that shape at
   fragment scale: `stmtSize` is the size
   measure, the bound is the threshold, and
   preservation is proved in both directions
   against the call semantics.  Xavier Leroy,
   CACM 2009 (CompCert), cited above, for
   passes proved semantics-preserving and
   composed: the inlined statement is an
   ordinary fragment statement, so the
   earlier passes apply to it unchanged.
   Andrew W. Appel, "Modern Compiler
   Implementation", Cambridge 1998, on
   inlining as the enabling step for
   interprocedural optimization — here the
   enabling is literal: after splicing, copy
   propagation and dead-assignment
   elimination see through what was a call
   boundary.  The rules and proofs are
   written in this file's own style; no code
   is taken from those works.

   Model.  `CallStmt` mirrors the fragment's
   control forms (`seq`, `ifElse`, `repeatN`)
   over two leaves: `base s`, an ordinary
   statement, and `call body`.  `CallRun` is
   the big-step semantics: a call runs its
   body, everything else mirrors `OpRun`.
   `inlineSmall bound` replaces `call body`
   by `base body` exactly when
   `stmtSize body ≤ bound`, and recurses
   through the control forms; the bound is a
   parameter, not a fixed constant, so the
   preservation proof covers every threshold
   a real inliner might choose.

   What is proved: preservation in both
   directions — a run of the original is a
   run of the inlined statement with the
   same trace, final registers and final
   memory, and conversely, so inlining
   neither loses nor invents behaviour; the
   pass never increases the number of call
   sites, and with a bound at least the
   largest body it removes every call; a
   call above the bound is kept verbatim;
   and concrete examples of a small pulse
   spliced into a sequence and a large one
   kept.

   Honest scope.  This is a modelled pass for
   the modelled fragment, not the real
   inliner: the pulse takes no arguments and
   returns no value, so there is no parameter
   binding, argument evaluation order, return
   plumbing or alpha-renaming to avoid
   capture — the body shares the caller's
   register file by construction, where a
   real pulse body would need its locals
   renamed apart from the caller's.  There
   are no recursive or mutually recursive
   calls (a body is an `OpStmt`, which has
   no call form), no separate compilation or
   cross-package inlining decision, no
   profile-guided or hotness threshold, and
   the size measure counts statements, not
   the real compiler's cost model.  LICM,
   scheduling and the full Wegman–Zadeck
   SCCP remain unmodelled.  No whole-language
   or Rust-level claim is made; the
   limitations section stays. -/

/-- Statement size: the inliner's cost
    measure, counting statement nodes. -/
def stmtSize : OpStmt → Nat
  | .skip => 1
  | .assign _ _ => 1
  | .plainWrite _ _ => 1
  | .plainRead _ _ => 1
  | .acquireRead _ _ => 1
  | .releaseWrite _ _ => 1
  | .seq s1 s2 => stmtSize s1 + stmtSize s2 + 1
  | .ifElse _ s1 s2 =>
      stmtSize s1 + stmtSize s2 + 1
  | .repeatN _ s => stmtSize s + 1

theorem stmtSize_pos (s : OpStmt) :
    0 < stmtSize s := by
  cases s <;> simp [stmtSize]

/-- The fragment extended with a call form:
    `call body` is a zero-argument pulse whose
    body shares the caller's register file. -/
inductive CallStmt where
  | base (s : OpStmt)
  | call (body : OpStmt)
  | seq (a b : CallStmt)
  | ifElse (e : OpExpr) (a b : CallStmt)
  | repeatN (n : Nat) (a : CallStmt)
  deriving DecidableEq, Repr

/-- Big-step semantics of the call fragment:
    a call runs its body; the control forms
    mirror `OpRun`. -/
inductive CallRun (tid : Nat) :
    CallStmt → OpRegs → OpMem →
      List SurfAccess → OpRegs → OpMem → Prop where
  | base {s : OpStmt} {regs regs' : OpRegs}
      {mem mem' : OpMem}
      {trace : List SurfAccess} :
      OpRun tid s regs mem trace regs' mem' →
      CallRun tid (.base s) regs mem trace
        regs' mem'
  | call {body : OpStmt} {regs regs' : OpRegs}
      {mem mem' : OpMem}
      {trace : List SurfAccess} :
      OpRun tid body regs mem trace regs' mem' →
      CallRun tid (.call body) regs mem trace
        regs' mem'
  | seq {a b : CallStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List SurfAccess} :
      CallRun tid a regs mem t1 regs1 mem1 →
      CallRun tid b regs1 mem1 t2 regs2 mem2 →
      CallRun tid (.seq a b) regs mem (t1 ++ t2)
        regs2 mem2
  | ifThen {e : OpExpr} {a b : CallStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List SurfAccess} :
      opEval regs e ≠ 0 →
      CallRun tid a regs mem trace regs' mem' →
      CallRun tid (.ifElse e a b) regs mem trace
        regs' mem'
  | ifElseBranch {e : OpExpr} {a b : CallStmt}
      {regs regs' : OpRegs} {mem mem' : OpMem}
      {trace : List SurfAccess} :
      opEval regs e = 0 →
      CallRun tid b regs mem trace regs' mem' →
      CallRun tid (.ifElse e a b) regs mem trace
        regs' mem'
  | repeatZero {a : CallStmt}
      {regs : OpRegs} {mem : OpMem} :
      CallRun tid (.repeatN 0 a) regs mem []
        regs mem
  | repeatSucc {n : Nat} {a : CallStmt}
      {regs regs1 regs2 : OpRegs}
      {mem mem1 mem2 : OpMem}
      {t1 t2 : List SurfAccess} :
      CallRun tid a regs mem t1 regs1 mem1 →
      CallRun tid (.repeatN n a) regs1 mem1 t2
        regs2 mem2 →
      CallRun tid (.repeatN (n + 1) a) regs mem
        (t1 ++ t2) regs2 mem2

/-- Inline small pulses: splice the body in
    place of the call when it fits the size
    bound, keep larger calls verbatim, and
    recurse through the control forms. -/
def inlineSmall (bound : Nat) :
    CallStmt → CallStmt
  | .base s => .base s
  | .call body =>
      if stmtSize body ≤ bound then .base body
      else .call body
  | .seq a b =>
      .seq (inlineSmall bound a)
        (inlineSmall bound b)
  | .ifElse e a b =>
      .ifElse e (inlineSmall bound a)
        (inlineSmall bound b)
  | .repeatN n a =>
      .repeatN n (inlineSmall bound a)

theorem inlineSmall_base (bound : Nat)
    (s : OpStmt) :
    inlineSmall bound (.base s) = .base s := by
  simp [inlineSmall]

theorem inlineSmall_call_of_le {bound : Nat}
    {body : OpStmt}
    (h : stmtSize body ≤ bound) :
    inlineSmall bound (.call body) =
      .base body := by
  simp [inlineSmall, h]

theorem inlineSmall_call_of_gt {bound : Nat}
    {body : OpStmt}
    (h : bound < stmtSize body) :
    inlineSmall bound (.call body) =
      .call body := by
  simp [inlineSmall, Nat.not_le.mpr h]

theorem inlineSmall_seq (bound : Nat)
    (a b : CallStmt) :
    inlineSmall bound (.seq a b) =
      .seq (inlineSmall bound a)
        (inlineSmall bound b) := by
  simp [inlineSmall]

theorem inlineSmall_ifElse (bound : Nat)
    (e : OpExpr) (a b : CallStmt) :
    inlineSmall bound (.ifElse e a b) =
      .ifElse e (inlineSmall bound a)
        (inlineSmall bound b) := by
  simp [inlineSmall]

theorem inlineSmall_repeatN (bound : Nat)
    (n : Nat) (a : CallStmt) :
    inlineSmall bound (.repeatN n a) =
      .repeatN n (inlineSmall bound a) := by
  simp [inlineSmall]

/-- Soundness: every run of the original is a
    run of the inlined statement, with the
    same trace, final registers and final
    memory, at every size bound. -/
theorem inlineSmall_sound {tid : Nat}
    {bound : Nat} {cs : CallStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : CallRun tid cs regs mem trace
      regs' mem') :
    CallRun tid (inlineSmall bound cs) regs mem
      trace regs' mem' := by
  induction cs generalizing regs mem trace
      regs' mem' with
  | base s =>
      rw [inlineSmall_base]
      exact h
  | call body =>
      cases h with
      | call hbody =>
          by_cases hle : stmtSize body ≤ bound
          · rw [inlineSmall_call_of_le hle]
            exact .base hbody
          · rw [inlineSmall_call_of_gt
              (Nat.lt_of_not_le hle)]
            exact .call hbody
  | seq a b iha ihb =>
      rw [inlineSmall_seq]
      cases h with
      | seq h1 h2 =>
          exact .seq (iha h1) (ihb h2)
  | ifElse e a b iha ihb =>
      rw [inlineSmall_ifElse]
      cases h with
      | ifThen hne h1 =>
          exact .ifThen hne (iha h1)
      | ifElseBranch h0 h2 =>
          exact .ifElseBranch h0 (ihb h2)
  | repeatN n a ih =>
      rw [inlineSmall_repeatN]
      induction n generalizing regs mem trace
          regs' mem' with
      | zero =>
          cases h
          exact .repeatZero
      | succ n ihn =>
          cases h with
          | repeatSucc h1 h2 =>
              exact .repeatSucc (ih h1) (ihn h2)

/-- Completeness: every run of the inlined
    statement is a run of the original, with
    the same trace, final registers and final
    memory — inlining invents no behaviour. -/
theorem inlineSmall_complete {tid : Nat}
    {bound : Nat} {cs : CallStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : CallRun tid (inlineSmall bound cs)
      regs mem trace regs' mem') :
    CallRun tid cs regs mem trace regs' mem' := by
  induction cs generalizing regs mem trace
      regs' mem' with
  | base s =>
      rw [inlineSmall_base] at h
      exact h
  | call body =>
      by_cases hle : stmtSize body ≤ bound
      · rw [inlineSmall_call_of_le hle] at h
        cases h with
        | base hbody => exact .call hbody
      · rw [inlineSmall_call_of_gt
          (Nat.lt_of_not_le hle)] at h
        exact h
  | seq a b iha ihb =>
      rw [inlineSmall_seq] at h
      cases h with
      | seq h1 h2 =>
          exact .seq (iha h1) (ihb h2)
  | ifElse e a b iha ihb =>
      rw [inlineSmall_ifElse] at h
      cases h with
      | ifThen hne h1 =>
          exact .ifThen hne (iha h1)
      | ifElseBranch h0 h2 =>
          exact .ifElseBranch h0 (ihb h2)
  | repeatN n a ih =>
      rw [inlineSmall_repeatN] at h
      induction n generalizing regs mem trace
          regs' mem' with
      | zero =>
          cases h
          exact .repeatZero
      | succ n ihn =>
          cases h with
          | repeatSucc h1 h2 =>
              exact .repeatSucc (ih h1) (ihn h2)

/-- Inlining preserves runs exactly, in both
    directions, at every size bound. -/
theorem inlineSmall_run_iff {tid : Nat}
    {bound : Nat} {cs : CallStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess} :
    CallRun tid (inlineSmall bound cs) regs mem
        trace regs' mem' ↔
      CallRun tid cs regs mem trace regs' mem' :=
  ⟨inlineSmall_complete, inlineSmall_sound⟩

/-- The number of call sites in a statement. -/
def callCount : CallStmt → Nat
  | .base _ => 0
  | .call _ => 1
  | .seq a b => callCount a + callCount b
  | .ifElse _ a b => callCount a + callCount b
  | .repeatN _ a => callCount a

/-- Inlining never increases the number of
    call sites. -/
theorem callCount_inlineSmall_le (bound : Nat)
    (cs : CallStmt) :
    callCount (inlineSmall bound cs) ≤
      callCount cs := by
  induction cs with
  | base s => simp [inlineSmall, callCount]
  | call body =>
      by_cases hle : stmtSize body ≤ bound
      · rw [inlineSmall_call_of_le hle]
        simp [callCount]
      · rw [inlineSmall_call_of_gt
          (Nat.lt_of_not_le hle)]
        exact Nat.le_refl _
  | seq a b iha ihb =>
      rw [inlineSmall_seq]
      simp only [callCount]
      omega
  | ifElse e a b iha ihb =>
      rw [inlineSmall_ifElse]
      simp only [callCount]
      omega
  | repeatN n a ih =>
      rw [inlineSmall_repeatN]
      simp only [callCount]
      exact ih

/-- The largest callee body in a statement:
    a bound at least this inlines every call. -/
def maxCallSize : CallStmt → Nat
  | .base _ => 0
  | .call body => stmtSize body
  | .seq a b => max (maxCallSize a) (maxCallSize b)
  | .ifElse _ a b =>
      max (maxCallSize a) (maxCallSize b)
  | .repeatN _ a => maxCallSize a

/-- With a bound at least the largest body,
    every call is inlined: no call sites
    remain. -/
theorem callCount_inlineSmall_of_bound
    {bound : Nat} {cs : CallStmt}
    (h : maxCallSize cs ≤ bound) :
    callCount (inlineSmall bound cs) = 0 := by
  induction cs with
  | base s => simp [inlineSmall, callCount]
  | call body =>
      rw [inlineSmall_call_of_le h]
      simp [callCount]
  | seq a b iha ihb =>
      rw [inlineSmall_seq]
      simp only [callCount, maxCallSize] at *
      rw [iha (by omega), ihb (by omega)]
  | ifElse e a b iha ihb =>
      rw [inlineSmall_ifElse]
      simp only [callCount, maxCallSize] at *
      rw [iha (by omega), ihb (by omega)]
  | repeatN n a ih =>
      rw [inlineSmall_repeatN]
      simp only [callCount, maxCallSize] at *
      exact ih h

/-- Example: a small pulse is spliced into
    the sequence at bound 3, while a pulse
    whose body exceeds the bound is kept as a
    call. -/
example :
    inlineSmall 3
      (.seq (.call (.assign 1 (.lit 5)))
        (.base (.plainWrite 9 (.reg 1)))) =
    .seq (.base (.assign 1 (.lit 5)))
      (.base (.plainWrite 9 (.reg 1))) ∧
    inlineSmall 3
      (.call
        (.seq (.assign 1 (.lit 5))
          (.seq (.assign 2 (.lit 6))
            (.assign 3 (.lit 7))))) =
    .call
      (.seq (.assign 1 (.lit 5))
        (.seq (.assign 2 (.lit 6))
          (.assign 3 (.lit 7)))) := by
  constructor <;>
    simp [inlineSmall, stmtSize]

/-- Example: inlining inside a repeat and a
    branch, at a bound covering both bodies,
    leaves no call sites. -/
example :
    callCount
      (inlineSmall 5
        (.repeatN 2
          (.ifElse (.reg 0)
            (.call (.assign 1 (.lit 5)))
            (.call (.assign 1 (.lit 6)))))) =
      0 := by
  simp [inlineSmall, stmtSize, callCount]

/- ── Loop-invariant code motion ──

   The dead-assignment section above removes
   work the continuation never reads; this
   section moves work the loop needlessly
   repeats.  An assignment at the head of a
   bounded repeat whose right-hand side reads
   only registers the loop body never writes,
   and whose target the rest of the body
   never writes, computes the same value on
   every iteration: it can be hoisted before
   the loop and executed once.  The hoist is
   stated for a loop known to run at least
   once — hoisting out of a zero-trip loop
   would execute an assignment the original
   never executes, changing the final
   register file, which is exactly the
   classic LICM side condition.

   Primary sources for the shape.  Steven S.
   Muchnick, "Advanced Compiler Design and
   Implementation", Morgan Kaufmann 1997,
   chapter 13 (loop optimization): a
   computation is loop-invariant when its
   operands are not modified in the loop,
   and it may be moved to the loop preheader
   when the move cannot change observable
   behaviour — in particular the block must
   execute whenever the original computation
   would, the zero-trip condition handled
   here by requiring at least one iteration.
   The pass below is that shape at fragment
   scale: `writesRegs` is the modified-in-
   loop analysis, `InvariantAssign` is the
   side condition, and `licmHoist` is the
   preheader move.
   Frances E. Allen, "Control flow analysis",
   ACM SIGPLAN Notices 1970, for the
   dataflow framing of loop optimizations
   this and the liveness pass share.  Xavier
   Leroy, CACM 2009 (CompCert), cited above,
   for the preservation statement: same
   trace, same final registers, same final
   memory, in both directions.  The rules
   and proofs are written in this file's own
   style; no code is taken from those works.

   Model.  `writesRegs s` is the set of
   registers a statement may define — an
   assignment's or read's target, unioned
   through the control forms; a run of `s`
   leaves every register outside that set
   unchanged, which is the frame lemma the
   hoist rests on.  The pattern is
   `repeatN n (seq (assign r e) s)`: the
   invariant assignment heads the body.
   `InvariantAssign r e s` states that
   neither `r` nor any register `e` reads is
   written by `s`, and `r` is not read by
   `e` itself.
   `licmHoist n r e s` is
   `seq (assign r e) (repeatN n s)`.

   What is proved: the frame lemma (a run
   changes only registers in `writesRegs`);
   the invariant value is stable across an
   iteration; and preservation in both
   directions for a loop running at least
   once — an original run is a hoisted run
   with the same trace, final registers and
   final memory, and conversely, so the
   hoist neither loses nor invents
   behaviour; plus concrete examples of the
   side condition accepting an invariant
   assignment and rejecting one whose
   operand the body writes.

   Honest scope.  This is a modelled pass for
   the modelled fragment, not the real loop
   optimizer: only an invariant assignment
   heading the body is hoisted (no general
   invariant computation buried in branches,
   no strength reduction, induction-variable
   elimination or loop rotation), the loop
   is the bounded `repeatN` known to run at
   least once (no unbounded-loop layer, no
   preheader insertion into a control-flow
   graph, no speculation safety question
   beyond the zero-trip condition because
   expressions here cannot trap), writes
   and reads are never hoisted — they are
   the observable trace — and there is no
   alias analysis because registers are the
   only storage the fragment's assignments
   touch.  Scheduling and the full
   Wegman–Zadeck SCCP remain unmodelled.  No
   whole-language or Rust-level claim is
   made; the limitations section stays. -/

/-- The registers a statement may define:
    assignment and read targets, unioned
    through the control forms. -/
def writesRegs : OpStmt → LiveRegs
  | .skip => fun _ => false
  | .assign r _ => fun q => decide (q = r)
  | .plainWrite _ _ => fun _ => false
  | .plainRead _ r => fun q => decide (q = r)
  | .acquireRead _ r => fun q => decide (q = r)
  | .releaseWrite _ _ => fun _ => false
  | .seq s1 s2 =>
      liveUnion (writesRegs s1) (writesRegs s2)
  | .ifElse _ s1 s2 =>
      liveUnion (writesRegs s1) (writesRegs s2)
  | .repeatN _ s => writesRegs s

/-- Frame lemma: a run changes only registers
    in `writesRegs` — every other register
    keeps its incoming value. -/
theorem opRun_writesRegs_frame {tid : Nat}
    {s : OpStmt} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (h : OpRun tid s regs mem trace regs' mem')
    {q : Nat} (hq : writesRegs s q = false) :
    regs' q = regs q := by
  induction h with
  | skip => rfl
  | assign =>
      rename_i r e regs mem
      have hqr : q ≠ r := by
        intro hqr
        subst hqr
        simp [writesRegs] at hq
      exact opUpdate_ne hqr
  | plainWrite => rfl
  | plainRead =>
      rename_i loc r v regs mem
      have hqr : q ≠ r := by
        intro hqr
        subst hqr
        simp [writesRegs] at hq
      exact opUpdate_ne hqr
  | acquireRead =>
      rename_i loc r v regs mem
      have hqr : q ≠ r := by
        intro hqr
        subst hqr
        simp [writesRegs] at hq
      exact opUpdate_ne hqr
  | releaseWrite => rfl
  | seq h1 h2 ih1 ih2 =>
      simp [writesRegs, liveUnion] at hq
      rw [ih2 hq.2, ih1 hq.1]
  | ifThen _ _ ih =>
      simp [writesRegs, liveUnion] at hq
      exact ih hq.1
  | ifElseBranch _ _ ih =>
      simp [writesRegs, liveUnion] at hq
      exact ih hq.2
  | repeatZero => rfl
  | repeatSucc _ _ ih1 ih2 =>
      rw [ih2 (by simpa [writesRegs] using hq),
        ih1 (by simpa [writesRegs] using hq)]

/-- The decidable LICM side condition for
    hoisting `assign r e` out of a loop whose
    remaining body is `s`: `e` does not read
    `r`, and `s` writes neither `r` nor any
    register `e` reads.  Stated as the
    invariance hypotheses the preservation
    proof consumes, checked register by
    register where it matters. -/
def InvariantAssign (r : Nat) (e : OpExpr)
    (s : OpStmt) : Prop :=
  exprUses e r = false ∧
  ∀ q, q = r ∨ exprUses e q = true →
    writesRegs s q = false

/-- The hoisted form: the invariant assignment
    once, before the loop, then the remaining
    body repeated. -/
def licmHoist (n : Nat) (r : Nat) (e : OpExpr)
    (s : OpStmt) : OpStmt :=
  .seq (.assign r e) (.repeatN n s)

theorem licmHoist_eq (n : Nat) (r : Nat)
    (e : OpExpr) (s : OpStmt) :
    licmHoist n r e s =
      .seq (.assign r e) (.repeatN n s) :=
  rfl

/-- The invariant value is the same at every
    iteration entry: after one body run the
    registers `e` reads, and `r` itself, hold
    what the hoisted assignment computed. -/
theorem licm_value_stable {tid : Nat}
    {r : Nat} {e : OpExpr} {s : OpStmt}
    (hinv : InvariantAssign r e s)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid s
      (opUpdate regs r (opEval regs e)) mem
      trace regs' mem') :
    opEval regs' e = opEval regs e ∧
    regs' r = opEval regs e := by
  constructor
  · apply opEval_congr_of_agree
    intro q hq
    rw [opRun_writesRegs_frame h
      (hinv.2 q (Or.inr hq))]
    have hqr : q ≠ r := by
      intro hqr
      subst hqr
      rw [hinv.1] at hq
      cases hq
    exact opUpdate_ne hqr
  · rw [opRun_writesRegs_frame h
      (hinv.2 r (Or.inl rfl)), opUpdate_self]

/-- Re-executing the invariant assignment at
    an iteration entry is the identity: the
    value is already there. -/
theorem licm_assign_id {r : Nat} {e : OpExpr}
    {a regs : OpRegs}
    (hval : opEval a e = opEval regs e)
    (hr : a r = opEval regs e) :
    opUpdate a r (opEval a e) = a := by
  funext q
  by_cases hqr : q = r
  · subst hqr
    rw [opUpdate_self, hval]
    exact hr.symm
  · exact opUpdate_ne hqr

/-- Soundness: a run of the loop with the
    invariant assignment heading the body is
    a run of the hoisted form, same trace,
    final registers and final memory, when
    the loop runs at least once. -/
theorem licm_sound {tid : Nat} {n : Nat}
    {r : Nat} {e : OpExpr} {s : OpStmt}
    (hinv : InvariantAssign r e s)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid
      (.repeatN (n + 1) (.seq (.assign r e) s))
      regs mem trace regs' mem') :
    OpRun tid (licmHoist (n + 1) r e s) regs
      mem trace regs' mem' := by
  induction n generalizing regs mem trace
      regs' mem' with
  | zero =>
      cases h with
      | repeatSucc hbody hrest =>
          cases hrest
          cases hbody with
          | seq hassign hs =>
              cases hassign
              rw [licmHoist_eq]
              simpa using
                (OpRun.seq OpRun.assign
                  (OpRun.repeatSucc hs
                    OpRun.repeatZero))
  | succ n ihn =>
      cases h with
      | repeatSucc hbody hrest =>
          cases hbody with
          | seq hassign hs =>
              cases hassign
              obtain ⟨hval, hr⟩ :=
                licm_value_stable hinv hs
              have hrest' := ihn hrest
              cases hrest' with
              | seq hassign2 hrep =>
                  cases hassign2
                  rw [licm_assign_id hval hr]
                    at hrep
                  rw [licmHoist_eq]
                  simpa using
                    (OpRun.seq OpRun.assign
                      (OpRun.repeatSucc hs hrep))

/-- Completeness: a run of the hoisted form
    is a run of the original loop, same
    trace, final registers and final memory —
    the hoist invents no behaviour. -/
theorem licm_complete {tid : Nat} {n : Nat}
    {r : Nat} {e : OpExpr} {s : OpStmt}
    (hinv : InvariantAssign r e s)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (h : OpRun tid (licmHoist (n + 1) r e s)
      regs mem trace regs' mem') :
    OpRun tid
      (.repeatN (n + 1) (.seq (.assign r e) s))
      regs mem trace regs' mem' := by
  induction n generalizing regs mem trace
      regs' mem' with
  | zero =>
      rw [licmHoist_eq] at h
      cases h with
      | seq hassign hrep =>
          cases hassign
          cases hrep with
          | repeatSucc hs hrest =>
              cases hrest
              simpa using
                (OpRun.repeatSucc
                  (OpRun.seq OpRun.assign hs)
                  OpRun.repeatZero)
  | succ n ihn =>
      rw [licmHoist_eq] at h
      cases h with
      | seq hassign hrep =>
          cases hassign
          cases hrep with
          | repeatSucc hs hrest =>
              obtain ⟨hval, hr⟩ :=
                licm_value_stable hinv hs
              have key : ∀ {a : OpRegs}
                  {m : OpMem}
                  {t : List SurfAccess},
                  OpRun tid (.repeatN (n + 1) s)
                      a m t regs' mem' →
                  a r = opEval regs e →
                  opEval a e = opEval regs e →
                  OpRun tid
                    (.repeatN (n + 1)
                      (.seq (.assign r e) s))
                    a m t regs' mem' := by
                intro a m t hr hrr hvv
                apply ihn
                rw [licmHoist_eq]
                have hr' : OpRun tid
                    (.repeatN (n + 1) s)
                    (opUpdate a r (opEval a e))
                    m t regs' mem' := by
                  rwa [licm_assign_id hvv hrr]
                have h2 := OpRun.seq
                  (OpRun.assign (tid := tid)
                    (r := r) (e := e)
                    (regs := a) (mem := m)) hr'
                simpa using h2
              simpa using
                (OpRun.repeatSucc
                  (OpRun.seq OpRun.assign hs)
                  (key hrest hr hval))

/-- LICM preserves runs exactly, in both
    directions, for a loop running at least
    once under the invariance condition. -/
theorem licm_run_iff {tid : Nat} {n : Nat}
    {r : Nat} {e : OpExpr} {s : OpStmt}
    (hinv : InvariantAssign r e s)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess} :
    OpRun tid (licmHoist (n + 1) r e s) regs
        mem trace regs' mem' ↔
      OpRun tid
        (.repeatN (n + 1) (.seq (.assign r e) s))
        regs mem trace regs' mem' :=
  ⟨licm_complete hinv, licm_sound hinv⟩

/-- Example: `1 := 0 + 2` is invariant over a
    body writing only register 3, so the side
    condition holds. -/
example :
    InvariantAssign 1 (.add (.reg 0) (.reg 2))
      (.assign 3 (.reg 1)) := by
  constructor
  · simp [exprUses]
  · intro q hq
    by_cases hq3 : q = 3
    · subst hq3
      rcases hq with h | h
      · exact absurd h (by decide)
      · simp [exprUses] at h
    · simp [writesRegs, hq3]

/-- Example: the side condition rejects an
    assignment whose operand the body writes
    — register 0 is recomputed each iteration,
    so hoisting would freeze a stale value. -/
example :
    ¬ InvariantAssign 1 (.reg 0)
      (.assign 0 (.lit 5)) := by
  intro hinv
  have h := hinv.2 0 (Or.inr (by
    simp [exprUses]))
  simp [writesRegs] at h

/-- Example: the hoisted form executes the
    invariant assignment once before the
    loop. -/
example :
    licmHoist 3 1 (.add (.reg 0) (.reg 2))
        (.assign 3 (.reg 1)) =
      .seq (.assign 1 (.add (.reg 0) (.reg 2)))
        (.repeatN 3 (.assign 3 (.reg 1))) :=
  rfl

/- ── Instruction scheduling: dependence-preserving
   reordering of an assignment block ──

   The LICM section above moves work out of a
   loop; this section reorders work inside a
   straight-line block.  Two assignments may
   swap order exactly when neither one's result
   can be observed by the other: their targets
   differ, and neither right-hand side reads
   the other's target.  A scheduler may then
   apply any sequence of such adjacent swaps —
   and the concrete scheduler below does,
   pushing each instruction as late as
   independence allows — without changing the
   trace, the final registers or the final
   memory.

   Primary sources for the shape.  A. J.
   Bernstein, "Analysis of programs for
   parallel processing", IEEE Transactions on
   Electronic Computers 15(5), 1966: two
   processes may run in either order (or in
   parallel) when their read and write sets
   satisfy the three disjointness conditions
   — write/write, write/read and read/write
   intersections all empty, read/read overlap
   being harmless.  `SchedIndependent` is
   those three conditions for two assignments
   (write set a singleton target, read set
   `exprUses` of the right-hand side), and
   the RAW/WAR/WAW predicates name the three
   dependences whose absence it states.
   Steven S. Muchnick, "Advanced Compiler
   Design and Implementation", Morgan
   Kaufmann 1997, on instruction scheduling
   as dependence-preserving reordering within
   a basic block, and Randy Allen & Ken
   Kennedy, "Optimizing Compilers for Modern
   Architectures", Morgan Kaufmann 2002, on
   dependence analysis as the licence for
   reordering: a transformation that
   preserves every dependence preserves the
   program's meaning.  `SchedOK` is that
   licence made inductive — only adjacent
   independent swaps, closed under context
   and composition — and `scheduleBlock` is a
   list scheduler proved to stay inside it.
   Xavier Leroy, CACM 2009 (CompCert), cited
   above, for the preservation statement:
   same trace, same final registers, same
   final memory, in both directions.  The
   rules and proofs are written in this
   file's own style; no code is taken from
   those works.

   Model.  A schedulable instruction is an
   assignment `target := rhs` over the
   single-thread fragment's expressions; a
   block is a list of them, sequenced.
   `SchedIndependent i j` is Bernstein's
   three conditions.  `SchedOK l l'` holds
   when `l'` is reachable from `l` by
   adjacent swaps of independent neighbours.
   `schedInsert i l` pushes `i` rightward
   past every independent head of `l`,
   stopping at the first instruction it
   depends on (or that depends on it);
   `scheduleBlock` schedules the tail first
   and inserts the head into it, so every
   instruction ends as late as its
   dependences allow.

   What is proved: independent assignments
   commute exactly (both directions, same
   trace/registers/memory); every `SchedOK`
   reordering preserves runs exactly in both
   directions, is a permutation of the block
   and keeps its length; the concrete
   scheduler's output is always `SchedOK`,
   hence run-preserving, a permutation and
   length-preserving; insertion stops at a
   dependent instruction, so a dependence is
   never crossed by the scheduler; and
   concrete examples of an independent pair
   being rescheduled and a dependent pair
   keeping its order.

   Honest scope.  This is a modelled pass for
   the modelled fragment, not the real
   scheduler: only assignments are scheduled
   (reads and writes are the observable
   trace, so their order is never changed
   here; no memory-dependence or alias
   analysis), the block is straight-line (no
   scheduling across branches, loops or
   calls, no software pipelining, modulo
   scheduling or trace scheduling), there is
   no latency, resource or register-pressure
   model — the scheduler proves legality,
   not optimality or speed — and no claim is
   made that the real backend emits this
   block shape.  The full Wegman–Zadeck SCCP
   over a control-flow graph and refinement
   of the modelled front end against the
   real C++ implementation remain
   unmodelled.  No whole-language or
   Rust-level claim is made; the limitations
   section stays. -/

/-- One schedulable instruction: an assignment
    of an expression to a register. -/
structure SchedInstr where
  target : Nat
  rhs : OpExpr
  deriving DecidableEq, Repr

/-- Bernstein independence of two assignments:
    write/write, read/write and write/read
    sets are disjoint.  Read/read overlap is
    harmless and allowed. -/
def SchedIndependent (i j : SchedInstr) :
    Prop :=
  i.target ≠ j.target ∧
  exprUses i.rhs j.target = false ∧
  exprUses j.rhs i.target = false

/-- Read-after-write dependence: `j` reads
    what `i` writes. -/
def SchedRAW (i j : SchedInstr) : Prop :=
  exprUses j.rhs i.target = true

/-- Write-after-read dependence: `j` writes
    what `i` reads. -/
def SchedWAR (i j : SchedInstr) : Prop :=
  exprUses i.rhs j.target = true

/-- Write-after-write dependence: both write
    the same register. -/
def SchedWAW (i j : SchedInstr) : Prop :=
  i.target = j.target

/-- Independence is exactly the absence of
    all three dependences. -/
theorem schedIndependent_iff_no_dependence
    (i j : SchedInstr) :
    SchedIndependent i j ↔
      ¬ SchedRAW i j ∧ ¬ SchedWAR i j ∧
      ¬ SchedWAW i j := by
  unfold SchedIndependent SchedRAW SchedWAR
    SchedWAW
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, h1⟩ <;> simp [*]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h3, ?_, ?_⟩ <;>
      · cases h : exprUses _ _ <;> simp_all

/-- Independence is symmetric: if `i` and `j`
    may swap, so may `j` and `i`. -/
theorem schedIndependent_symm
    {i j : SchedInstr}
    (h : SchedIndependent i j) :
    SchedIndependent j i :=
  ⟨fun hj => h.1 hj.symm, h.2.2, h.2.1⟩

/-- Updating a register an expression does not
    read leaves its value unchanged. -/
theorem opEval_update_of_not_uses
    {regs : OpRegs} {e : OpExpr} {r v : Nat}
    (h : exprUses e r = false) :
    opEval (opUpdate regs r v) e =
      opEval regs e := by
  apply opEval_congr_of_agree
  intro q hq
  have hqr : q ≠ r := by
    intro hqr
    subst hqr
    rw [h] at hq
    cases hq
  exact opUpdate_ne hqr

/-- Updates to distinct registers commute. -/
theorem opUpdate_commute {regs : OpRegs}
    {r1 r2 v1 v2 : Nat} (h : r1 ≠ r2) :
    opUpdate (opUpdate regs r1 v1) r2 v2 =
      opUpdate (opUpdate regs r2 v2) r1 v1 := by
  funext q
  by_cases hq2 : q = r2
  · subst hq2
    rw [opUpdate_self,
      opUpdate_ne (fun hq => h hq.symm),
      opUpdate_self]
  · by_cases hq1 : q = r1
    · subst hq1
      rw [opUpdate_ne hq2, opUpdate_self,
        opUpdate_self]
    · rw [opUpdate_ne hq2, opUpdate_ne hq1,
        opUpdate_ne hq1, opUpdate_ne hq2]

/-- The register file after two independent
    assignments does not depend on their
    order: each right-hand side evaluates as
    it did before the other assignment, and
    the two updates commute. -/
theorem sched_assign_regs_commute
    {i j : SchedInstr} {regs : OpRegs}
    (h : SchedIndependent i j) :
    opUpdate
        (opUpdate regs i.target
          (opEval regs i.rhs))
        j.target
        (opEval
          (opUpdate regs i.target
            (opEval regs i.rhs)) j.rhs) =
      opUpdate
        (opUpdate regs j.target
          (opEval regs j.rhs))
        i.target
        (opEval
          (opUpdate regs j.target
            (opEval regs j.rhs)) i.rhs) := by
  rw [opEval_update_of_not_uses h.2.2,
    opEval_update_of_not_uses h.2.1]
  exact opUpdate_commute h.1

/-- Independent assignments commute as
    statements: runs of `i; j` and `j; i`
    agree on trace, final registers and final
    memory, in both directions. -/
theorem sched_swap_run_iff {tid : Nat}
    {i j : SchedInstr}
    (h : SchedIndependent i j)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess} :
    OpRun tid
        (.seq (.assign i.target i.rhs)
          (.assign j.target j.rhs))
        regs mem trace regs' mem' ↔
      OpRun tid
        (.seq (.assign j.target j.rhs)
          (.assign i.target i.rhs))
        regs mem trace regs' mem' := by
  constructor <;> intro hr
  · cases hr with
    | seq h1 h2 =>
        cases h1
        cases h2
        rw [sched_assign_regs_commute h]
        exact OpRun.seq OpRun.assign
          OpRun.assign
  · cases hr with
    | seq h1 h2 =>
        cases h1
        cases h2
        rw [sched_assign_regs_commute
          (schedIndependent_symm h)]
        exact OpRun.seq OpRun.assign
          OpRun.assign

/-- Sequencing is associative for runs, up to
    trace append associativity. -/
theorem opRun_seq_assoc_iff {tid : Nat}
    {a b c : OpStmt}
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess} :
    OpRun tid (.seq (.seq a b) c) regs mem
        trace regs' mem' ↔
      OpRun tid (.seq a (.seq b c)) regs mem
        trace regs' mem' := by
  constructor <;> intro hr
  · rcases opRun_seq_inv hr with
      ⟨t1, regs1, mem1, t2, rfl, hab, hc⟩
    rcases opRun_seq_inv hab with
      ⟨ta, regsa, mema, tb, rfl, ha, hb⟩
    rw [List.append_assoc]
    exact OpRun.seq ha (OpRun.seq hb hc)
  · rcases opRun_seq_inv hr with
      ⟨t1, regs1, mem1, t2, rfl, ha, hbc⟩
    rcases opRun_seq_inv hbc with
      ⟨tb, regsb, memb, tc, rfl, hb, hc⟩
    rw [← List.append_assoc]
    exact OpRun.seq (OpRun.seq ha hb) hc

/-- Run congruence on the left of a sequence. -/
theorem opRun_seq_congr_left {tid : Nat}
    {a b c : OpStmt}
    (h : ∀ (regs regs' : OpRegs)
      (mem mem' : OpMem)
      (trace : List SurfAccess),
      OpRun tid a regs mem trace regs' mem' ↔
        OpRun tid b regs mem trace regs'
          mem')
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess} :
    OpRun tid (.seq a c) regs mem trace
        regs' mem' ↔
      OpRun tid (.seq b c) regs mem trace
        regs' mem' := by
  constructor <;> intro hr
  · rcases opRun_seq_inv hr with
      ⟨t1, regs1, mem1, t2, rfl, ha, hc⟩
    exact OpRun.seq ((h _ _ _ _ _).mp ha) hc
  · rcases opRun_seq_inv hr with
      ⟨t1, regs1, mem1, t2, rfl, hb, hc⟩
    exact OpRun.seq ((h _ _ _ _ _).mpr hb) hc

/-- Run congruence on the right of a
    sequence. -/
theorem opRun_seq_congr_right {tid : Nat}
    {a b c : OpStmt}
    (h : ∀ (regs regs' : OpRegs)
      (mem mem' : OpMem)
      (trace : List SurfAccess),
      OpRun tid b regs mem trace regs' mem' ↔
        OpRun tid c regs mem trace regs'
          mem')
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess} :
    OpRun tid (.seq a b) regs mem trace
        regs' mem' ↔
      OpRun tid (.seq a c) regs mem trace
        regs' mem' := by
  constructor <;> intro hr
  · rcases opRun_seq_inv hr with
      ⟨t1, regs1, mem1, t2, rfl, ha, hb⟩
    exact OpRun.seq ha ((h _ _ _ _ _).mp hb)
  · rcases opRun_seq_inv hr with
      ⟨t1, regs1, mem1, t2, rfl, ha, hc⟩
    exact OpRun.seq ha ((h _ _ _ _ _).mpr hc)

/-- A block of schedulable instructions,
    sequenced in list order. -/
def blockStmt : List SchedInstr → OpStmt
  | [] => .skip
  | i :: rest =>
      .seq (.assign i.target i.rhs)
        (blockStmt rest)

/-- Dependence-preserving reordering: `l'`
    is reachable from `l` by adjacent swaps
    of Bernstein-independent neighbours,
    closed under a common head instruction
    and composition.  This is the licence a
    scheduler must stay inside. -/
inductive SchedOK :
    List SchedInstr → List SchedInstr → Prop where
  | refl (l : List SchedInstr) : SchedOK l l
  | swap {i j : SchedInstr}
      (h : SchedIndependent i j)
      (rest : List SchedInstr) :
      SchedOK (i :: j :: rest) (j :: i :: rest)
  | cons {i : SchedInstr}
      {l l' : List SchedInstr} :
      SchedOK l l' → SchedOK (i :: l) (i :: l')
  | trans {a b c : List SchedInstr} :
      SchedOK a b → SchedOK b c → SchedOK a c

/-- Every dependence-preserving reordering
    preserves runs exactly, in both
    directions: same trace, same final
    registers, same final memory. -/
theorem schedOK_run_iff {tid : Nat}
    {l l' : List SchedInstr}
    (h : SchedOK l l')
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess} :
    OpRun tid (blockStmt l) regs mem trace
        regs' mem' ↔
      OpRun tid (blockStmt l') regs mem trace
        regs' mem' := by
  induction h generalizing regs regs' mem mem'
      trace with
  | refl _ => exact Iff.rfl
  | swap hind rest =>
      simp only [blockStmt]
      exact Iff.trans
        (Iff.symm opRun_seq_assoc_iff)
        (Iff.trans
          (opRun_seq_congr_left
            (fun _ _ _ _ _ =>
              sched_swap_run_iff hind))
          opRun_seq_assoc_iff)
  | cons _ ih =>
      simp only [blockStmt]
      exact opRun_seq_congr_right
        (fun _ _ _ _ _ => ih)
  | trans _ _ ih1 ih2 => exact Iff.trans ih1 ih2

/-- A dependence-preserving reordering is a
    permutation: no instruction is created,
    duplicated or dropped. -/
theorem schedOK_perm {l l' : List SchedInstr}
    (h : SchedOK l l') : List.Perm l l' := by
  induction h with
  | refl _ => exact List.Perm.refl _
  | swap _ rest => exact List.Perm.swap _ _ _
  | cons _ ih => exact List.Perm.cons _ ih
  | trans _ _ ih1 ih2 =>
      exact List.Perm.trans ih1 ih2

/-- A dependence-preserving reordering keeps
    the block length. -/
theorem schedOK_length {l l' : List SchedInstr}
    (h : SchedOK l l') :
    l'.length = l.length :=
  (schedOK_perm h).length_eq.symm

/-- Decidable form of Bernstein independence,
    for the scheduler's test. -/
def schedIndependentB (i j : SchedInstr) :
    Bool :=
  i.target != j.target &&
    !exprUses i.rhs j.target &&
    !exprUses j.rhs i.target

theorem schedIndependentB_iff
    (i j : SchedInstr) :
    schedIndependentB i j = true ↔
      SchedIndependent i j := by
  simp [schedIndependentB, SchedIndependent,
    and_assoc]

/-- List-scheduling insertion: push `i`
    rightward past every independent head of
    the already-scheduled block, stopping at
    the first instruction it has a dependence
    with.  The instruction ends as late as
    its dependences allow. -/
def schedInsert (i : SchedInstr) :
    List SchedInstr → List SchedInstr
  | [] => [i]
  | j :: rest =>
      if schedIndependentB i j then
        j :: schedInsert i rest
      else i :: j :: rest

/-- Insertion stops at a dependent
    instruction: a dependence is never
    crossed. -/
theorem schedInsert_of_dependent
    {i j : SchedInstr} {rest : List SchedInstr}
    (h : ¬ SchedIndependent i j) :
    schedInsert i (j :: rest) = i :: j :: rest := by
  have hb : schedIndependentB i j = false := by
    cases hb : schedIndependentB i j with
    | false => rfl
    | true =>
        exact absurd
          ((schedIndependentB_iff i j).mp hb) h
  simp [schedInsert, hb]

/-- Insertion crosses an independent head. -/
theorem schedInsert_of_independent
    {i j : SchedInstr} {rest : List SchedInstr}
    (h : SchedIndependent i j) :
    schedInsert i (j :: rest) =
      j :: schedInsert i rest := by
  simp [schedInsert,
    (schedIndependentB_iff i j).mpr h]

/-- Insertion is dependence-preserving: the
    inserted block is reachable from `i`
    followed by the original block by
    adjacent independent swaps alone. -/
theorem schedInsert_ok (i : SchedInstr)
    (l : List SchedInstr) :
    SchedOK (i :: l) (schedInsert i l) := by
  induction l with
  | nil => exact SchedOK.refl _
  | cons j rest ih =>
      by_cases h : SchedIndependent i j
      · rw [schedInsert_of_independent h]
        exact SchedOK.trans (SchedOK.swap h rest)
          (SchedOK.cons ih)
      · rw [schedInsert_of_dependent h]
        exact SchedOK.refl _

/-- The list scheduler: schedule the tail,
    then insert the head as late as its
    dependences allow. -/
def scheduleBlock :
    List SchedInstr → List SchedInstr
  | [] => []
  | i :: rest => schedInsert i (scheduleBlock rest)

/-- The scheduler only ever performs
    dependence-preserving reorderings. -/
theorem scheduleBlock_ok (l : List SchedInstr) :
    SchedOK l (scheduleBlock l) := by
  induction l with
  | nil => exact SchedOK.refl _
  | cons i rest ih =>
      exact SchedOK.trans (SchedOK.cons ih)
        (schedInsert_ok i (scheduleBlock rest))

/-- Scheduling preserves runs exactly, in
    both directions. -/
theorem scheduleBlock_run_iff {tid : Nat}
    (l : List SchedInstr)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess} :
    OpRun tid (blockStmt l) regs mem trace
        regs' mem' ↔
      OpRun tid (blockStmt (scheduleBlock l))
        regs mem trace regs' mem' :=
  schedOK_run_iff (scheduleBlock_ok l)

/-- The scheduled block is a permutation of
    the original. -/
theorem scheduleBlock_perm (l : List SchedInstr) :
    List.Perm l (scheduleBlock l) :=
  schedOK_perm (scheduleBlock_ok l)

/-- Scheduling keeps the block length. -/
theorem scheduleBlock_length
    (l : List SchedInstr) :
    (scheduleBlock l).length = l.length :=
  schedOK_length (scheduleBlock_ok l)

/-- Example: `1 := 0` and `2 := 3` are
    independent, so the scheduler moves the
    first assignment after the second. -/
example :
    scheduleBlock
        [⟨1, .reg 0⟩, ⟨2, .reg 3⟩] =
      [⟨2, .reg 3⟩, ⟨1, .reg 0⟩] := by
  decide

/-- Example: `1 := 0` followed by `2 := 1`
    has a read-after-write dependence on
    register 1, so the scheduler keeps the
    order. -/
example :
    scheduleBlock
        [⟨1, .reg 0⟩, ⟨2, .reg 1⟩] =
      [⟨1, .reg 0⟩, ⟨2, .reg 1⟩] := by
  decide

/-- Example: a write-after-write pair keeps
    its order — the later write must win. -/
example :
    scheduleBlock
        [⟨1, .lit 4⟩, ⟨1, .lit 5⟩] =
      [⟨1, .lit 4⟩, ⟨1, .lit 5⟩] := by
  decide

/- ── Sparse conditional constant propagation:
   lattice, executable edges, worklist ──

   The constant-propagation section above
   threads a known/unknown environment
   through the fragment and folds a branch
   whose condition substituted to a literal.
   This section rebuilds that pass on the
   full Wegman–Zadeck lattice: every register
   is undefined (no executable path has
   reached a definition yet), a constant, or
   overdefined (provably not one constant),
   merges meet in that lattice, a branch
   whose condition is a lattice constant
   makes only one edge executable — the
   other arm is neither transformed into the
   result nor met into the outgoing
   environment, so a dead arm cannot poison
   a constant the live arm establishes — and
   a worklist iteration over block transfer
   functions is modelled with its
   monotonicity and fixpoint properties.

   Primary sources for the shape.  Mark N.
   Wegman & F. Kenneth Zadeck, "Constant
   propagation with conditional branches",
   ACM Transactions on Programming Languages
   and Systems 13(2), 1991 (POPL 1985): the
   three-level flat lattice (undefined above
   the constants above overdefined), meet at
   merges, executable-edge tracking so
   constants are discovered only along paths
   that can run, and worklists over CFG edges
   and def-use edges; each value descends at
   most twice, which is the termination
   argument the rank bound below mechanizes.
   Patrick Cousot & Radhia Cousot, POPL
   1977, cited above, for the soundness
   relation: `SCCPAgree`, every lattice
   constant is the register's actual value.
   Kildall, POPL 1973, cited above, for the
   transfer-function/fixpoint framing the
   worklist rounds iterate.  Xavier Leroy,
   CACM 2009, for the preservation statement.
   The rules and proofs are written in this
   file's own style; no code is taken from
   those works.

   Model.  `SCCPVal` is the lattice,
   `sccpMeet` its meet (least upper bound in
   the information order `SCCPLE`: undefined
   least informed, overdefined most),
   `sccpEval` abstract evaluation (a
   constant only when every operand is the
   same known constant computation,
   overdefined when any operand is,
   undefined while some operand is still
   undefined and none overdefined), and
   `SCCPEnv` a lattice value per register.
   `sccpOp env s` transforms the statement
   and computes the outgoing environment:
   assignment records the abstract value of
   its right-hand side, a read is overdefined
   (the observed value is a candidate
   choice), writes substitute known
   constants, sequencing threads the
   environment, a constant condition keeps
   only the executable arm and its
   environment, an overdefined or undefined
   condition transforms both arms and meets
   their environments, and `repeatN` unrolls
   one analysed iteration at a time.
   `sccpWorklist fuel blocks env` models the
   worklist as rounds over a list of block
   transfer functions, meeting each block's
   output into the running environment.

   What is proved: the meet is commutative,
   idempotent and associative, undefined is
   its identity, overdefined absorbs, and it
   is the least upper bound in the
   information order, whose height is two
   strict steps per register (the
   Wegman–Zadeck descent bound); abstract
   evaluation is sound (a lattice constant
   is the concrete value under an agreeing
   environment); substitution agrees with
   the earlier constant pass on the
   constants the lattice knows; the pass
   preserves runs exactly in both directions
   — same trace, same final registers, same
   final memory — with the outgoing
   environment agreeing with the final
   registers; worklist rounds only gain
   information, preserve agreement, and a
   stable round is a fixpoint; and concrete
   examples: a dead arm not poisoning a live
   constant, disagreeing arms meeting to
   overdefined, and a read becoming
   overdefined.

   Honest scope.  This is a modelled pass for
   the modelled fragment, not the real
   optimizer: the control-flow graph is the
   structured statement (branches and bounded
   repeats, unrolled), not an explicit graph
   of basic blocks; there is no SSA form, no
   phi nodes and no sparse def-use worklist —
   the worklist here is rounds over transfer
   functions, so sparsity (work proportional
   to changed def-use edges) is not modelled
   or claimed; an undefined condition is
   treated conservatively as both edges
   executable rather than no edge, because
   in the structured fragment the statement
   is reached whenever it is transformed;
   and there is no propagation over the
   concurrent or unbounded-loop layers.
   Refinement of the modelled front end
   against the real C++ implementation
   remains unmodelled.  No whole-language or
   Rust-level claim is made; the limitations
   section stays. -/

/-- The Wegman–Zadeck lattice value: undefined
    (nothing known yet), a constant, or
    overdefined (not one constant). -/
inductive SCCPVal where
  | undef
  | const (n : Nat)
  | over
  deriving DecidableEq, Repr

/-- Information order: undefined is least
    informed, a constant more, overdefined
    most.  Distinct constants are
    incomparable. -/
def SCCPLE : SCCPVal → SCCPVal → Prop
  | .undef, _ => True
  | .const _, .undef => False
  | .const a, .const b => a = b
  | .const _, .over => True
  | .over, .over => True
  | .over, _ => False

theorem sccpLE_refl (a : SCCPVal) :
    SCCPLE a a := by
  cases a <;> simp [SCCPLE]

theorem sccpLE_undef (a : SCCPVal) :
    SCCPLE .undef a := by
  cases a <;> simp [SCCPLE]

theorem sccpLE_over (a : SCCPVal) :
    SCCPLE a .over := by
  cases a <;> simp [SCCPLE]

theorem sccpLE_trans {a b c : SCCPVal}
    (hab : SCCPLE a b) (hbc : SCCPLE b c) :
    SCCPLE a c := by
  cases a <;> cases b <;> cases c <;>
    simp_all [SCCPLE]

/-- Height in the lattice: the descent bound.
    A value can strictly gain information at
    most twice. -/
def sccpHeight : SCCPVal → Nat
  | .undef => 0
  | .const _ => 1
  | .over => 2

theorem sccpHeight_mono {a b : SCCPVal}
    (h : SCCPLE a b) :
    sccpHeight a ≤ sccpHeight b := by
  cases a <;> cases b <;> simp_all [SCCPLE,
    sccpHeight]

theorem sccpHeight_strict {a b : SCCPVal}
    (h : SCCPLE a b) (hne : a ≠ b) :
    sccpHeight a < sccpHeight b := by
  cases a <;> cases b <;> simp_all [SCCPLE,
    sccpHeight]

/-- No chain of three strict information
    gains exists: each register descends the
    lattice at most twice, which is what
    makes the worklist terminate. -/
theorem sccp_no_three_strict_steps
    {a b c d : SCCPVal}
    (hab : SCCPLE a b) (hbc : SCCPLE b c)
    (hcd : SCCPLE c d)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) :
    False := by
  have e1 := sccpHeight_strict hab h1
  have e2 := sccpHeight_strict hbc h2
  have e3 := sccpHeight_strict hcd h3
  have hmax : sccpHeight d ≤ 2 := by
    cases d <;> simp [sccpHeight]
  omega

/-- Meet in the lattice (least upper bound in
    the information order): undefined is the
    identity, overdefined absorbs, equal
    constants meet to themselves and distinct
    constants to overdefined. -/
def sccpMeet : SCCPVal → SCCPVal → SCCPVal
  | .undef, x => x
  | .over, _ => .over
  | .const a, .undef => .const a
  | .const _, .over => .over
  | .const a, .const b =>
      if a = b then .const a else .over

theorem sccpMeet_undef_left (a : SCCPVal) :
    sccpMeet .undef a = a := by
  cases a <;> rfl

theorem sccpMeet_undef_right (a : SCCPVal) :
    sccpMeet a .undef = a := by
  cases a <;> rfl

theorem sccpMeet_over_left (a : SCCPVal) :
    sccpMeet .over a = .over := by
  cases a <;> rfl

theorem sccpMeet_over_right (a : SCCPVal) :
    sccpMeet a .over = .over := by
  cases a <;> rfl

theorem sccpMeet_idem (a : SCCPVal) :
    sccpMeet a a = a := by
  cases a <;> simp [sccpMeet]

theorem sccpMeet_comm (a b : SCCPVal) :
    sccpMeet a b = sccpMeet b a := by
  cases a <;> cases b <;> simp only [sccpMeet] <;>
    try split <;> try split <;> simp_all <;> omega

theorem sccpLE_antisymm {a b : SCCPVal}
    (hab : SCCPLE a b) (hba : SCCPLE b a) :
    a = b := by
  cases a <;> cases b <;> simp_all [SCCPLE]

theorem sccpLE_meet_left (a b : SCCPVal) :
    SCCPLE a (sccpMeet a b) := by
  cases a <;> cases b <;>
    simp only [sccpMeet, SCCPLE] <;> try split <;>
    simp_all [SCCPLE] <;> split at * <;> simp_all

theorem sccpLE_meet_right (a b : SCCPVal) :
    SCCPLE b (sccpMeet a b) := by
  rw [sccpMeet_comm]
  exact sccpLE_meet_left b a

/-- The meet is the least upper bound: any
    common upper bound of `a` and `b` is an
    upper bound of their meet. -/
theorem sccpMeet_least {a b c : SCCPVal}
    (ha : SCCPLE a c) (hb : SCCPLE b c) :
    SCCPLE (sccpMeet a b) c := by
  cases a <;> cases b <;> cases c <;>
    simp_all [sccpMeet, SCCPLE] <;> split <;>
    simp_all [SCCPLE]

/-- Meet is associative, by antisymmetry of
    the information order and the least-upper-
    bound property. -/
theorem sccpMeet_assoc (a b c : SCCPVal) :
    sccpMeet (sccpMeet a b) c =
      sccpMeet a (sccpMeet b c) := by
  apply sccpLE_antisymm
  · apply sccpMeet_least
    · apply sccpMeet_least
      · exact sccpLE_meet_left a _
      · exact sccpLE_trans (sccpLE_meet_left b c)
          (sccpLE_meet_right a _)
    · exact sccpLE_trans (sccpLE_meet_right b c)
        (sccpLE_meet_right a _)
  · apply sccpMeet_least
    · exact sccpLE_trans (sccpLE_meet_left a b)
        (sccpLE_meet_left _ c)
    · apply sccpMeet_least
      · exact sccpLE_trans (sccpLE_meet_right a b)
          (sccpLE_meet_left _ c)
      · exact sccpLE_meet_right _ c

theorem sccpMeet_const_iff {a b : SCCPVal}
    {n : Nat} :
    sccpMeet a b = .const n ↔
      (a = .const n ∧
        (b = .undef ∨ b = .const n)) ∨
      (a = .undef ∧ b = .const n) := by
  cases a <;> cases b <;> simp [sccpMeet] <;>
    try split <;> simp_all <;> omega

/-- A lattice value per register. -/
abbrev SCCPEnv := Nat → SCCPVal

/-- The environment agrees with a register
    file: every lattice constant is the
    actual value.  Undefined and overdefined
    claim nothing. -/
def SCCPAgree (env : SCCPEnv) (regs : OpRegs) :
    Prop :=
  ∀ r n, env r = .const n → regs r = n

def sccpUpdate (env : SCCPEnv) (r : Nat)
    (v : SCCPVal) : SCCPEnv :=
  fun x => if x = r then v else env x

theorem sccpUpdate_self (env : SCCPEnv)
    (r : Nat) (v : SCCPVal) :
    sccpUpdate env r v r = v := by
  simp [sccpUpdate]

theorem sccpUpdate_ne {env : SCCPEnv}
    {r x : Nat} (h : x ≠ r) (v : SCCPVal) :
    sccpUpdate env r v x = env x := by
  simp [sccpUpdate, h]

/-- Pointwise meet of environments, the merge
    at a control-flow join. -/
def sccpMeetEnv (a b : SCCPEnv) : SCCPEnv :=
  fun r => sccpMeet (a r) (b r)

/-- Pointwise information order on
    environments. -/
def SCCPEnvLE (a b : SCCPEnv) : Prop :=
  ∀ r, SCCPLE (a r) (b r)

theorem sccpEnvLE_refl (a : SCCPEnv) :
    SCCPEnvLE a a :=
  fun r => sccpLE_refl (a r)

theorem sccpEnvLE_meet_left (a b : SCCPEnv) :
    SCCPEnvLE a (sccpMeetEnv a b) :=
  fun r => sccpLE_meet_left (a r) (b r)

theorem sccpEnvLE_meet_right (a b : SCCPEnv) :
    SCCPEnvLE b (sccpMeetEnv a b) :=
  fun r => sccpLE_meet_right (a r) (b r)

/-- Structured join at a branch merge where
    both arms are executable: a constant
    survives only when both arms establish
    the same constant.  This differs from the
    lattice meet, whose undefined identity is
    for a predecessor edge that is not
    executable at all (the worklist meet
    below); here an undefined arm means the
    register's incoming value, unknown, flows
    around the branch, so meeting it with a
    constant would invent knowledge. -/
def sccpJoin : SCCPVal → SCCPVal → SCCPVal
  | .const a, .const b =>
      if a = b then .const a else .over
  | .undef, .undef => .undef
  | _, _ => .over

theorem sccpJoin_const_iff {a b : SCCPVal}
    {n : Nat} :
    sccpJoin a b = .const n ↔
      a = .const n ∧ b = .const n := by
  cases a <;> cases b <;> simp [sccpJoin] <;>
    try split <;> simp_all <;> omega

/-- Pointwise structured join of
    environments. -/
def sccpJoinEnv (a b : SCCPEnv) : SCCPEnv :=
  fun r => sccpJoin (a r) (b r)

/-- Joining keeps agreement from either side:
    a constant in the join was the same
    constant on both sides. -/
theorem sccpAgree_join_left {a b : SCCPEnv}
    {regs : OpRegs} (ha : SCCPAgree a regs) :
    SCCPAgree (sccpJoinEnv a b) regs := by
  intro r n h
  exact ha r n (sccpJoin_const_iff.mp h).1

theorem sccpAgree_join_right {a b : SCCPEnv}
    {regs : OpRegs} (hb : SCCPAgree b regs) :
    SCCPAgree (sccpJoinEnv a b) regs := by
  intro r n h
  exact hb r n (sccpJoin_const_iff.mp h).2

/-- Meeting keeps agreement when both sides
    agree: a constant in the meet was a
    constant on at least one side. -/
theorem sccpAgree_meet {a b : SCCPEnv}
    {regs : OpRegs} (ha : SCCPAgree a regs)
    (hb : SCCPAgree b regs) :
    SCCPAgree (sccpMeetEnv a b) regs := by
  intro r n h
  rcases sccpMeet_const_iff.mp h with
    ⟨h1, -⟩ | ⟨-, h2⟩
  · exact ha r n h1
  · exact hb r n h2

/-- Abstract addition on lattice values. -/
def sccpAdd : SCCPVal → SCCPVal → SCCPVal
  | .const a, .const b => .const (a + b)
  | .over, _ => .over
  | _, .over => .over
  | _, _ => .undef

/-- Abstract equality test on lattice
    values, yielding 1 or 0. -/
def sccpEq : SCCPVal → SCCPVal → SCCPVal
  | .const a, .const b =>
      .const (if a = b then 1 else 0)
  | .over, _ => .over
  | _, .over => .over
  | _, _ => .undef

theorem sccpAdd_const_iff {a b : SCCPVal}
    {n : Nat} :
    sccpAdd a b = .const n ↔
      ∃ x y, a = .const x ∧ b = .const y ∧
        n = x + y := by
  cases a <;> cases b <;> simp [sccpAdd] <;>
    constructor <;> intro h <;> simp_all

theorem sccpEq_const_iff {a b : SCCPVal}
    {n : Nat} :
    sccpEq a b = .const n ↔
      ∃ x y, a = .const x ∧ b = .const y ∧
        n = (if x = y then 1 else 0) := by
  cases a <;> cases b <;> simp [sccpEq] <;>
    constructor <;> intro h <;> simp_all

/-- Abstract evaluation of an expression in
    a lattice environment. -/
def sccpEval (env : SCCPEnv) : OpExpr → SCCPVal
  | .lit n => .const n
  | .reg r => env r
  | .add a b => sccpAdd (sccpEval env a)
      (sccpEval env b)
  | .eq a b => sccpEq (sccpEval env a)
      (sccpEval env b)

/-- Abstract evaluation is sound: a lattice
    constant is the concrete value in every
    agreeing register file. -/
theorem sccpEval_const_sound {env : SCCPEnv}
    {regs : OpRegs} (hagree : SCCPAgree env regs)
    {e : OpExpr} {n : Nat}
    (h : sccpEval env e = .const n) :
    opEval regs e = n := by
  induction e generalizing n with
  | lit m =>
      simp [sccpEval] at h
      simp [opEval, h]
  | reg r =>
      exact hagree r n h
  | add a b iha ihb =>
      have h' : sccpAdd (sccpEval env a)
          (sccpEval env b) = .const n := h
      rcases sccpAdd_const_iff.mp h' with
        ⟨x, y, hx, hy, rfl⟩
      simp [opEval, iha hx, ihb hy]
  | eq a b iha ihb =>
      have h' : sccpEq (sccpEval env a)
          (sccpEval env b) = .const n := h
      rcases sccpEq_const_iff.mp h' with
        ⟨x, y, hx, hy, rfl⟩
      have hxa := iha hx
      have hyb := ihb hy
      simp [opEval, hxa, hyb]

/-- The constants a lattice environment knows,
    as an environment for the earlier
    constant-propagation pass. -/
def sccpToConstEnv (env : SCCPEnv) : ConstEnv :=
  fun r => match env r with
    | .const n => some n
    | _ => none

theorem sccpAgree_toConstAgree {env : SCCPEnv}
    {regs : OpRegs} (hagree : SCCPAgree env regs) :
    ConstAgree (sccpToConstEnv env) regs := by
  intro r n h
  simp only [sccpToConstEnv] at h
  split at h
  · rename_i m hm
    simp at h
    subst h
    exact hagree r m hm
  · cases h

/-- Substitute the constants the lattice
    knows, then fold — the same substitution
    the earlier pass performs on those
    constants. -/
def sccpExpr (env : SCCPEnv) : OpExpr → OpExpr :=
  cpExpr (sccpToConstEnv env)

theorem opEval_sccpExpr {env : SCCPEnv}
    {regs : OpRegs} (hagree : SCCPAgree env regs)
    (e : OpExpr) :
    opEval regs (sccpExpr env e) =
      opEval regs e :=
  opEval_cpExpr (sccpAgree_toConstAgree hagree) e

theorem sccpAgree_update_assign {env : SCCPEnv}
    {regs : OpRegs} (hagree : SCCPAgree env regs)
    {r : Nat} {e : OpExpr} :
    SCCPAgree (sccpUpdate env r (sccpEval env e))
      (opUpdate regs r (opEval regs e)) := by
  intro x n h
  by_cases hx : x = r
  · subst hx
    rw [sccpUpdate_self] at h
    have hval := sccpEval_const_sound hagree h
    simp [opUpdate, hval]
  · rw [sccpUpdate_ne hx] at h
    have := hagree x n h
    simp [opUpdate, hx, this]

theorem sccpAgree_update_over {env : SCCPEnv}
    {regs : OpRegs} (hagree : SCCPAgree env regs)
    {r v : Nat} :
    SCCPAgree (sccpUpdate env r .over)
      (opUpdate regs r v) := by
  intro x n h
  by_cases hx : x = r
  · subst hx
    rw [sccpUpdate_self] at h
    cases h
  · rw [sccpUpdate_ne hx] at h
    have := hagree x n h
    simp [opUpdate, hx, this]

/-- One SCCP pass over the structured
    fragment: transform the statement and
    compute the outgoing lattice environment.
    A constant condition makes only one edge
    executable; the dead arm contributes
    neither code nor environment. -/
def sccpOp (env : SCCPEnv) :
    OpStmt → OpStmt × SCCPEnv
  | .skip => (.skip, env)
  | .assign r e =>
      (.assign r (sccpExpr env e),
       sccpUpdate env r (sccpEval env e))
  | .plainWrite loc e =>
      (.plainWrite loc (sccpExpr env e), env)
  | .plainRead loc r =>
      (.plainRead loc r, sccpUpdate env r .over)
  | .acquireRead loc r =>
      (.acquireRead loc r,
       sccpUpdate env r .over)
  | .releaseWrite loc e =>
      (.releaseWrite loc (sccpExpr env e), env)
  | .seq s1 s2 =>
      let (s1', env1) := sccpOp env s1
      let (s2', env2) := sccpOp env1 s2
      (.seq s1' s2', env2)
  | .ifElse e s1 s2 =>
      match sccpEval env e with
      | .const 0 => sccpOp env s2
      | .const (_ + 1) => sccpOp env s1
      | _ =>
          let (s1', env1) := sccpOp env s1
          let (s2', env2) := sccpOp env s2
          (.ifElse (sccpExpr env e) s1' s2',
           sccpJoinEnv env1 env2)
  | .repeatN 0 _ => (.skip, env)
  | .repeatN (n + 1) s =>
      let (s', env1) := sccpOp env s
      let (rest, env2) := sccpOp env1 (.repeatN n s)
      (.seq s' rest, env2)

theorem sccpOp_skip (env : SCCPEnv) :
    sccpOp env .skip = (.skip, env) := by
  simp [sccpOp]

theorem sccpOp_assign (env : SCCPEnv) (r : Nat)
    (e : OpExpr) :
    sccpOp env (.assign r e) =
      (.assign r (sccpExpr env e),
       sccpUpdate env r (sccpEval env e)) := by
  simp [sccpOp]

theorem sccpOp_plainWrite (env : SCCPEnv)
    (loc : Nat) (e : OpExpr) :
    sccpOp env (.plainWrite loc e) =
      (.plainWrite loc (sccpExpr env e), env) := by
  simp [sccpOp]

theorem sccpOp_plainRead (env : SCCPEnv)
    (loc r : Nat) :
    sccpOp env (.plainRead loc r) =
      (.plainRead loc r,
       sccpUpdate env r .over) := by
  simp [sccpOp]

theorem sccpOp_acquireRead (env : SCCPEnv)
    (loc r : Nat) :
    sccpOp env (.acquireRead loc r) =
      (.acquireRead loc r,
       sccpUpdate env r .over) := by
  simp [sccpOp]

theorem sccpOp_releaseWrite (env : SCCPEnv)
    (loc : Nat) (e : OpExpr) :
    sccpOp env (.releaseWrite loc e) =
      (.releaseWrite loc (sccpExpr env e),
       env) := by
  simp [sccpOp]

theorem sccpOp_seq (env : SCCPEnv)
    (s1 s2 : OpStmt) :
    sccpOp env (.seq s1 s2) =
      (.seq (sccpOp env s1).1
          (sccpOp (sccpOp env s1).2 s2).1,
       (sccpOp (sccpOp env s1).2 s2).2) := by
  simp [sccpOp]

theorem sccpOp_ifElse (env : SCCPEnv)
    (e : OpExpr) (s1 s2 : OpStmt) :
    sccpOp env (.ifElse e s1 s2) =
      match sccpEval env e with
      | .const 0 => sccpOp env s2
      | .const (_ + 1) => sccpOp env s1
      | _ => (.ifElse (sccpExpr env e)
                (sccpOp env s1).1
                (sccpOp env s2).1,
              sccpJoinEnv (sccpOp env s1).2
                (sccpOp env s2).2) := by
  simp [sccpOp]

theorem sccpOp_repeatZero (env : SCCPEnv)
    (s : OpStmt) :
    sccpOp env (.repeatN 0 s) = (.skip, env) := by
  simp [sccpOp]

theorem sccpOp_repeatSucc (env : SCCPEnv)
    (n : Nat) (s : OpStmt) :
    sccpOp env (.repeatN (n + 1) s) =
      (.seq (sccpOp env s).1
          (sccpOp (sccpOp env s).2
            (.repeatN n s)).1,
       (sccpOp (sccpOp env s).2
         (.repeatN n s)).2) := by
  simp [sccpOp]

/-- Soundness: from an agreeing environment,
    every original run is a transformed run
    with the same trace, final registers and
    final memory, and the outgoing
    environment agrees with the final
    registers. -/
theorem sccpOp_sound {tid : Nat} {s : OpStmt}
    {env : SCCPEnv} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : SCCPAgree env regs)
    (h : OpRun tid s regs mem trace regs' mem') :
    OpRun tid (sccpOp env s).1 regs mem trace
        regs' mem' ∧
      SCCPAgree (sccpOp env s).2 regs' := by
  induction s generalizing env regs mem trace
      regs' mem' with
  | skip =>
      cases h
      rw [sccpOp_skip]
      exact ⟨.skip, hagree⟩
  | assign r e =>
      cases h
      rw [sccpOp_assign]
      constructor
      · show OpRun tid (.assign r (sccpExpr env e))
          _ _ _ _ _
        rw [← opEval_sccpExpr hagree e]
        exact .assign
      · exact sccpAgree_update_assign hagree
  | plainWrite loc e =>
      cases h
      rw [sccpOp_plainWrite]
      constructor
      · show OpRun tid
          (.plainWrite loc (sccpExpr env e))
          _ _ _ _ _
        rw [← opEval_sccpExpr hagree e]
        exact .plainWrite
      · exact hagree
  | plainRead loc r =>
      cases h
      rw [sccpOp_plainRead]
      exact ⟨.plainRead, sccpAgree_update_over hagree⟩
  | acquireRead loc r =>
      cases h
      rw [sccpOp_acquireRead]
      exact ⟨.acquireRead,
        sccpAgree_update_over hagree⟩
  | releaseWrite loc e =>
      cases h
      rw [sccpOp_releaseWrite]
      constructor
      · show OpRun tid
          (.releaseWrite loc (sccpExpr env e))
          _ _ _ _ _
        rw [← opEval_sccpExpr hagree e]
        exact .releaseWrite
      · exact hagree
  | seq s1 s2 ih1 ih2 =>
      cases h with
      | seq h1 h2 =>
          rw [sccpOp_seq]
          obtain ⟨h1', hagree1⟩ := ih1 hagree h1
          obtain ⟨h2', hagree2⟩ := ih2 hagree1 h2
          exact ⟨.seq h1' h2', hagree2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      rw [sccpOp_ifElse]
      match hc : sccpEval env e with
      | .const 0 =>
          have h0 : opEval regs e = 0 :=
            sccpEval_const_sound hagree hc
          cases h with
          | ifThen hne _ => exact absurd h0 hne
          | ifElseBranch _ h2 => exact ih2 hagree h2
      | .const (n + 1) =>
          have hne : opEval regs e ≠ 0 := by
            have := sccpEval_const_sound hagree hc
            rw [this]
            simp
          cases h with
          | ifThen _ h1 => exact ih1 hagree h1
          | ifElseBranch h0 _ => exact absurd h0 hne
      | .over =>
          have hval := opEval_sccpExpr hagree e
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                sccpAgree_join_left hagree1⟩
              rw [hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                sccpAgree_join_right hagree2⟩
              rw [hval]; exact h0
      | .undef =>
          have hval := opEval_sccpExpr hagree e
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                sccpAgree_join_left hagree1⟩
              rw [hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                sccpAgree_join_right hagree2⟩
              rw [hval]; exact h0
  | repeatN n s ih =>
      induction n generalizing env regs mem trace
          regs' mem' with
      | zero =>
          cases h
          rw [sccpOp_repeatZero]
          exact ⟨.skip, hagree⟩
      | succ n ihn =>
          cases h with
          | repeatSucc h1 h2 =>
              rw [sccpOp_repeatSucc]
              obtain ⟨h1', hagree1⟩ := ih hagree h1
              obtain ⟨h2', hagree2⟩ := ihn hagree1 h2
              exact ⟨.seq h1' h2', hagree2⟩

/-- Completeness: from an agreeing
    environment, every transformed run is an
    original run with the same trace, final
    registers and final memory — the pass
    invents no behaviour, and the pruned arm
    was genuinely dead. -/
theorem sccpOp_complete {tid : Nat} {s : OpStmt}
    {env : SCCPEnv} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : SCCPAgree env regs)
    (h : OpRun tid (sccpOp env s).1 regs mem trace
      regs' mem') :
    OpRun tid s regs mem trace regs' mem' ∧
      SCCPAgree (sccpOp env s).2 regs' := by
  induction s generalizing env regs mem trace
      regs' mem' with
  | skip =>
      rw [sccpOp_skip] at h
      rw [sccpOp_skip]
      cases h
      exact ⟨.skip, hagree⟩
  | assign r e =>
      rw [sccpOp_assign] at h
      rw [sccpOp_assign]
      cases h
      rw [opEval_sccpExpr hagree e]
      constructor
      · show OpRun tid (.assign r e) _ _ _ _ _
        exact .assign
      · exact sccpAgree_update_assign hagree
  | plainWrite loc e =>
      rw [sccpOp_plainWrite] at h
      rw [sccpOp_plainWrite]
      cases h
      rw [opEval_sccpExpr hagree e]
      constructor
      · show OpRun tid (.plainWrite loc e)
          _ _ _ _ _
        exact .plainWrite
      · exact hagree
  | plainRead loc r =>
      rw [sccpOp_plainRead] at h
      rw [sccpOp_plainRead]
      cases h
      exact ⟨.plainRead, sccpAgree_update_over hagree⟩
  | acquireRead loc r =>
      rw [sccpOp_acquireRead] at h
      rw [sccpOp_acquireRead]
      cases h
      exact ⟨.acquireRead,
        sccpAgree_update_over hagree⟩
  | releaseWrite loc e =>
      rw [sccpOp_releaseWrite] at h
      rw [sccpOp_releaseWrite]
      cases h
      rw [opEval_sccpExpr hagree e]
      constructor
      · show OpRun tid (.releaseWrite loc e)
          _ _ _ _ _
        exact .releaseWrite
      · exact hagree
  | seq s1 s2 ih1 ih2 =>
      rw [sccpOp_seq] at h
      rw [sccpOp_seq]
      cases h with
      | seq h1 h2 =>
          obtain ⟨h1', hagree1⟩ := ih1 hagree h1
          obtain ⟨h2', hagree2⟩ := ih2 hagree1 h2
          exact ⟨.seq h1' h2', hagree2⟩
  | ifElse e s1 s2 ih1 ih2 =>
      have hval := opEval_sccpExpr hagree e
      match hc : sccpEval env e with
      | .const 0 =>
          have h0 : opEval regs e = 0 :=
            sccpEval_const_sound hagree hc
          rw [sccpOp_ifElse, hc] at h
          rw [sccpOp_ifElse, hc]
          obtain ⟨h2, hagree2⟩ := ih2 hagree h
          exact ⟨.ifElseBranch h0 h2, hagree2⟩
      | .const (n + 1) =>
          have hne : opEval regs e ≠ 0 := by
            have := sccpEval_const_sound hagree hc
            rw [this]
            simp
          rw [sccpOp_ifElse, hc] at h
          rw [sccpOp_ifElse, hc]
          obtain ⟨h1, hagree1⟩ := ih1 hagree h
          exact ⟨.ifThen hne h1, hagree1⟩
      | .over =>
          rw [sccpOp_ifElse, hc] at h
          rw [sccpOp_ifElse, hc]
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                sccpAgree_join_left hagree1⟩
              rw [← hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                sccpAgree_join_right hagree2⟩
              rw [← hval]; exact h0
      | .undef =>
          rw [sccpOp_ifElse, hc] at h
          rw [sccpOp_ifElse, hc]
          cases h with
          | ifThen hne h1 =>
              obtain ⟨h1', hagree1⟩ := ih1 hagree h1
              refine ⟨.ifThen ?_ h1',
                sccpAgree_join_left hagree1⟩
              rw [← hval]; exact hne
          | ifElseBranch h0 h2 =>
              obtain ⟨h2', hagree2⟩ := ih2 hagree h2
              refine ⟨.ifElseBranch ?_ h2',
                sccpAgree_join_right hagree2⟩
              rw [← hval]; exact h0
  | repeatN n s ih =>
      induction n generalizing env regs mem trace
          regs' mem' with
      | zero =>
          rw [sccpOp_repeatZero] at h
          rw [sccpOp_repeatZero]
          cases h
          exact ⟨.repeatZero, hagree⟩
      | succ n ihn =>
          rw [sccpOp_repeatSucc] at h
          rw [sccpOp_repeatSucc]
          cases h with
          | seq h1 h2 =>
              obtain ⟨h1', hagree1⟩ := ih hagree h1
              obtain ⟨h2', hagree2⟩ := ihn hagree1 h2
              exact ⟨.repeatSucc h1' h2', hagree2⟩

/-- SCCP preserves runs exactly, in both
    directions, from any agreeing
    environment. -/
theorem sccpOp_run_iff {tid : Nat} {s : OpStmt}
    {env : SCCPEnv} {regs regs' : OpRegs}
    {mem mem' : OpMem} {trace : List SurfAccess}
    (hagree : SCCPAgree env regs) :
    OpRun tid (sccpOp env s).1 regs mem trace
        regs' mem' ↔
      OpRun tid s regs mem trace regs' mem' :=
  ⟨fun h => (sccpOp_complete hagree h).1,
   fun h => (sccpOp_sound hagree h).1⟩

/-- From the all-undefined environment
    agreement is free: nothing is claimed
    yet, as at the entry of the analysis. -/
theorem sccpAgree_undef (regs : OpRegs) :
    SCCPAgree (fun _ => .undef) regs := by
  intro r n h
  cases h

/-- One worklist round over block transfer
    functions: meet each block's output into
    the running environment, in list order. -/
def sccpWorklistStep
    (blocks : List (SCCPEnv → SCCPEnv))
    (env : SCCPEnv) : SCCPEnv :=
  blocks.foldl
    (fun e f => sccpMeetEnv e (f e)) env

/-- Worklist iteration: a fuel-bounded number
    of rounds.  The height bound above is why
    a real worklist needs no fuel: every
    register gains information at most twice
    before it is overdefined. -/
def sccpWorklist (fuel : Nat)
    (blocks : List (SCCPEnv → SCCPEnv))
    (env : SCCPEnv) : SCCPEnv :=
  match fuel with
  | 0 => env
  | fuel + 1 =>
      sccpWorklist fuel blocks
        (sccpWorklistStep blocks env)

theorem sccpWorklistStep_envLE
    (blocks : List (SCCPEnv → SCCPEnv))
    (env : SCCPEnv) :
    SCCPEnvLE env (sccpWorklistStep blocks env) := by
  unfold sccpWorklistStep
  induction blocks generalizing env with
  | nil => exact sccpEnvLE_refl env
  | cons f rest ih =>
      simp only [List.foldl_cons]
      intro r
      exact sccpLE_trans
        (sccpLE_meet_left (env r) (f env r))
        (ih (env := sccpMeetEnv env (f env)) r)

/-- Worklist rounds only gain information. -/
theorem sccpWorklist_envLE (fuel : Nat)
    (blocks : List (SCCPEnv → SCCPEnv))
    (env : SCCPEnv) :
    SCCPEnvLE env (sccpWorklist fuel blocks env) := by
  induction fuel generalizing env with
  | zero => exact sccpEnvLE_refl env
  | succ fuel ih =>
      intro r
      exact sccpLE_trans
        (sccpWorklistStep_envLE blocks env r)
        (ih (env := sccpWorklistStep blocks env) r)

/-- A worklist round preserves agreement
    when every block transfer does: the meet
    of two agreeing environments agrees. -/
theorem sccpAgree_worklistStep
    (blocks : List (SCCPEnv → SCCPEnv))
    (hblocks : ∀ f ∈ blocks, ∀ (env : SCCPEnv)
      (regs : OpRegs), SCCPAgree env regs →
        SCCPAgree (f env) regs)
    {env : SCCPEnv} {regs : OpRegs}
    (hagree : SCCPAgree env regs) :
    SCCPAgree (sccpWorklistStep blocks env)
      regs := by
  unfold sccpWorklistStep
  induction blocks generalizing env with
  | nil => exact hagree
  | cons f rest ih =>
      simp only [List.foldl_cons]
      exact ih
        (fun g hg =>
          hblocks g (List.mem_cons_of_mem f hg))
        (sccpAgree_meet hagree
          (hblocks f (by simp)
            env regs hagree))

theorem sccpAgree_worklist (fuel : Nat)
    (blocks : List (SCCPEnv → SCCPEnv))
    (hblocks : ∀ f ∈ blocks, ∀ (env : SCCPEnv)
      (regs : OpRegs), SCCPAgree env regs →
        SCCPAgree (f env) regs)
    {env : SCCPEnv} {regs : OpRegs}
    (hagree : SCCPAgree env regs) :
    SCCPAgree (sccpWorklist fuel blocks env)
      regs := by
  induction fuel generalizing env with
  | zero => exact hagree
  | succ fuel ih =>
      exact ih
        (sccpAgree_worklistStep blocks hblocks
          hagree)

/-- A stable worklist round is a fixpoint:
    further rounds change nothing. -/
theorem sccpWorklist_of_stable (fuel : Nat)
    (blocks : List (SCCPEnv → SCCPEnv))
    {env : SCCPEnv}
    (h : sccpWorklistStep blocks env = env) :
    sccpWorklist fuel blocks env = env := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      show sccpWorklist fuel blocks
          (sccpWorklistStep blocks env) = env
      rw [h]
      exact ih

/-- Example: the executable-edge payoff.  With
    register 3 known constant 1, only the
    then-arm is executable, so register 0
    stays the constant 4 — the dead arm's 5
    never meets into the result. -/
example :
    (sccpOp
      (sccpUpdate (fun _ => .undef) 3 (.const 1))
      (.ifElse (.reg 3)
        (.assign 0 (.lit 4))
        (.assign 0 (.lit 5)))).2 0 =
      .const 4 := by
  simp [sccpOp, sccpEval, sccpUpdate, sccpExpr,
    sccpToConstEnv, cpExpr]

/-- Example: with the condition overdefined,
    both edges are executable and the
    disagreeing arms meet to overdefined. -/
example :
    (sccpOp
      (sccpUpdate (fun _ => .undef) 3 .over)
      (.ifElse (.reg 3)
        (.assign 0 (.lit 4))
        (.assign 0 (.lit 5)))).2 0 =
      .over := by
  simp [sccpOp, sccpEval, sccpUpdate, sccpExpr,
    sccpToConstEnv, cpExpr, sccpJoinEnv,
    sccpJoin]

/-- Example: a read is overdefined, and
    arithmetic on an overdefined operand is
    overdefined, while arithmetic on an
    undefined operand stays undefined. -/
example :
    (sccpOp (fun _ => .undef)
      (.seq (.plainRead 7 0)
        (.assign 1 (.add (.reg 0) (.lit 3))))).2 1 =
      .over ∧
    sccpEval (fun _ => .undef)
        (.add (.reg 0) (.lit 3)) = .undef := by
  constructor
  · simp [sccpOp, sccpEval, sccpAdd, sccpUpdate,
      sccpExpr, sccpToConstEnv, cpExpr]
  · rfl

/- ── C++ refinement: modelled tables pinned ──

   The front-end core above mirrors tables of
   the real C++ implementation: the keyword
   table, operator spellings, type suffixes,
   the Pratt precedence table and the
   right-associative assignment operators.
   A mirror claim decays silently when either
   side changes, so the agreement is checked
   mechanically on every `make check-formal`:
   `tests/formal/check_refinement.py` extracts
   the C++ tables (KEYWORDS and kSuffixes in
   compiler/xphage_lexer/src/lexer.cpp, the
   spellings the lexer emits, the Prec enum in
   compiler/xphage_parse/include/parser.hpp
   composed with token_prec and
   is_right_assoc in parser.cpp, and the
   diagnostic registry in
   compiler/xphage_sema/src/diagnostic.cpp)
   and the modelled tables in this file, and
   fails on any disagreement: keywords exact
   in source order, operator spellings as
   sets, suffixes exact in longest-match
   order, precedence for every one of the 48
   operator spellings, right associativity as
   a set, and every diagnostic code named in
   this file present in the C++ registry
   (the full 77-code registry is pinned in the
   diagnostic-registry section below and
   checked exactly, in registry order).

   Primary sources for the shape.  Xavier
   Leroy, CACM 2009 (CompCert), cited above,
   for refinement as the relation between a
   model and an implementation — here only
   the table fragment of that relation, by
   extraction and comparison rather than by
   proof about the C++ code.  Pratt, POPL
   1973, cited above, for precedence as data,
   which is what makes the precedence table
   extractable at all.

   What is proved here: the modelled tables
   are pinned in full — every operator
   spelling's precedence value, the keyword
   count and distinctness, the suffix table
   and the assignment-operator set — so a
   change on the Lean side is a deliberate,
   visible edit, and the script then forces
   the same change, or a correction, on the
   C++ side.

   Honest scope.  Table refinement is not
   behavioural refinement: nothing here or in
   the script shows the C++ lexer tokenises
   as the model does beyond these tables, that
   the parser builds the modelled shapes, that
   semantic analysis implements the modelled
   checks, or that any diagnostic is emitted
   where the model says it should be.
   Positions and error recovery are
   unmodelled; the diagnostic registry itself
   is pinned in full below.  No whole-language or
   Rust-level claim is made; the limitations
   section stays. -/

/-- Every operator spelling's precedence,
    pinned in full against `token_prec`
    composed with the `Prec` enum (checked
    mechanically by
    `tests/formal/check_refinement.py`). -/
theorem frontPrec_full_table :
    frontPrec "<<=" = 1 ∧
    frontPrec ">>=" = 1 ∧
    frontPrec "+=" = 1 ∧
    frontPrec "->" = 0 ∧
    frontPrec "-=" = 1 ∧
    frontPrec "*=" = 1 ∧
    frontPrec "/=" = 1 ∧
    frontPrec "%=" = 1 ∧
    frontPrec "==" = 5 ∧
    frontPrec "=>" = 0 ∧
    frontPrec "!=" = 5 ∧
    frontPrec "<=" = 6 ∧
    frontPrec "<<" = 11 ∧
    frontPrec ">=" = 6 ∧
    frontPrec ">>" = 11 ∧
    frontPrec "&&" = 4 ∧
    frontPrec "&=" = 1 ∧
    frontPrec "^=" = 1 ∧
    frontPrec "|>" = 2 ∧
    frontPrec "||" = 3 ∧
    frontPrec "|=" = 1 ∧
    frontPrec ".." = 7 ∧
    frontPrec "::" = 0 ∧
    frontPrec "+" = 12 ∧
    frontPrec "-" = 12 ∧
    frontPrec "*" = 13 ∧
    frontPrec "/" = 13 ∧
    frontPrec "%" = 13 ∧
    frontPrec "=" = 1 ∧
    frontPrec "!" = 0 ∧
    frontPrec "<" = 6 ∧
    frontPrec ">" = 6 ∧
    frontPrec "&" = 10 ∧
    frontPrec "^" = 9 ∧
    frontPrec "." = 15 ∧
    frontPrec ":" = 0 ∧
    frontPrec "|" = 8 ∧
    frontPrec "?" = 15 ∧
    frontPrec "(" = 15 ∧
    frontPrec ")" = 0 ∧
    frontPrec "{" = 0 ∧
    frontPrec "}" = 0 ∧
    frontPrec "[" = 15 ∧
    frontPrec "]" = 0 ∧
    frontPrec "," = 0 ∧
    frontPrec ";" = 0 ∧
    frontPrec "@" = 0 ∧
    frontPrec "~" = 0 := by
  decide

/-- The keyword table has 83 distinct words,
    matching `KEYWORDS` in the real lexer in
    source order (checked mechanically). -/
theorem frontKeywords_length_pinned :
    frontKeywords.length = 83 := by
  decide

theorem frontKeywords_nodup :
    frontKeywords.Nodup := by
  decide

/-- The operator-spelling table has 48
    distinct spellings, matching the real
    lexer's emitted spellings as a set
    (checked mechanically). -/
theorem frontOpSpellings_length :
    frontOpSpellings.length = 48 := by
  decide

theorem frontOpSpellings_nodup :
    frontOpSpellings.Nodup := by
  decide

/-- The type-suffix table, pinned in
    longest-match order against `kSuffixes`
    in the real lexer (checked
    mechanically). -/
theorem frontSuffixes_table :
    frontSuffixes =
      ["isize", "usize", "i16", "i32", "i64",
       "u16", "u32", "u64", "f32", "f64", "i8",
       "u8"] :=
  rfl

/-- The right-associative operators are
    exactly the eleven assignment operators,
    matching `is_right_assoc` in the real
    parser (checked mechanically). -/
theorem frontAssignOps_table :
    frontAssignOps =
      ["=", "+=", "-=", "*=", "/=", "%=", "&=",
       "|=", "^=", "<<=", ">>="] :=
  rfl

theorem frontRightAssoc_assign_ops :
    ∀ op ∈ frontAssignOps,
      frontRightAssoc op = true := by
  decide

theorem frontRightAssoc_non_assign :
    frontRightAssoc "+" = false ∧
    frontRightAssoc "==" = false ∧
    frontRightAssoc "|>" = false := by
  decide



/- ── Memory-dependence scheduling ──

   The scheduling core above reorders assignments
   only; reads and writes kept their order because
   no memory-dependence licence was modelled.
   This section adds that licence for a straight-
   line block of assignments, plain loads and plain
   stores.  Two instructions may swap when the
   register Bernstein conditions hold (write/write,
   write/read, read/write disjoint) and the memory
   condition holds: if both touch the same location,
   both must be loads.  A load/store or store/store
   pair on one location is a true, anti- or output
   dependence and never swaps; distinct locations
   are the modelled form of a no-alias proof.

   Primary sources for the shape.  Bernstein,
   "Analysis of programs for parallel processing",
   IEEE Transactions on Electronic Computers
   15(5), 1966, cited above, for the three
   disjointness conditions, here extended with a
   fourth, memory, condition.  Allen & Kennedy,
   "Optimizing Compilers for Modern Architectures",
   Morgan Kaufmann 2002, ch. 2, on data dependence:
   two accesses to one location with at least one
   store are dependent (true RAW, anti WAR, output
   WAW), which is exactly the pair this licence
   refuses.  Muchnick, "Advanced Compiler Design
   and Implementation", Morgan Kaufmann 1997, on
   scheduling as dependence-preserving reordering
   and alias analysis as the licence for moving
   loads past stores.  Leroy, CACM 2009 (CompCert),
   cited above, for the preservation statement —
   here weakened in one honest place: swapping two
   accesses permutes the observable trace, so
   preservation is same final registers, same final
   memory, and traces equal as multisets
   (`List.Perm`), not the same trace order.  The
   rules and proofs are in this file's own style;
   no code is taken from those works.

   What is proved: independence is symmetric and
   is exactly the absence of the register and
   memory dependences named below; an independent
   adjacent pair swaps in both directions with
   same final state and permuted trace; a
   same-location load/store pair is never
   independent, so the licence cannot cross a
   memory dependence; concrete examples.

   Honest scope.  Locations are literal `Nat`s, so
   distinctness is decidable here; real alias
   analysis (pointer provenance, TBAA, escape) is
   not modelled, and no claim is made that the real
   backend proves two accesses disjoint.  Plain
   accesses only: acquire/release accesses are
   synchronization and are never reordered here.
   Straight-line adjacent swaps only, no latency,
   resource or register-pressure model, no
   scheduling across branches, loops or calls.
   SSA/phi SCCP, behavioural refinement of the
   C++ front end and the remaining diagnostic
   codes remain unmodelled.  No whole-language or
   Rust-level claim is made; the limitations
   section stays. -/

/-- One schedulable instruction with memory:
    an assignment, a plain load into a register,
    or a plain store of an expression. -/
inductive MemInstr where
  | assign (r : Nat) (e : OpExpr)
  | load (loc r : Nat)
  | store (loc : Nat) (e : OpExpr)
  deriving DecidableEq, Repr

/-- The statement an instruction executes as. -/
def MemInstr.toStmt : MemInstr → OpStmt
  | .assign r e => .assign r e
  | .load loc r => .plainRead loc r
  | .store loc e => .plainWrite loc e

/-- Registers an instruction reads. -/
def MemInstr.regReads : MemInstr → Nat → Bool
  | .assign _ e, q => exprUses e q
  | .load _ _, _ => false
  | .store _ e, q => exprUses e q

/-- Registers an instruction writes. -/
def MemInstr.regWrites : MemInstr → Nat → Bool
  | .assign r _, q => q == r
  | .load _ r, q => q == r
  | .store _ _, _ => false

/-- The memory access an instruction makes, if
    any: location and whether it writes. -/
def MemInstr.memAccess :
    MemInstr → Option (Nat × Bool)
  | .assign _ _ => none
  | .load loc _ => some (loc, false)
  | .store loc _ => some (loc, true)

/-- Memory-dependence-aware independence: the
    register Bernstein conditions plus the memory
    condition — same location only when both
    accesses are loads. -/
def MemIndependent (i j : MemInstr) : Prop :=
  (∀ q, ¬ (i.regWrites q = true ∧
    j.regWrites q = true)) ∧
  (∀ q, i.regWrites q = true →
    j.regReads q = false) ∧
  (∀ q, j.regWrites q = true →
    i.regReads q = false) ∧
  (∀ li wi lj wj, i.memAccess = some (li, wi) →
    j.memAccess = some (lj, wj) → li = lj →
    wi = false ∧ wj = false)

/-- Register dependence between two instructions:
    a write/write, write/read or read/write clash
    on some register. -/
def MemRegDep (i j : MemInstr) : Prop :=
  ∃ q, (i.regWrites q = true ∧
      j.regWrites q = true) ∨
    (i.regWrites q = true ∧
      j.regReads q = true) ∨
    (j.regWrites q = true ∧
      i.regReads q = true)

/-- Memory dependence: both access one location
    and at least one of them stores (Allen &
    Kennedy's data dependence). -/
def MemDep (i j : MemInstr) : Prop :=
  ∃ loc wi wj, i.memAccess = some (loc, wi) ∧
    j.memAccess = some (loc, wj) ∧
    (wi = true ∨ wj = true)

/-- Independence is exactly the absence of both
    dependences. -/
theorem memIndependent_iff_no_dependence
    (i j : MemInstr) :
    MemIndependent i j ↔
      ¬ MemRegDep i j ∧ ¬ MemDep i j := by
  constructor
  · rintro ⟨hww, hwr, hrw, hmem⟩
    constructor
    · rintro ⟨q, h | h | h⟩
      · exact hww q h
      · rw [hwr q h.1] at h
        cases h.2
      · rw [hrw q h.1] at h
        cases h.2
    · rintro ⟨loc, wi, wj, hi, hj, hw⟩
      obtain ⟨hwi, hwj⟩ :=
        hmem loc wi loc wj hi hj rfl
      rcases hw with hw | hw
      · rw [hw] at hwi; cases hwi
      · rw [hw] at hwj; cases hwj
  · rintro ⟨hreg, hmem⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q h
      exact hreg ⟨q, Or.inl h⟩
    · intro q h
      cases hr : j.regReads q with
      | false => rfl
      | true =>
          exact absurd ⟨q, Or.inr (Or.inl
            ⟨h, hr⟩)⟩ hreg
    · intro q h
      cases hr : i.regReads q with
      | false => rfl
      | true =>
          exact absurd ⟨q, Or.inr (Or.inr
            ⟨h, hr⟩)⟩ hreg
    · intro li wi lj wj hi hj hloc
      subst hloc
      by_cases hwi : wi = false
      · refine ⟨hwi, ?_⟩
        by_cases hwj : wj = false
        · exact hwj
        · exact absurd ⟨li, wi, wj, hi, hj,
            Or.inr (by
              cases wj with
              | false => exact absurd rfl hwj
              | true => rfl)⟩ hmem
      · exact absurd ⟨li, wi, wj, hi, hj,
          Or.inl (by
            cases wi with
            | false => exact absurd rfl hwi
            | true => rfl)⟩ hmem

/-- Independence is symmetric. -/
theorem memIndependent_symm {i j : MemInstr}
    (h : MemIndependent i j) :
    MemIndependent j i := by
  obtain ⟨hww, hwr, hrw, hmem⟩ := h
  refine ⟨fun q hq => hww q ⟨hq.2, hq.1⟩,
    hrw, hwr, ?_⟩
  intro lj wj li wi hj hi hloc
  obtain ⟨hwi, hwj⟩ :=
    hmem li wi lj wj hi hj hloc.symm
  exact ⟨hwj, hwi⟩

/-- A same-location load/store pair is never
    independent: the licence cannot cross a true
    or anti memory dependence. -/
theorem memIndependent_load_store_same_loc
    {loc r : Nat} {e : OpExpr} :
    ¬ MemIndependent (.load loc r)
      (.store loc e) := by
  intro h
  obtain ⟨_, hw⟩ := h.2.2.2 loc false loc true
    rfl rfl rfl
  cases hw

/-- A same-location store/store pair is never
    independent (output dependence). -/
theorem memIndependent_store_store_same_loc
    {loc : Nat} {e f : OpExpr} :
    ¬ MemIndependent (.store loc e)
      (.store loc f) := by
  intro h
  obtain ⟨hw, _⟩ := h.2.2.2 loc true loc true
    rfl rfl rfl
  cases hw

/-- Two loads of one location may swap (read/read
    is harmless), given distinct targets. -/
theorem memIndependent_load_load {loc r1 r2 : Nat}
    (h : r1 ≠ r2) :
    MemIndependent (.load loc r1)
      (.load loc r2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    simp [MemInstr.regWrites] at hq
    exact h (hq.1.symm.trans hq.2)
  · intro q _
    rfl
  · intro q _
    rfl
  · intro li wi lj wj hi hj _
    simp [MemInstr.memAccess] at hi hj
    exact ⟨hi.2, hj.2⟩

/-- An independent adjacent pair swaps: same
    final registers and memory, trace permuted.
    The read value a load observes is carried
    across unchanged — independence is what makes
    that sound, since no swapped store writes the
    loaded location or the registers the other
    instruction reads. -/
theorem memSched_swap {tid : Nat}
    {i j : MemInstr} (h : MemIndependent i j)
    {regs regs' : OpRegs} {mem mem' : OpMem}
    {trace : List SurfAccess}
    (hr : OpRun tid (.seq i.toStmt j.toStmt)
      regs mem trace regs' mem') :
    ∃ trace', OpRun tid
        (.seq j.toStmt i.toStmt)
        regs mem trace' regs' mem' ∧
      trace.Perm trace' := by
  obtain ⟨hww, hwr, hrw, hmem⟩ := h
  cases i with
  | assign r1 e1 =>
    cases j with
    | assign r2 e2 =>
        have hne : r1 ≠ r2 := by
          intro he; subst he
          exact hww r1 ⟨by
            simp [MemInstr.regWrites], by
            simp [MemInstr.regWrites]⟩
        have hu1 : exprUses e1 r2 = false :=
          hrw r2 (by simp [MemInstr.regWrites])
        have hu2 : exprUses e2 r1 = false :=
          hwr r1 (by simp [MemInstr.regWrites])
        simp only [MemInstr.toStmt] at hr ⊢
        cases hr with
        | seq h1 h2 =>
            cases h1; cases h2
            have heq : opUpdate
                  (opUpdate regs r2
                    (opEval regs e2)) r1
                  (opEval
                    (opUpdate regs r2
                      (opEval regs e2)) e1) =
                opUpdate
                  (opUpdate regs r1
                    (opEval regs e1)) r2
                  (opEval
                    (opUpdate regs r1
                      (opEval regs e1)) e2) := by
              rw [opEval_update_of_not_uses hu1,
                opEval_update_of_not_uses hu2]
              exact opUpdate_commute
                (fun he => hne he.symm)
            refine ⟨[], ?_, ?_⟩
            · rw [← heq]
              exact OpRun.seq OpRun.assign
                OpRun.assign
            · simp
    | load loc r2 =>
        have hne : r1 ≠ r2 := by
          intro he; subst he
          exact hww r1 ⟨by
            simp [MemInstr.regWrites], by
            simp [MemInstr.regWrites]⟩
        have hu1 : exprUses e1 r2 = false :=
          hrw r2 (by simp [MemInstr.regWrites])
        simp only [MemInstr.toStmt] at hr ⊢
        cases hr with
        | seq h1 h2 =>
            cases h1
            cases h2 with
            | plainRead =>
                rename_i v
                have heq : opUpdate
                      (opUpdate regs r2 v) r1
                      (opEval
                        (opUpdate regs r2 v) e1) =
                    opUpdate
                      (opUpdate regs r1
                        (opEval regs e1)) r2 v := by
                  rw [opEval_update_of_not_uses
                    hu1]
                  exact opUpdate_commute
                    (fun he => hne he.symm)
                refine ⟨[.plainRead tid loc v], ?_, ?_⟩
                · rw [← heq]
                  exact OpRun.seq OpRun.plainRead
                    OpRun.assign
                · simp
    | store loc e2 =>
        have hu2 : exprUses e2 r1 = false :=
          hwr r1 (by simp [MemInstr.regWrites])
        simp only [MemInstr.toStmt] at hr ⊢
        cases hr with
        | seq h1 h2 =>
            cases h1; cases h2
            have heq : opUpdate mem loc
                  (opEval regs e2) =
                opUpdate mem loc
                  (opEval (opUpdate regs r1
                    (opEval regs e1)) e2) := by
              rw [opEval_update_of_not_uses hu2]
            refine ⟨[.plainWrite tid loc (opEval regs e2)], ?_, ?_⟩
            · rw [← heq]
              exact OpRun.seq OpRun.plainWrite
                OpRun.assign
            · simp [opEval_update_of_not_uses hu2]
  | load loc1 r1 =>
    cases j with
    | assign r2 e2 =>
        have hne : r1 ≠ r2 := by
          intro he; subst he
          exact hww r1 ⟨by
            simp [MemInstr.regWrites], by
            simp [MemInstr.regWrites]⟩
        have hu2 : exprUses e2 r1 = false :=
          hwr r1 (by simp [MemInstr.regWrites])
        simp only [MemInstr.toStmt] at hr ⊢
        cases hr with
        | seq h1 h2 =>
            cases h1 with
            | plainRead =>
                rename_i v
                cases h2
                have heq : opUpdate
                      (opUpdate regs r2
                        (opEval regs e2)) r1 v =
                    opUpdate
                      (opUpdate regs r1 v) r2
                      (opEval
                        (opUpdate regs r1 v)
                        e2) := by
                  rw [opEval_update_of_not_uses
                    hu2]
                  exact opUpdate_commute
                    (fun he => hne he.symm)
                refine ⟨[.plainRead tid loc1 v], ?_, ?_⟩
                · rw [← heq]
                  exact OpRun.seq OpRun.assign
                    OpRun.plainRead
                · simp
    | load loc2 r2 =>
        have hne : r1 ≠ r2 := by
          intro he; subst he
          exact hww r1 ⟨by
            simp [MemInstr.regWrites], by
            simp [MemInstr.regWrites]⟩
        simp only [MemInstr.toStmt] at hr ⊢
        cases hr with
        | seq h1 h2 =>
            cases h1 with
            | plainRead =>
                rename_i v1
                cases h2 with
                | plainRead =>
                    rename_i v2
                    have heq : opUpdate
                          (opUpdate regs r2 v2)
                          r1 v1 =
                        opUpdate
                          (opUpdate regs r1 v1)
                          r2 v2 :=
                      opUpdate_commute
                        (fun he => hne he.symm)
                    refine ⟨[.plainRead tid loc2 v2, .plainRead tid loc1 v1], ?_, ?_⟩
                    · rw [← heq]
                      exact OpRun.seq
                        OpRun.plainRead
                        OpRun.plainRead
                    · simp [List.Perm.swap]
    | store loc2 e2 =>
        have hloc : loc1 ≠ loc2 := by
          intro he; subst he
          obtain ⟨_, hw⟩ := hmem loc1 false
            loc1 true rfl rfl rfl
          cases hw
        have hu2 : exprUses e2 r1 = false :=
          hwr r1 (by simp [MemInstr.regWrites])
        simp only [MemInstr.toStmt] at hr ⊢
        cases hr with
        | seq h1 h2 =>
            cases h1 with
            | plainRead =>
                rename_i v
                cases h2
                have heq : opUpdate mem loc2
                      (opEval regs e2) =
                    opUpdate mem loc2
                      (opEval
                        (opUpdate regs r1 v)
                        e2) := by
                  rw [opEval_update_of_not_uses
                    hu2]
                refine ⟨[.plainWrite tid loc2 (opEval regs e2), .plainRead tid loc1 v], ?_, ?_⟩
                · rw [← heq]
                  exact OpRun.seq
                    OpRun.plainWrite
                    OpRun.plainRead
                · simp [List.Perm.swap, opEval_update_of_not_uses hu2]
  | store loc1 e1 =>
    cases j with
    | assign r2 e2 =>
        have hu1 : exprUses e1 r2 = false :=
          hrw r2 (by simp [MemInstr.regWrites])
        simp only [MemInstr.toStmt] at hr ⊢
        cases hr with
        | seq h1 h2 =>
            cases h1; cases h2
            have heq : opUpdate mem loc1
                  (opEval
                    (opUpdate regs r2
                      (opEval regs e2)) e1) =
                opUpdate mem loc1
                  (opEval regs e1) := by
              rw [opEval_update_of_not_uses hu1]
            refine ⟨[.plainWrite tid loc1 (opEval (opUpdate regs r2 (opEval regs e2)) e1)], ?_, ?_⟩
            · rw [← heq]
              exact OpRun.seq OpRun.assign
                OpRun.plainWrite
            · simp [opEval_update_of_not_uses hu1]
    | load loc2 r2 =>
        have hloc : loc1 ≠ loc2 := by
          intro he; subst he
          obtain ⟨hw, _⟩ := hmem loc1 true
            loc1 false rfl rfl rfl
          cases hw
        have hu1 : exprUses e1 r2 = false :=
          hrw r2 (by simp [MemInstr.regWrites])
        simp only [MemInstr.toStmt] at hr ⊢
        cases hr with
        | seq h1 h2 =>
            cases h1
            cases h2 with
            | plainRead =>
                rename_i v
                have heq : opUpdate mem loc1
                      (opEval
                        (opUpdate regs r2 v) e1) =
                    opUpdate mem loc1
                      (opEval regs e1) := by
                  rw [opEval_update_of_not_uses
                    hu1]
                refine ⟨[.plainRead tid loc2 v, .plainWrite tid loc1 (opEval (opUpdate regs r2 v) e1)], ?_, ?_⟩
                · rw [← heq]
                  exact OpRun.seq
                    OpRun.plainRead
                    OpRun.plainWrite
                · simp [List.Perm.swap, opEval_update_of_not_uses hu1]
    | store loc2 e2 =>
        have hloc : loc1 ≠ loc2 := by
          intro he; subst he
          obtain ⟨hw, _⟩ := hmem loc1 true
            loc1 true rfl rfl rfl
          cases hw
        simp only [MemInstr.toStmt] at hr ⊢
        cases hr with
        | seq h1 h2 =>
            cases h1; cases h2
            have heq : opUpdate
                  (opUpdate mem loc2
                    (opEval regs e2)) loc1
                  (opEval regs e1) =
                opUpdate
                  (opUpdate mem loc1
                    (opEval regs e1)) loc2
                  (opEval regs e2) :=
              opUpdate_commute (fun he => hloc he.symm)
            refine ⟨[.plainWrite tid loc2 (opEval regs e2), .plainWrite tid loc1 (opEval regs e1)], ?_, ?_⟩
            · rw [← heq]
              exact OpRun.seq OpRun.plainWrite
                  OpRun.plainWrite
            · simp [List.Perm.swap]

/-- Swapping is its own inverse licence: the
    swapped pair swaps back, so preservation
    holds in both directions. -/
theorem memSched_swap_iff {tid : Nat}
    {i j : MemInstr} (h : MemIndependent i j)
    {regs regs' : OpRegs} {mem mem' : OpMem} :
    (∃ trace, OpRun tid (.seq i.toStmt j.toStmt)
        regs mem trace regs' mem') ↔
      ∃ trace, OpRun tid (.seq j.toStmt i.toStmt)
        regs mem trace regs' mem' := by
  constructor
  · rintro ⟨trace, hr⟩
    obtain ⟨trace', hr', _⟩ :=
      memSched_swap h hr
    exact ⟨trace', hr'⟩
  · rintro ⟨trace, hr⟩
    obtain ⟨trace', hr', _⟩ :=
      memSched_swap (memIndependent_symm h) hr
    exact ⟨trace', hr'⟩

/-- Example: a load and a store of distinct
    locations, the store not reading the load's
    target, are independent. -/
example :
    MemIndependent (.load 0 1)
      (.store 2 (.reg 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [MemInstr.regWrites, MemInstr.regReads,
      MemInstr.memAccess, exprUses]

/-- Example: the same pair on one location is
    dependent and refused. -/
example :
    ¬ MemIndependent (.load 0 1)
      (.store 0 (.reg 3)) :=
  memIndependent_load_store_same_loc



/- ── SSA form and phi nodes for SCCP ──

   The SCCP core above works over registers in
   structured control flow: merges join whole
   environments, and there is no SSA form, no phi
   node and no sparse def-use worklist.  This
   section adds the SSA layer the real sparse
   algorithm runs on: versioned names (register,
   version), a lattice value per version, phi
   nodes at merges whose value is the meet of
   their incoming versions, executable-edge phi
   evaluation (only predecessors control can
   actually arrive from contribute), single
   assignment as a checked property of a
   definition list, and def-use edges as the
   sparse worklist's routes.

   Primary sources for the shape.  Cytron,
   Ferrante, Rosen, Wegman & Zadeck,
   "Efficiently computing static single
   assignment form and the control dependence
   graph", ACM Transactions on Programming
   Languages and Systems 13(4), 1991: each
   variable assigned once, phi-functions at
   merge points selecting among incoming
   definitions, dominance frontiers placing
   them.  Wegman & Zadeck, TOPLAS 1991, cited
   above: SCCP over SSA form, executable edges,
   and the sparse worklist that revisits only
   uses of a name whose lattice value changed.
   Cousot & Cousot, POPL 1977, cited above, for
   the soundness relation between the abstract
   phi value and concrete incoming values.  The
   definitions and proofs are in this file's own
   style; no code is taken from those works.

   What is proved: a phi value is the least
   upper bound of its incoming values (each
   incoming value is below it, and any common
   upper bound is above it); a constant phi
   comes from a constant incoming version and
   every constant incoming version agrees with
   it, so under agreement with concrete values
   the phi constant is the concrete value; a
   phi over executable predecessors ignores dead
   predecessors entirely — a dead arm's distinct
   constant cannot poison the merge, the sparse
   form of the earlier executable-edge result;
   defining versions in a duplicate-free list
   never disturbs an earlier version's value
   (single assignment made operational); and
   def-use edges route a changed name exactly
   to its recorded uses.

   Honest scope.  This is the SSA data layer,
   not SSA construction: no dominance or
   dominance-frontier computation, no renaming
   pass over a control-flow graph, no proof the
   real backend builds this form, and the
   worklist here is the edge relation, not a
   proved-terminating sparse solver over a CFG
   (the lattice height bound above is what such
   a solver's termination rests on).  Behavioural
   refinement of the C++ front end and the
   remaining diagnostic codes remain unmodelled.
   No whole-language or Rust-level claim is
   made; the limitations section stays. -/

/-- An SSA name: a register and its version.
    Each name is defined at most once. -/
abbrev SSAName := Nat × Nat

/-- A lattice value per SSA name. -/
abbrev SSAEnv := SSAName → SCCPVal

/-- The value of a phi node: the meet (least
    upper bound) of its incoming versions'
    values, undefined when there are none. -/
def ssaPhi (env : SSAEnv) :
    List SSAName → SCCPVal
  | [] => .undef
  | name :: rest =>
      sccpMeet (env name) (ssaPhi env rest)

theorem ssaPhi_nil (env : SSAEnv) :
    ssaPhi env [] = .undef :=
  rfl

theorem ssaPhi_cons (env : SSAEnv)
    (name : SSAName) (rest : List SSAName) :
    ssaPhi env (name :: rest) =
      sccpMeet (env name) (ssaPhi env rest) :=
  rfl

/-- Every incoming value is below the phi
    value in the information order. -/
theorem ssaPhi_le_of_mem {env : SSAEnv}
    {names : List SSAName} {name : SSAName}
    (h : name ∈ names) :
    SCCPLE (env name) (ssaPhi env names) := by
  induction names with
  | nil => cases h
  | cons head rest ih =>
      rw [ssaPhi_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact sccpLE_meet_left _ _
      · exact sccpLE_trans (ih h)
          (sccpLE_meet_right _ _)

/-- The phi value is the least such bound: any
    common upper bound of the incoming values
    is above it. -/
theorem ssaPhi_least {env : SSAEnv}
    {names : List SSAName} {bound : SCCPVal}
    (h : ∀ name ∈ names,
      SCCPLE (env name) bound) :
    SCCPLE (ssaPhi env names) bound := by
  induction names with
  | nil => exact sccpLE_undef bound
  | cons head rest ih =>
      rw [ssaPhi_cons]
      apply sccpMeet_least
      · exact h head (by simp)
      · exact ih (fun name hname =>
          h name (List.mem_cons_of_mem head
            hname))

/-- A constant phi comes from somewhere: some
    incoming version already holds that
    constant. -/
theorem ssaPhi_const_source {env : SSAEnv}
    {names : List SSAName} {n : Nat}
    (h : ssaPhi env names = .const n) :
    ∃ name ∈ names, env name = .const n := by
  induction names with
  | nil =>
      rw [ssaPhi_nil] at h
      cases h
  | cons head rest ih =>
      rw [ssaPhi_cons] at h
      rcases sccpMeet_const_iff.mp h with
        ⟨hhead, _⟩ | ⟨_, hrest⟩
      · exact ⟨head, by simp, hhead⟩
      · obtain ⟨name, hname, hval⟩ := ih hrest
        exact ⟨name,
          List.mem_cons_of_mem head hname,
          hval⟩

/-- Every constant incoming version agrees with
    a constant phi: distinct constants would
    meet to overdefined, not to a constant. -/
theorem ssaPhi_const_agree {env : SSAEnv}
    {names : List SSAName} {name : SSAName}
    {n m : Nat} (hmem : name ∈ names)
    (hphi : ssaPhi env names = .const n)
    (hname : env name = .const m) :
    m = n := by
  have hle : SCCPLE (env name)
      (ssaPhi env names) :=
    ssaPhi_le_of_mem hmem
  rw [hphi, hname] at hle
  exact hle

/-- Agreement between abstract SSA values and
    concrete version values. -/
def SSAAgree (env : SSAEnv)
    (vals : SSAName → Nat) : Prop :=
  ∀ name n, env name = .const n →
    vals name = n

/-- Phi soundness: a constant phi is the
    concrete value of the incoming version it
    came from, under agreement. -/
theorem ssaPhi_sound {env : SSAEnv}
    {vals : SSAName → Nat}
    {names : List SSAName} {n : Nat}
    (hagree : SSAAgree env vals)
    (h : ssaPhi env names = .const n) :
    ∃ name ∈ names, vals name = n := by
  obtain ⟨name, hname, hval⟩ :=
    ssaPhi_const_source h
  exact ⟨name, hname, hagree name n hval⟩

/-- A phi over predecessor edges, each marked
    executable or not: only executable
    predecessors contribute. -/
def ssaPhiExec (env : SSAEnv)
    (preds : List (SSAName × Bool)) :
    SCCPVal :=
  ssaPhi env
    ((preds.filter (fun p => p.2)).map
      Prod.fst)

/-- A dead predecessor contributes nothing:
    adding one never changes the phi value,
    whatever constant it holds. -/
theorem ssaPhiExec_dead_head (env : SSAEnv)
    (name : SSAName)
    (preds : List (SSAName × Bool)) :
    ssaPhiExec env ((name, false) :: preds) =
      ssaPhiExec env preds := by
  simp [ssaPhiExec]

/-- The sparse executable-edge result: when the
    only executable predecessor holds a
    constant, the phi is that constant, even if
    a dead predecessor holds a different one. -/
theorem ssaPhiExec_single_live {env : SSAEnv}
    {live dead : SSAName} {n : Nat}
    (hlive : env live = .const n) :
    ssaPhiExec env
        [(live, true), (dead, false)] =
      .const n := by
  simp [ssaPhiExec, ssaPhi, hlive,
    sccpMeet_undef_right]

/-- Defining one SSA version: update its
    lattice value, leave every other name. -/
def ssaDefine (env : SSAEnv) (name : SSAName)
    (val : SCCPVal) : SSAEnv :=
  fun other =>
    if other = name then val else env other

theorem ssaDefine_self (env : SSAEnv)
    (name : SSAName) (val : SCCPVal) :
    ssaDefine env name val name = val := by
  simp [ssaDefine]

theorem ssaDefine_ne {env : SSAEnv}
    {name other : SSAName} {val : SCCPVal}
    (h : other ≠ name) :
    ssaDefine env name val other =
      env other := by
  simp [ssaDefine, h]

/-- Defining a list of versions in order. -/
def ssaDefineAll (env : SSAEnv) :
    List (SSAName × SCCPVal) → SSAEnv
  | [] => env
  | (name, val) :: rest =>
      ssaDefineAll (ssaDefine env name val) rest

/-- Single assignment, operationally: in a
    duplicate-free definition list, a version's
    value survives every later definition —
    nothing is ever redefined. -/
theorem ssaDefineAll_preserves {env : SSAEnv}
    {defs : List (SSAName × SCCPVal)}
    (hnodup :
      (defs.map Prod.fst).Nodup)
    {name : SSAName} {val : SCCPVal}
    (hmem : (name, val) ∈ defs) :
    ssaDefineAll env defs name = val := by
  induction defs generalizing env with
  | nil => cases hmem
  | cons head rest ih =>
      obtain ⟨headName, headVal⟩ := head
      simp only [List.map_cons,
        List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with
        heq | hmem
      · injection heq with hname hval
        subst hname; subst hval
        show ssaDefineAll
            (ssaDefine env name val) rest
            name = val
        have hframe : ∀ (e : SSAEnv)
            (ds : List (SSAName × SCCPVal)),
            name ∉ ds.map Prod.fst →
            ssaDefineAll e ds name = e name := by
          intro e ds
          induction ds generalizing e with
          | nil => intro _; rfl
          | cons d ds ihds =>
              obtain ⟨dn, dv⟩ := d
              intro hnotin
              simp only [List.map_cons,
                List.mem_cons, not_or] at hnotin
              show ssaDefineAll
                  (ssaDefine e dn dv) ds
                  name = e name
              rw [ihds (e := ssaDefine e dn dv) hnotin.2]
              exact ssaDefine_ne
                (fun he => hnotin.1 he)
        rw [hframe _ rest hnodup.1]
        exact ssaDefine_self env name val
      · exact ih hnodup.2 hmem

/-- Def-use edges: pairs of a defined name and
    a name whose value depends on it — the
    routes a sparse worklist follows when a
    name's lattice value changes. -/
def ssaUsesOf (edges : List (SSAName × SSAName))
    (name : SSAName) : List SSAName :=
  (edges.filter (fun e => e.1 = name)).map
    Prod.snd

/-- A recorded use is routed to: if an edge
    from `name` to `use` exists, `use` is among
    the names revisited when `name` changes. -/
theorem ssaUsesOf_mem_of_edge
    {edges : List (SSAName × SSAName)}
    {name use : SSAName}
    (h : (name, use) ∈ edges) :
    use ∈ ssaUsesOf edges name := by
  unfold ssaUsesOf
  apply List.mem_map.mpr
  exact ⟨(name, use),
    List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

/-- Only recorded uses are routed to: every
    revisited name has an edge from the changed
    name, so the sparse worklist never revisits
    an unrelated version. -/
theorem ssaUsesOf_edge_of_mem
    {edges : List (SSAName × SSAName)}
    {name use : SSAName}
    (h : use ∈ ssaUsesOf edges name) :
    (name, use) ∈ edges := by
  unfold ssaUsesOf at h
  obtain ⟨⟨a, b⟩, hmem, hb⟩ :=
    List.mem_map.mp h
  obtain ⟨hedge, hname⟩ :=
    List.mem_filter.mp hmem
  have ha : a = name := by
    simpa using hname
  subst ha
  simp only [Prod.snd] at hb
  subst hb
  exact hedge

/-- Example: a phi of two versions of register
    0, one constant and one undefined, is the
    constant. -/
example :
    ssaPhi
        (ssaDefine (fun _ => .undef)
          (0, 1) (.const 7))
        [(0, 1), (0, 2)] = .const 7 := by
  simp [ssaPhi, ssaDefine, sccpMeet]

/-- Example: distinct constants meet through a
    phi to overdefined. -/
example :
    ssaPhi
        (fun name =>
          if name = (0, 1) then .const 7
          else .const 9)
        [(0, 1), (0, 2)] = .over := by
  simp [ssaPhi, sccpMeet]




end XPhageCore
