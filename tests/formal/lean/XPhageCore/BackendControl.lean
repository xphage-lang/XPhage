/- XPhage formal core — BackendControl: backend control-flow/call and aggregate flattening.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.ParserExt

namespace XPhageCore

/- ── Backend control-flow and call core ─────────────────────

   The backend preservation subset above covers
   straight-line code; the structured branch core covers
   selection as a source-level shape.  This section
   mechanizes the missing machine layer: compiled
   control flow and calls on a program-counter machine.
   The source fragment extends `SExpr` with
   `if a < b then t else e`, a `while a < b` loop over
   an accumulator (bound as `var 0` in the condition
   and body, starting at 0, returning the final
   accumulator), one-argument calls into a function
   table (the parameter is `var 0` in the callee,
   recursion included, bounded by source fuel), and
   addition/multiplication of subexpressions so call
   results compose.  Compilation emits relative jumps
   -- forward for branch/loop exit, backward for the
   loop back-edge -- a compare-and-jump that pops both
   operands (the emitter's `cmp`/`jcc` shape), and
   `call`/`ret` over an explicit frame stack (saved
   code, return pc, saved environment; the argument
   moves into a fresh one-slot environment, the result
   stays on the value stack).  Each function compiles
   to its own segment ending in `ret`.

   Proved for every source program, function table,
   environment, stack, frame stack, and code placement:
   if the source evaluates to `v` within its fuel, the
   machine steps from the compiled segment to just past
   it with `v` pushed, the environment and frames
   restored (`compileC_preserves`); in particular a
   whole program halts (no step) with its source value
   (`compileC_program_halts`).  The statement is
   placement-independent (`Seg`: the segment occurs at
   the pc), so compiled fragments compose inside larger
   code, branches, loops and callees alike.  Honest
   scope: mathematical integers, one argument, no
   aggregates/closures/FFI, label resolution is relative
   offsets only (no assembler encoding), the panic
   paths and the C++ emitter are outside, and this is
   not a verified compiler.  Sources: Leroy, "Formal
   Verification of a Realistic Compiler", CACM 52(7),
   2009 (simulation/preservation discipline); Appel,
   *Modern Compiler Implementation*, 1998 (frames and
   calling conventions).  The model and proofs are this
   project's own. -/

namespace BackendControl

/-- Source fragment with control flow and calls over
    the straight-line `SExpr` subset. -/
inductive CExpr where
  | base (e : SExpr)
  | ifLt (a b : SExpr) (t e : CExpr)
  | whileLt (a b : SExpr) (body : CExpr)
  | call (f : Nat) (arg : SExpr)
  | addC (x y : CExpr)
  | mulC (x y : CExpr)
  deriving DecidableEq, Repr

mutual
/-- Source evaluation, fuel-bounded for loops and
    recursive calls. -/
def cEval : Nat → List CExpr → List Int → CExpr →
    Option Int
  | 0, _, _, _ => none
  | _ + 1, _, env, .base e => some (sEval env e)
  | fuel + 1, funcs, env, .ifLt a b t e =>
      if sEval env a < sEval env b then
        cEval fuel funcs env t
      else cEval fuel funcs env e
  | fuel + 1, funcs, env, .whileLt a b body =>
      cWhile fuel funcs env a b body 0
  | fuel + 1, funcs, env, .call f arg =>
      match funcs[f]? with
      | some body => cEval fuel funcs [sEval env arg] body
      | none => none
  | fuel + 1, funcs, env, .addC x y =>
      match cEval fuel funcs env x,
          cEval fuel funcs env y with
      | some vx, some vy => some (vx + vy)
      | _, _ => none
  | fuel + 1, funcs, env, .mulC x y =>
      match cEval fuel funcs env x,
          cEval fuel funcs env y with
      | some vx, some vy => some (vx * vy)
      | _, _ => none

/-- Loop evaluation carrying the accumulator, bound as
    `var 0` in condition and body. -/
def cWhile : Nat → List CExpr → List Int → SExpr →
    SExpr → CExpr → Int → Option Int
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, funcs, env, a, b, body, acc =>
      if sEval (acc :: env) a < sEval (acc :: env) b then
        match cEval fuel funcs (acc :: env) body with
        | some v => cWhile fuel funcs env a b body v
        | none => none
      else some acc
end

/-- Machine instructions: the straight-line subset plus
    relative jumps, compare-and-jump, drop, pop-env,
    call/ret. -/
inductive CInstr where
  | base (i : Instr)
  | jumpFwd (n : Nat)
  | jumpBack (n : Nat)
  | jumpIfLtFwd (n : Nat)
  | drop
  | popEnv
  | call (f : Nat)
  | ret
  deriving DecidableEq, Repr

/-- A saved call frame. -/
structure Frame where
  code : List CInstr
  pc : Nat
  env : List Int
  deriving DecidableEq, Repr

/-- Machine state. -/
structure CState where
  code : List CInstr
  pc : Nat
  env : List Int
  stack : List Int
  frames : List Frame
  deriving DecidableEq, Repr

/-- One machine step; `none` is halted (pc past the
    segment, or `ret` with no frame). -/
def cStep (funcs : List (List CInstr)) (st : CState) :
    Option CState :=
  match st.code[st.pc]? with
  | none => none
  | some (.base i) =>
      let st' := execInstr ⟨st.env, st.stack⟩ i
      some ⟨st.code, st.pc + 1, st'.env, st'.stack,
        st.frames⟩
  | some (.jumpFwd n) =>
      some ⟨st.code, st.pc + 1 + n, st.env, st.stack,
        st.frames⟩
  | some (.jumpBack n) =>
      some ⟨st.code, st.pc - n, st.env, st.stack,
        st.frames⟩
  | some (.jumpIfLtFwd n) =>
      match st.stack with
      | b :: a :: rest =>
          if a < b then
            some ⟨st.code, st.pc + 1 + n, st.env, rest,
              st.frames⟩
          else
            some ⟨st.code, st.pc + 1, st.env, rest,
              st.frames⟩
      | _ => none
  | some .drop =>
      match st.stack with
      | _ :: rest =>
          some ⟨st.code, st.pc + 1, st.env, rest,
            st.frames⟩
      | [] => none
  | some .popEnv =>
      match st.env with
      | v :: env' =>
          some ⟨st.code, st.pc + 1, env', v :: st.stack,
            st.frames⟩
      | [] => none
  | some (.call f) =>
      match funcs[f]?, st.stack with
      | some body, arg :: rest =>
          some ⟨body, 0, [arg], rest,
            ⟨st.code, st.pc + 1, st.env⟩ :: st.frames⟩
      | _, _ => none
  | some .ret =>
      match st.frames with
      | fr :: frames =>
          some ⟨fr.code, fr.pc, fr.env, st.stack, frames⟩
      | [] => none

/-- Zero or more machine steps. -/
inductive CSteps (funcs : List (List CInstr)) :
    CState → CState → Prop where
  | refl (st : CState) : CSteps funcs st st
  | step {st st' st'' : CState} :
      cStep funcs st = some st' →
      CSteps funcs st' st'' → CSteps funcs st st''

theorem CSteps.one {funcs : List (List CInstr)}
    {st st' : CState} (h : cStep funcs st = some st') :
    CSteps funcs st st' :=
  CSteps.step h (CSteps.refl st')

theorem CSteps.trans {funcs : List (List CInstr)}
    {a b c : CState} (h₁ : CSteps funcs a b)
    (h₂ : CSteps funcs b c) : CSteps funcs a c := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact CSteps.step h (ih h₂)

/-- The loop segment after the initial accumulator
    push, given the compiled body: bind the accumulator
    as `var 0`, condition, exit jump, body, unbind,
    back-edge, and the exit that pushes the final
    accumulator back. -/
def whileSegC (a b : SExpr) (bodyCode : List CInstr) :
    List CInstr :=
  [.base .bind] ++
  (compile a).map CInstr.base ++
  (compile b).map CInstr.base ++
  [.jumpIfLtFwd 1, .jumpFwd (bodyCode.length + 2)] ++
  bodyCode ++
  [.base .unbind,
    .jumpBack ((compile a).length + (compile b).length +
      bodyCode.length + 4),
    .popEnv]

/-- Compilation to relative-jump machine code. -/
def compileC : CExpr → List CInstr
  | .base e => (compile e).map CInstr.base
  | .ifLt a b t e =>
      (compile a).map CInstr.base ++
      (compile b).map CInstr.base ++
      [.jumpIfLtFwd ((compileC e).length + 1)] ++
      compileC e ++
      [.jumpFwd (compileC t).length] ++
      compileC t
  | .whileLt a b body =>
      [.base (.push 0)] ++ whileSegC a b (compileC body)
  | .call f arg =>
      (compile arg).map CInstr.base ++ [.call f]
  | .addC x y =>
      compileC x ++ compileC y ++ [.base .add]
  | .mulC x y =>
      compileC x ++ compileC y ++ [.base .mul]

/-- Each function compiles to its own segment ending
    in `ret`. -/
def compileFuncs (funcs : List CExpr) :
    List (List CInstr) :=
  funcs.map (fun body => compileC body ++ [.ret])

/-- The segment `seg` occurs in `code` at `pc`. -/
def Seg (code : List CInstr) (pc : Nat)
    (seg : List CInstr) : Prop :=
  ∀ i, i < seg.length → code[pc + i]? = seg[i]?

theorem Seg.head {code : List CInstr} {pc : Nat}
    {i : CInstr} {seg : List CInstr}
    (h : Seg code pc (i :: seg)) : code[pc]? = some i := by
  have := h 0 (by simp)
  simpa using this

theorem Seg.tail {code : List CInstr} {pc : Nat}
    {i : CInstr} {seg : List CInstr}
    (h : Seg code pc (i :: seg)) :
    Seg code (pc + 1) seg := by
  intro j hj
  have := h (j + 1) (by simp; omega)
  have hpc : pc + (j + 1) = pc + 1 + j := by omega
  rw [hpc] at this
  simpa using this

theorem Seg.append_left {code : List CInstr} {pc : Nat}
    (xs : List CInstr) {ys : List CInstr}
    (h : Seg code pc (xs ++ ys)) : Seg code pc xs := by
  intro i hi
  have := h i (by simp; omega)
  rwa [List.getElem?_append_left hi] at this

theorem Seg.append_right {code : List CInstr} {pc : Nat}
    {xs : List CInstr} (ys : List CInstr)
    (h : Seg code pc (xs ++ ys)) :
    Seg code (pc + xs.length) ys := by
  intro i hi
  have := h (xs.length + i) (by simp; omega)
  have hpc : pc + (xs.length + i) =
      pc + xs.length + i := by omega
  rw [hpc, List.getElem?_append_right (by omega)] at this
  have hlen : xs.length + i - xs.length = i := by omega
  rw [hlen] at this
  exact this

theorem Seg.self (seg : List CInstr) : Seg seg 0 seg := by
  intro i hi
  simp

/-- A straight-line segment executes exactly as `exec`
    does, advancing the pc past it. -/
theorem steps_base_segment {funcs : List (List CInstr)} :
    ∀ (instrs : List Instr) (code : List CInstr)
      (pc : Nat) (env stack : List Int)
      (frames : List Frame),
      Seg code pc (instrs.map CInstr.base) →
      CSteps funcs ⟨code, pc, env, stack, frames⟩
        ⟨code, pc + instrs.length,
          (exec ⟨env, stack⟩ instrs).env,
          (exec ⟨env, stack⟩ instrs).stack, frames⟩ := by
  intro instrs
  induction instrs with
  | nil =>
      intro code pc env stack frames _
      simp only [List.length_nil, Nat.add_zero]
      exact CSteps.refl _
  | cons i rest ih =>
      intro code pc env stack frames hseg
      have hhead : code[pc]? = some (CInstr.base i) := by
        have := hseg.head
        simpa using this
      have hstep : cStep funcs
          ⟨code, pc, env, stack, frames⟩ =
          some ⟨code, pc + 1,
            (execInstr ⟨env, stack⟩ i).env,
            (execInstr ⟨env, stack⟩ i).stack, frames⟩ := by
        simp [cStep, hhead]
      refine CSteps.trans (CSteps.one hstep) ?_
      have htail : Seg code (pc + 1)
          (rest.map CInstr.base) := by
        have := hseg.tail
        simpa using this
      have := ih code (pc + 1)
        (execInstr ⟨env, stack⟩ i).env
        (execInstr ⟨env, stack⟩ i).stack frames htail
      have hpc : pc + 1 + rest.length =
          pc + (rest.length + 1) := by omega
      rw [hpc] at this
      simpa [exec] using this

/-- Compiled straight-line code pushes its source
    value, in place, at any placement. -/
theorem steps_compile_base {funcs : List (List CInstr)}
    (e : SExpr) (code : List CInstr) (pc : Nat)
    (env stack : List Int) (frames : List Frame)
    (hseg : Seg code pc ((compile e).map CInstr.base)) :
    CSteps funcs ⟨code, pc, env, stack, frames⟩
      ⟨code, pc + (compile e).length, env,
        sEval env e :: stack, frames⟩ := by
  have := steps_base_segment (funcs := funcs) (compile e)
    code pc env stack frames hseg
  rw [compile_preserves] at this
  exact this

theorem compileC_whileLt (a b : SExpr) (body : CExpr) :
    compileC (.whileLt a b body) =
      [.base (.push 0)] ++ whileSegC a b (compileC body) :=
  rfl

theorem compileFuncs_get {funcs : List CExpr} {f : Nat}
    {body : CExpr} (h : funcs[f]? = some body) :
    (compileFuncs funcs)[f]? =
      some (compileC body ++ [.ret]) := by
  simp [compileFuncs, h]

/-- Preservation, by source-fuel induction: expression
    and loop statements together, since each calls the
    other at one less fuel. -/
theorem compileC_preserves_aux : ∀ fuel : Nat,
    (∀ (funcs : List CExpr) (env : List Int) (e : CExpr)
        (v : Int),
      cEval fuel funcs env e = some v →
      ∀ (code : List CInstr) (pc : Nat)
        (stack : List Int) (frames : List Frame),
        Seg code pc (compileC e) →
        CSteps (compileFuncs funcs)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileC e).length, env,
            v :: stack, frames⟩) ∧
    (∀ (funcs : List CExpr) (env : List Int)
        (a b : SExpr) (body : CExpr) (acc v : Int),
      cWhile fuel funcs env a b body acc = some v →
      ∀ (code : List CInstr) (pc : Nat)
        (stack : List Int) (frames : List Frame),
        Seg code pc (whileSegC a b (compileC body)) →
        CSteps (compileFuncs funcs)
          ⟨code, pc, env, acc :: stack, frames⟩
          ⟨code,
            pc + (whileSegC a b (compileC body)).length,
            env, v :: stack, frames⟩) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro funcs env e v h
        cases e <;> simp [cEval] at h
      · intro funcs env a b body acc v h
        simp [cWhile] at h
  | succ fuel ih =>
      obtain ⟨ihEval, ihWhile⟩ := ih
      constructor
      · intro funcs env e v h code pc stack frames hseg
        cases e with
        | base e =>
            simp only [cEval] at h
            injection h with h
            subst h
            have hseg' : Seg code pc
                ((compile e).map CInstr.base) := hseg
            have := steps_compile_base (funcs := compileFuncs funcs) e code pc env stack
              frames hseg'
            simpa [compileC] using this
        | ifLt a b t e =>
            have hseg' : Seg code pc
                ((compile a).map CInstr.base ++
                  ((compile b).map CInstr.base ++
                    ([.jumpIfLtFwd ((compileC e).length + 1)] ++
                      (compileC e ++
                        ([.jumpFwd (compileC t).length] ++
                          compileC t))))) := by
              simpa [compileC, List.append_assoc] using hseg
            have hsegA : Seg code pc
                ((compile a).map CInstr.base) :=
              hseg'.append_left ((compile a).map CInstr.base) (ys := (compile b).map CInstr.base ++ ([.jumpIfLtFwd ((compileC e).length + 1)] ++ (compileC e ++ ([.jumpFwd (compileC t).length] ++ compileC t))))
            have hsegRest : Seg code
                (pc + (compile a).length)
                ((compile b).map CInstr.base ++
                  ([.jumpIfLtFwd ((compileC e).length + 1)] ++
                    (compileC e ++
                      ([.jumpFwd (compileC t).length] ++
                        compileC t)))) := by
              have := hseg'.append_right ((compile b).map CInstr.base ++ ([.jumpIfLtFwd ((compileC e).length + 1)] ++ (compileC e ++ ([.jumpFwd (compileC t).length] ++ compileC t))))
              simpa using this
            have hsegB : Seg code
                (pc + (compile a).length)
                ((compile b).map CInstr.base) := by
              have := hsegRest.append_left ((compile b).map CInstr.base)
              simpa using this
            have hsegRest2 : Seg code
                (pc + (compile a).length +
                  (compile b).length)
                ([.jumpIfLtFwd ((compileC e).length + 1)] ++
                  (compileC e ++
                    ([.jumpFwd (compileC t).length] ++
                      compileC t))) := by
              have := hsegRest.append_right ([.jumpIfLtFwd ((compileC e).length + 1)] ++ (compileC e ++ ([.jumpFwd (compileC t).length] ++ compileC t)))
              simpa using this
            have hsegJ : Seg code
                (pc + (compile a).length +
                  (compile b).length)
                [.jumpIfLtFwd ((compileC e).length + 1)] := by
              have := hsegRest2.append_left ([.jumpIfLtFwd ((compileC e).length + 1)])
              simpa using this
            have hsegRest3 : Seg code
                (pc + (compile a).length +
                  (compile b).length + 1)
                (compileC e ++
                  ([.jumpFwd (compileC t).length] ++
                    compileC t)) := by
              have := hsegRest2.append_right (compileC e ++ ([.jumpFwd (compileC t).length] ++ compileC t))
              simpa using this
            have hsegE : Seg code
                (pc + (compile a).length +
                  (compile b).length + 1)
                (compileC e) := by
              have := hsegRest3.append_left (compileC e)
              simpa using this
            have hsegRest4 : Seg code
                (pc + (compile a).length +
                  (compile b).length + 1 +
                  (compileC e).length)
                ([.jumpFwd (compileC t).length] ++
                  compileC t) := by
              have := hsegRest3.append_right ([.jumpFwd (compileC t).length] ++ compileC t)
              simpa using this
            have hsegJF : Seg code
                (pc + (compile a).length +
                  (compile b).length + 1 +
                  (compileC e).length)
                [.jumpFwd (compileC t).length] := by
              have := hsegRest4.append_left ([.jumpFwd (compileC t).length])
              simpa using this
            have hsegT : Seg code
                (pc + (compile a).length +
                  (compile b).length + 1 +
                  (compileC e).length + 1)
                (compileC t) := by
              have := hsegRest4.append_right (compileC t)
              simpa using this
            have hlen : (compileC (.ifLt a b t e)).length =
                (compile a).length + (compile b).length +
                  1 + (compileC e).length + 1 +
                  (compileC t).length := by
              simp [compileC]
              omega
            have hstepsAB : CSteps (compileFuncs funcs)
                ⟨code, pc, env, stack, frames⟩
                ⟨code, pc + (compile a).length +
                    (compile b).length, env,
                  sEval env b :: sEval env a :: stack,
                  frames⟩ :=
              CSteps.trans
                (steps_compile_base (funcs := compileFuncs funcs) a code pc env stack
                  frames hsegA)
                (steps_compile_base (funcs := compileFuncs funcs) b code
                  (pc + (compile a).length) env
                  (sEval env a :: stack) frames hsegB)
            by_cases hcond : sEval env a < sEval env b
            · have heval : cEval fuel funcs env t =
                  some v := by
                simpa [cEval, hcond] using h
              have hjump : cStep (compileFuncs funcs)
                  ⟨code, pc + (compile a).length +
                      (compile b).length, env,
                    sEval env b :: sEval env a :: stack,
                    frames⟩ =
                  some ⟨code, pc + (compile a).length +
                      (compile b).length + 1 +
                      (compileC e).length + 1, env, stack,
                    frames⟩ := by
                simp [cStep, hsegJ.head, hcond]
                omega
              refine CSteps.trans hstepsAB
                (CSteps.trans (CSteps.one hjump) ?_)
              have := ihEval funcs env t v heval code
                (pc + (compile a).length +
                  (compile b).length + 1 +
                  (compileC e).length + 1)
                stack frames hsegT
              have hpc : pc + (compile a).length +
                    (compile b).length + 1 +
                    (compileC e).length + 1 +
                    (compileC t).length =
                  pc + (compileC (.ifLt a b t e)).length := by
                rw [hlen]; omega
              rw [hpc] at this
              exact this
            · have heval : cEval fuel funcs env e =
                  some v := by
                simpa [cEval, hcond] using h
              have hjump : cStep (compileFuncs funcs)
                  ⟨code, pc + (compile a).length +
                      (compile b).length, env,
                    sEval env b :: sEval env a :: stack,
                    frames⟩ =
                  some ⟨code, pc + (compile a).length +
                      (compile b).length + 1, env, stack,
                    frames⟩ := by
                simp [cStep, hsegJ.head, hcond]
              have hjumpF : cStep (compileFuncs funcs)
                  ⟨code, pc + (compile a).length +
                      (compile b).length + 1 +
                      (compileC e).length, env,
                    v :: stack, frames⟩ =
                  some ⟨code, pc + (compile a).length +
                      (compile b).length + 1 +
                      (compileC e).length + 1 +
                      (compileC t).length, env,
                    v :: stack, frames⟩ := by
                simp [cStep, hsegJF.head]
              have hsteps := CSteps.trans hstepsAB
                (CSteps.trans (CSteps.one hjump)
                  (CSteps.trans
                    (ihEval funcs env e v heval code
                      (pc + (compile a).length +
                        (compile b).length + 1)
                      stack frames hsegE)
                    (CSteps.one hjumpF)))
              have hpc : pc + (compile a).length +
                    (compile b).length + 1 +
                    (compileC e).length + 1 +
                    (compileC t).length =
                  pc + (compileC (.ifLt a b t e)).length := by
                rw [hlen]; omega
              rw [hpc] at hsteps
              simpa using hsteps
        | whileLt a b body =>
            have heval : cWhile fuel funcs env a b body 0 =
                some v := by
              simpa [cEval] using h
            rw [compileC_whileLt] at hseg ⊢
            have hsegPush : Seg code pc
                [.base (.push 0)] := hseg.append_left ([.base (.push 0)])
            have hsegWhile : Seg code (pc + 1)
                (whileSegC a b (compileC body)) := by
              have := hseg.append_right (whileSegC a b (compileC body))
              simpa using this
            have hpush : cStep (compileFuncs funcs)
                ⟨code, pc, env, stack, frames⟩ =
                some ⟨code, pc + 1, env, 0 :: stack,
                  frames⟩ := by
              simp [cStep, hsegPush.head, execInstr]
            refine CSteps.trans (CSteps.one hpush) ?_
            have := ihWhile funcs env a b body 0 v heval
              code (pc + 1) stack frames hsegWhile
            have hlen : ([CInstr.base (.push 0)] ++
                  whileSegC a b (compileC body)).length =
                1 + (whileSegC a b (compileC body)).length := by
              simp [Nat.add_comm]
            rw [hlen]
            have hpc : pc + 1 +
                  (whileSegC a b (compileC body)).length =
                pc + (1 +
                  (whileSegC a b (compileC body)).length) := by
              omega
            rw [hpc] at this
            exact this
        | call f arg =>
            have hseg' : Seg code pc
                ((compile arg).map CInstr.base ++
                  [.call f]) := hseg
            have hsegArg : Seg code pc
                ((compile arg).map CInstr.base) :=
              hseg'.append_left ((compile arg).map CInstr.base)
            have hsegCall : Seg code
                (pc + (compile arg).length)
                [.call f] := by
              have := hseg'.append_right ([.call f])
              simpa using this
            simp only [cEval] at h
            cases hbody : funcs[f]? with
            | none => simp [hbody] at h
            | some body =>
                simp only [hbody] at h
                have hcall : cStep (compileFuncs funcs)
                    ⟨code, pc + (compile arg).length, env,
                      sEval env arg :: stack, frames⟩ =
                    some ⟨compileC body ++ [.ret], 0,
                      [sEval env arg], stack,
                      ⟨code, pc + (compile arg).length + 1,
                        env⟩ :: frames⟩ := by
                  simp [cStep, hsegCall.head,
                    compileFuncs_get hbody]
                have hret : cStep (compileFuncs funcs)
                    ⟨compileC body ++ [.ret],
                      (compileC body).length, [sEval env arg],
                      v :: stack,
                      ⟨code, pc + (compile arg).length + 1,
                        env⟩ :: frames⟩ =
                    some ⟨code,
                      pc + (compile arg).length + 1, env,
                      v :: stack, frames⟩ := by
                  have hsegRet : Seg
                      (compileC body ++ [.ret])
                      (compileC body).length [.ret] := by
                    have := (Seg.self
                      (compileC body ++ [.ret])).append_right ([.ret])
                    simpa using this
                  simp [cStep, hsegRet.head]
                have hlen : (compileC (.call f arg)).length =
                    (compile arg).length + 1 := by
                  simp [compileC]
                rw [hlen]
                refine CSteps.trans
                  (steps_compile_base (funcs := compileFuncs funcs) arg code pc env stack
                    frames hsegArg)
                  (CSteps.trans (CSteps.one hcall)
                    (CSteps.trans ?_ (CSteps.one hret)))
                have hsegBody : Seg
                    (compileC body ++ [.ret]) 0
                    (compileC body) := by
                  have := (Seg.self
                    (compileC body ++ [.ret])).append_left (compileC body)
                  simpa using this
                have := ihEval funcs [sEval env arg] body v
                  h (compileC body ++ [.ret]) 0 stack
                  (⟨code, pc + (compile arg).length + 1,
                    env⟩ :: frames) hsegBody
                simpa using this
        | addC x y =>
            have hseg' : Seg code pc
                (compileC x ++ (compileC y ++
                  [.base .add])) := by
              simpa [compileC, List.append_assoc] using hseg
            have hsegX : Seg code pc (compileC x) :=
              hseg'.append_left (compileC x) (ys := compileC y ++ [.base .add])
            have hsegRest : Seg code
                (pc + (compileC x).length)
                (compileC y ++ [.base .add]) :=
              hseg'.append_right (compileC y ++ [.base .add])
            have hsegY : Seg code (pc + (compileC x).length)
                (compileC y) := hsegRest.append_left (compileC y)
            have hsegOp : Seg code
                (pc + (compileC x).length +
                  (compileC y).length)
                [.base .add] := by
              have := hsegRest.append_right ([.base .add])
              simpa using this
            simp only [cEval] at h
            cases hx : cEval fuel funcs env x with
            | none => simp [hx] at h
            | some vx =>
                cases hy : cEval fuel funcs env y with
                | none => simp [hx, hy] at h
                | some vy =>
                    simp only [hx, hy] at h
                    injection h with h
                    subst h
                    have hop : cStep (compileFuncs funcs)
                        ⟨code, pc + (compileC x).length +
                            (compileC y).length, env,
                          vy :: vx :: stack, frames⟩ =
                        some ⟨code, pc + (compileC x).length +
                            (compileC y).length + 1, env,
                          (vx + vy) :: stack, frames⟩ := by
                      simp [cStep, hsegOp.head, execInstr]
                    have hlen :
                        (compileC (.addC x y)).length =
                        (compileC x).length +
                          (compileC y).length + 1 := by
                      simp [compileC]
                      omega
                    rw [hlen]
                    have hpc : pc + ((compileC x).length +
                          (compileC y).length + 1) =
                        pc + (compileC x).length +
                          (compileC y).length + 1 := by omega
                    rw [hpc]
                    exact CSteps.trans
                      (ihEval funcs env x vx hx code pc stack
                        frames hsegX)
                      (CSteps.trans
                        (ihEval funcs env y vy hy code
                          (pc + (compileC x).length)
                          (vx :: stack) frames hsegY)
                        (CSteps.one hop))
        | mulC x y =>
            have hseg' : Seg code pc
                (compileC x ++ (compileC y ++
                  [.base .mul])) := by
              simpa [compileC, List.append_assoc] using hseg
            have hsegX : Seg code pc (compileC x) :=
              hseg'.append_left (compileC x) (ys := compileC y ++ [.base .mul])
            have hsegRest : Seg code
                (pc + (compileC x).length)
                (compileC y ++ [.base .mul]) :=
              hseg'.append_right (compileC y ++ [.base .mul])
            have hsegY : Seg code (pc + (compileC x).length)
                (compileC y) := hsegRest.append_left (compileC y)
            have hsegOp : Seg code
                (pc + (compileC x).length +
                  (compileC y).length)
                [.base .mul] := by
              have := hsegRest.append_right ([.base .mul])
              simpa using this
            simp only [cEval] at h
            cases hx : cEval fuel funcs env x with
            | none => simp [hx] at h
            | some vx =>
                cases hy : cEval fuel funcs env y with
                | none => simp [hx, hy] at h
                | some vy =>
                    simp only [hx, hy] at h
                    injection h with h
                    subst h
                    have hop : cStep (compileFuncs funcs)
                        ⟨code, pc + (compileC x).length +
                            (compileC y).length, env,
                          vy :: vx :: stack, frames⟩ =
                        some ⟨code, pc + (compileC x).length +
                            (compileC y).length + 1, env,
                          (vx * vy) :: stack, frames⟩ := by
                      simp [cStep, hsegOp.head, execInstr]
                    have hlen :
                        (compileC (.mulC x y)).length =
                        (compileC x).length +
                          (compileC y).length + 1 := by
                      simp [compileC]
                      omega
                    rw [hlen]
                    have hpc : pc + ((compileC x).length +
                          (compileC y).length + 1) =
                        pc + (compileC x).length +
                          (compileC y).length + 1 := by omega
                    rw [hpc]
                    exact CSteps.trans
                      (ihEval funcs env x vx hx code pc stack
                        frames hsegX)
                      (CSteps.trans
                        (ihEval funcs env y vy hy code
                          (pc + (compileC x).length)
                          (vx :: stack) frames hsegY)
                        (CSteps.one hop))
      · intro funcs env a b body acc v h code pc stack
          frames hseg
        have hseg' : Seg code pc
            ([.base .bind] ++
              ((compile a).map CInstr.base ++
                ((compile b).map CInstr.base ++
                  ([.jumpIfLtFwd 1,
                      .jumpFwd ((compileC body).length + 2)] ++
                    (compileC body ++
                      [.base .unbind,
                .jumpBack ((compile a).length +
                  (compile b).length +
                  (compileC body).length + 4),
                .popEnv]))))) := by
          simpa [whileSegC, List.append_assoc] using hseg
        have hsegBind : Seg code pc [.base .bind] :=
          hseg'.append_left ([.base .bind])
        have hsegRest : Seg code (pc + 1)
            ((compile a).map CInstr.base ++
              ((compile b).map CInstr.base ++
                ([.jumpIfLtFwd 1,
                    .jumpFwd ((compileC body).length + 2)] ++
                  (compileC body ++
                    [.base .unbind,
                .jumpBack ((compile a).length +
                  (compile b).length +
                  (compileC body).length + 4),
                .popEnv])))) := by
          have := hseg'.append_right (xs := [.base .bind]) ((compile a).map CInstr.base ++ ((compile b).map CInstr.base ++ ([.jumpIfLtFwd 1, .jumpFwd ((compileC body).length + 2)] ++ (compileC body ++ [.base .unbind, .jumpBack ((compile a).length + (compile b).length + (compileC body).length + 4), .popEnv]))))
          simpa using this
        have hsegA : Seg code (pc + 1)
            ((compile a).map CInstr.base) := by
          have := hsegRest.append_left (ys := (compile b).map CInstr.base ++ ([.jumpIfLtFwd 1, .jumpFwd ((compileC body).length + 2)] ++ (compileC body ++ [.base .unbind, .jumpBack ((compile a).length + (compile b).length + (compileC body).length + 4), .popEnv]))) ((compile a).map CInstr.base)
          simpa using this
        have hsegRest2 : Seg code
            (pc + 1 + (compile a).length)
            ((compile b).map CInstr.base ++
              ([.jumpIfLtFwd 1,
                  .jumpFwd ((compileC body).length + 2)] ++
                (compileC body ++
                  [.base .unbind,
                .jumpBack ((compile a).length +
                  (compile b).length +
                  (compileC body).length + 4),
                .popEnv]))) := by
          have := hsegRest.append_right (xs := (compile a).map CInstr.base) ((compile b).map CInstr.base ++ ([.jumpIfLtFwd 1, .jumpFwd ((compileC body).length + 2)] ++ (compileC body ++ [.base .unbind, .jumpBack ((compile a).length + (compile b).length + (compileC body).length + 4), .popEnv])))
          simpa using this
        have hsegB : Seg code
            (pc + 1 + (compile a).length)
            ((compile b).map CInstr.base) := by
          have := hsegRest2.append_left (ys := [.jumpIfLtFwd 1, .jumpFwd ((compileC body).length + 2)] ++ (compileC body ++ [.base .unbind, .jumpBack ((compile a).length + (compile b).length + (compileC body).length + 4), .popEnv])) ((compile b).map CInstr.base)
          simpa using this
        have hsegRest3 : Seg code
            (pc + 1 + (compile a).length +
              (compile b).length)
            ([.jumpIfLtFwd 1,
                .jumpFwd ((compileC body).length + 2)] ++
              (compileC body ++
                [.base .unbind,
                .jumpBack ((compile a).length +
                  (compile b).length +
                  (compileC body).length + 4),
                .popEnv])) := by
          have := hsegRest2.append_right (xs := (compile b).map CInstr.base) ([.jumpIfLtFwd 1, .jumpFwd ((compileC body).length + 2)] ++ (compileC body ++ [.base .unbind, .jumpBack ((compile a).length + (compile b).length + (compileC body).length + 4), .popEnv]))
          simpa using this
        have hsegJ : Seg code
            (pc + 1 + (compile a).length +
              (compile b).length)
            [.jumpIfLtFwd 1,
              .jumpFwd ((compileC body).length + 2)] := by
          have := hsegRest3.append_left ([.jumpIfLtFwd 1, .jumpFwd ((compileC body).length + 2)])
          simpa using this
        have hsegRest4 : Seg code
            (pc + 1 + (compile a).length +
              (compile b).length + 2)
            (compileC body ++
              [.base .unbind,
                .jumpBack ((compile a).length +
                  (compile b).length +
                  (compileC body).length + 4),
                .popEnv]) := by
          have := hsegRest3.append_right (xs := [.jumpIfLtFwd 1, .jumpFwd ((compileC body).length + 2)]) (compileC body ++ [.base .unbind, .jumpBack ((compile a).length + (compile b).length + (compileC body).length + 4), .popEnv])
          simpa using this
        have hsegBody : Seg code
            (pc + 1 + (compile a).length +
              (compile b).length + 2)
            (compileC body) := by
          have := hsegRest4.append_left (compileC body)
          simpa using this
        have hsegTail : Seg code
            (pc + 1 + (compile a).length +
              (compile b).length + 2 +
              (compileC body).length)
            [.base .unbind,
              .jumpBack ((compile a).length +
                (compile b).length +
                (compileC body).length + 4),
              .popEnv] := by
          have := hsegRest4.append_right ([.base .unbind, .jumpBack ((compile a).length + (compile b).length + (compileC body).length + 4), .popEnv])
          simpa using this
        have hlen : (whileSegC a b (compileC body)).length =
            1 + (compile a).length + (compile b).length +
              2 + (compileC body).length + 3 := by
          simp [whileSegC]
          omega
        have hbind : cStep (compileFuncs funcs)
            ⟨code, pc, env, acc :: stack, frames⟩ =
            some ⟨code, pc + 1, acc :: env, stack,
              frames⟩ := by
          simp [cStep, hsegBind.head, execInstr]
        have hstepsAB : CSteps (compileFuncs funcs)
            ⟨code, pc + 1, acc :: env, stack, frames⟩
            ⟨code, pc + 1 + (compile a).length +
                (compile b).length, acc :: env,
              sEval (acc :: env) b ::
                sEval (acc :: env) a :: stack, frames⟩ :=
          CSteps.trans
            (steps_compile_base (funcs := compileFuncs funcs) a code (pc + 1)
              (acc :: env) stack frames hsegA)
            (steps_compile_base (funcs := compileFuncs funcs) b code
              (pc + 1 + (compile a).length) (acc :: env)
              (sEval (acc :: env) a :: stack) frames hsegB)
        by_cases hcond :
            sEval (acc :: env) a < sEval (acc :: env) b
        · have hbody : ∃ v₁,
                cEval fuel funcs (acc :: env) body =
                  some v₁ ∧
                cWhile fuel funcs env a b body v₁ =
                  some v := by
            simp only [cWhile, hcond, ite_true] at h
            cases hEval :
                cEval fuel funcs (acc :: env) body with
            | none => simp [hEval] at h
            | some v₁ =>
                exact ⟨v₁, rfl, by
                  simpa [hEval] using h⟩
          obtain ⟨v₁, hEval, hWhile⟩ := hbody
          have hjump : cStep (compileFuncs funcs)
              ⟨code, pc + 1 + (compile a).length +
                  (compile b).length, acc :: env,
                sEval (acc :: env) b ::
                  sEval (acc :: env) a :: stack, frames⟩ =
              some ⟨code, pc + 1 + (compile a).length +
                  (compile b).length + 2, acc :: env,
                stack, frames⟩ := by
            have hhead : code[pc + 1 + (compile a).length +
                  (compile b).length]? =
                some (.jumpIfLtFwd 1) := hsegJ.head
            simp [cStep, hhead, hcond]
          have hunbind : cStep (compileFuncs funcs)
              ⟨code, pc + 1 + (compile a).length +
                  (compile b).length + 2 +
                  (compileC body).length, acc :: env,
                v₁ :: stack, frames⟩ =
              some ⟨code, pc + 1 + (compile a).length +
                  (compile b).length + 2 +
                  (compileC body).length + 1, env,
                v₁ :: stack, frames⟩ := by
            have hsegU : Seg code
                (pc + 1 + (compile a).length +
                  (compile b).length + 2 +
                  (compileC body).length)
                [.base .unbind] := hsegTail.append_left ([.base .unbind])
            simp [cStep, hsegU.head, execInstr]
          have hback : cStep (compileFuncs funcs)
              ⟨code, pc + 1 + (compile a).length +
                  (compile b).length + 2 +
                  (compileC body).length + 1, env,
                v₁ :: stack, frames⟩ =
              some ⟨code, pc, env, v₁ :: stack, frames⟩ := by
            have hsegBack : Seg code
                (pc + 1 + (compile a).length +
                  (compile b).length + 2 +
                  (compileC body).length + 1)
                [.jumpBack ((compile a).length +
                  (compile b).length +
                  (compileC body).length + 4)] := by
              have := hsegTail.tail
              have := this.append_left ([.jumpBack ((compile a).length + (compile b).length + (compileC body).length + 4)])
              simpa using this
            simp [cStep, hsegBack.head]
            omega
          exact CSteps.trans (CSteps.one hbind)
            (CSteps.trans hstepsAB
              (CSteps.trans (CSteps.one hjump)
                (CSteps.trans
                  (ihEval funcs (acc :: env) body v₁ hEval
                    code (pc + 1 + (compile a).length +
                      (compile b).length + 2)
                    stack frames hsegBody)
                  (CSteps.trans (CSteps.one hunbind)
                    (CSteps.trans (CSteps.one hback)
                      (ihWhile funcs env a b body v₁ v
                        hWhile code pc stack frames
                        hseg))))))
        · have hv : v = acc := by
            simp only [cWhile, hcond, ite_false] at h
            injection h with h
            exact h.symm
          rw [hv]
          have hjump : cStep (compileFuncs funcs)
              ⟨code, pc + 1 + (compile a).length +
                  (compile b).length, acc :: env,
                sEval (acc :: env) b ::
                  sEval (acc :: env) a :: stack, frames⟩ =
              some ⟨code, pc + 1 + (compile a).length +
                  (compile b).length + 1, acc :: env,
                stack, frames⟩ := by
            have hhead : code[pc + 1 + (compile a).length +
                  (compile b).length]? =
                some (.jumpIfLtFwd 1) := hsegJ.head
            simp [cStep, hhead, hcond]
          have hjumpF : cStep (compileFuncs funcs)
              ⟨code, pc + 1 + (compile a).length +
                  (compile b).length + 1, acc :: env,
                stack, frames⟩ =
              some ⟨code, pc + 1 + (compile a).length +
                  (compile b).length + 2 +
                  (compileC body).length + 2, acc :: env,
                stack, frames⟩ := by
            have hsegJF : Seg code
                (pc + 1 + (compile a).length +
                  (compile b).length + 1)
                [.jumpFwd ((compileC body).length + 2)] := by
              have := hsegJ.tail
              simpa using this
            simp [cStep, hsegJF.head]
            omega
          have hpop : cStep (compileFuncs funcs)
              ⟨code, pc + 1 + (compile a).length +
                  (compile b).length + 2 +
                  (compileC body).length + 2, acc :: env,
                stack, frames⟩ =
              some ⟨code,
                pc + (whileSegC a b (compileC body)).length,
                env, acc :: stack, frames⟩ := by
            have hsegPop : Seg code
                (pc + 1 + (compile a).length +
                  (compile b).length + 2 +
                  (compileC body).length + 2)
                [.popEnv] := by
              have := hsegTail.tail.tail
              simpa using this
            simp [cStep, hsegPop.head, hlen]
            omega
          exact CSteps.trans (CSteps.one hbind)
            (CSteps.trans hstepsAB
              (CSteps.trans (CSteps.one hjump)
                (CSteps.trans (CSteps.one hjumpF)
                  (CSteps.one hpop))))

/-- Backend control-flow/call preservation: compiled
    code placed anywhere steps to just past itself with
    the source value pushed and environment/frames
    restored, whenever the source evaluates. -/
theorem compileC_preserves {fuel : Nat}
    {funcs : List CExpr} {env : List Int} {e : CExpr}
    {v : Int} (h : cEval fuel funcs env e = some v)
    (code : List CInstr) (pc : Nat) (stack : List Int)
    (frames : List Frame)
    (hseg : Seg code pc (compileC e)) :
    CSteps (compileFuncs funcs)
      ⟨code, pc, env, stack, frames⟩
      ⟨code, pc + (compileC e).length, env, v :: stack,
        frames⟩ :=
  (compileC_preserves_aux fuel).1 funcs env e v h code
    pc stack frames hseg

/-- Whole-program form: the compiled program steps to
    a halted state (no further step) holding exactly
    the source value. -/
theorem compileC_program_halts {fuel : Nat}
    {funcs : List CExpr} {env : List Int} {e : CExpr}
    {v : Int} (h : cEval fuel funcs env e = some v) :
    CSteps (compileFuncs funcs)
      ⟨compileC e, 0, env, [], []⟩
      ⟨compileC e, (compileC e).length, env, [v], []⟩ ∧
    cStep (compileFuncs funcs)
      ⟨compileC e, (compileC e).length, env, [v], []⟩ =
      none := by
  constructor
  · have := compileC_preserves h (compileC e) 0 [] []
      (Seg.self _)
    simpa using this
  · simp [cStep]

-- Recursive factorial through the call layer and
-- accumulator loop, source and machine agreeing via
-- `compileC_program_halts`.
def factFuncs : List CExpr :=
  [.ifLt (.var 0) (.lit 2) (.base (.lit 1))
    (.mulC (.base (.var 0))
      (.call 0 (.sub (.var 0) (.lit 1))))]

example :
    cEval 100 factFuncs [] (.call 0 (.lit 5)) =
      some 120 := by decide

example :
    CSteps (compileFuncs factFuncs)
      ⟨compileC (.call 0 (.lit 5)), 0, [], [], []⟩
      ⟨compileC (.call 0 (.lit 5)),
        (compileC (.call 0 (.lit 5))).length, [], [120],
        []⟩ :=
  (compileC_program_halts (fuel := 100) (by decide)).1

-- Accumulator loop: count 0,1,2,3,4,5 while acc < 5.
example :
    cEval 100 [] []
      (.whileLt (.var 0) (.lit 5)
        (.base (.add (.var 0) (.lit 1)))) = some 5 := by
  decide

example :
    cEval 20 [] []
      (.ifLt (.lit 2) (.lit 3) (.base (.lit 10))
        (.base (.lit 20))) = some 10 := by decide


/- ── Fuel monotonicity and halt determinism ─────────────

   Two ∀-properties the preservation theorem above
   silently relies on, now mechanized.  (1) Fuel
   adequacy: a source program that evaluates within
   `fuel` evaluates to the same value within any
   larger budget, so `compileC_preserves` is not an
   artefact of one exact fuel count -- loops and
   recursive calls included.  (2) Halt determinism:
   the machine is a function (`cStep`), so two runs
   from one state that both halt halt in the same
   state; the compiled program's result is unique,
   not merely existent.  Together: evaluating at any
   sufficient fuel and running the compiled segment
   determine one value.  Sources: the fuel/adequacy
   discipline of Leroy, CACM 52(7), 2009, and the
   determinism of a functional small-step semantics
   (Pierce, *Types and Programming Languages*, 2002,
   ch. 3); the statements and proofs are this
   project's own.  Honest scope unchanged: the
   modelled fragment only, not a verified compiler. -/

theorem cEval_fuel_mono_aux : ∀ fuel : Nat,
    (∀ (k : Nat) (funcs : List CExpr) (env : List Int)
        (e : CExpr) (v : Int),
      cEval fuel funcs env e = some v →
      cEval (fuel + k) funcs env e = some v) ∧
    (∀ (k : Nat) (funcs : List CExpr) (env : List Int)
        (a b : SExpr) (body : CExpr) (acc v : Int),
      cWhile fuel funcs env a b body acc = some v →
      cWhile (fuel + k) funcs env a b body acc =
        some v) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro k funcs env e v h
        cases e <;> simp [cEval] at h
      · intro k funcs env a b body acc v h
        simp [cWhile] at h
  | succ fuel ih =>
      obtain ⟨ihEval, ihWhile⟩ := ih
      constructor
      · intro k funcs env e v h
        have harith : fuel + 1 + k = (fuel + k) + 1 := by
          omega
        rw [harith]
        cases e with
        | base e =>
            simp only [cEval] at h ⊢
            exact h
        | ifLt a b t e =>
            simp only [cEval] at h ⊢
            by_cases hlt : sEval env a < sEval env b
            · rw [if_pos hlt] at h ⊢
              exact ihEval k funcs env t v h
            · rw [if_neg hlt] at h ⊢
              exact ihEval k funcs env e v h
        | whileLt a b body =>
            simp only [cEval] at h ⊢
            exact ihWhile k funcs env a b body 0 v h
        | call f arg =>
            simp only [cEval] at h ⊢
            cases hbody : funcs[f]? with
            | none => simp [hbody] at h
            | some body =>
                simp only [hbody] at h ⊢
                exact ihEval k funcs [sEval env arg] body
                  v h
        | addC x y =>
            simp only [cEval] at h ⊢
            cases hx : cEval fuel funcs env x with
            | none => simp [hx] at h
            | some vx =>
                cases hy : cEval fuel funcs env y with
                | none => simp [hx, hy] at h
                | some vy =>
                    simp only [hx, hy] at h
                    have hx' := ihEval k funcs env x vx hx
                    have hy' := ihEval k funcs env y vy hy
                    simp only [hx', hy']
                    exact h
        | mulC x y =>
            simp only [cEval] at h ⊢
            cases hx : cEval fuel funcs env x with
            | none => simp [hx] at h
            | some vx =>
                cases hy : cEval fuel funcs env y with
                | none => simp [hx, hy] at h
                | some vy =>
                    simp only [hx, hy] at h
                    have hx' := ihEval k funcs env x vx hx
                    have hy' := ihEval k funcs env y vy hy
                    simp only [hx', hy']
                    exact h
      · intro k funcs env a b body acc v h
        have harith : fuel + 1 + k = (fuel + k) + 1 := by
          omega
        rw [harith]
        simp only [cWhile] at h ⊢
        by_cases hlt :
            sEval (acc :: env) a < sEval (acc :: env) b
        · rw [if_pos hlt] at h ⊢
          cases hbody : cEval fuel funcs (acc :: env)
              body with
          | none => simp [hbody] at h
          | some w =>
              simp only [hbody] at h
              have hbody' := ihEval k funcs (acc :: env)
                body w hbody
              simp only [hbody']
              exact ihWhile k funcs env a b body w v h
        · rw [if_neg hlt] at h ⊢
          exact h

/-- Fuel monotonicity for source evaluation: any
    larger budget gives the same value. -/
theorem cEval_fuel_mono {fuel : Nat} (k : Nat)
    {funcs : List CExpr} {env : List Int} {e : CExpr}
    {v : Int} (h : cEval fuel funcs env e = some v) :
    cEval (fuel + k) funcs env e = some v :=
  (cEval_fuel_mono_aux fuel).1 k funcs env e v h

/-- Fuel monotonicity for the loop evaluator. -/
theorem cWhile_fuel_mono {fuel : Nat} (k : Nat)
    {funcs : List CExpr} {env : List Int} {a b : SExpr}
    {body : CExpr} {acc v : Int}
    (h : cWhile fuel funcs env a b body acc = some v) :
    cWhile (fuel + k) funcs env a b body acc = some v :=
  (cEval_fuel_mono_aux fuel).2 k funcs env a b body acc
    v h

/-- Halt determinism: two runs from one state that
    both halt (no further step) end in the same
    state. -/
theorem CSteps_halt_deterministic
    {funcs : List (List CInstr)} {st a b : CState}
    (ha : CSteps funcs st a) (hb : CSteps funcs st b)
    (hhalt_a : cStep funcs a = none)
    (hhalt_b : cStep funcs b = none) : a = b := by
  induction ha generalizing b with
  | refl st =>
      cases hb with
      | refl => rfl
      | step hstep _ =>
          rw [hhalt_a] at hstep
          exact absurd hstep (by simp)
  | step hstep _ ih =>
      cases hb with
      | refl =>
          rw [hhalt_b] at hstep
          exact absurd hstep (by simp)
      | step hstep' hrest =>
          have hEq := Option.some.inj
            (hstep.symm.trans hstep')
          subst hEq
          exact ih hrest hhalt_a hhalt_b

/-- The compiled whole program's halted result is
    unique: any run from the entry state that halts
    ends holding exactly the source value, at any
    sufficient fuel. -/
theorem compileC_result_unique {fuel : Nat}
    {funcs : List CExpr} {env : List Int} {e : CExpr}
    {v : Int} (h : cEval fuel funcs env e = some v)
    {endState : CState}
    (hrun : CSteps (compileFuncs funcs)
      ⟨compileC e, 0, env, [], []⟩ endState)
    (hhalt : cStep (compileFuncs funcs) endState =
      none) :
    endState = ⟨compileC e, (compileC e).length, env,
      [v], []⟩ := by
  obtain ⟨hsteps, hnone⟩ := compileC_program_halts h
  exact CSteps_halt_deterministic hrun hsteps hhalt
    hnone

-- Factorial at a larger fuel budget, same value, and
-- the compiled run's result is the unique halt.
example :
    cEval (100 + 500) factFuncs [] (.call 0 (.lit 5)) =
      some 120 :=
  cEval_fuel_mono 500 (by decide)

/- ── Aggregates: pair construct/project ──────────────

   The first aggregate slice of the backend fragment
   above, which excluded aggregates.  A pair value is
   laid out flat on the value stack as two adjacent
   slots (second component on top, the order
   left-to-right construction leaves), so construction
   is the concatenation of the component segments and
   projection/swap are short stack shuffles over the
   existing instructions (`drop`, `bind`/`popEnv`
   through an environment slot, `load`/`unbind`) -- no
   new machine instruction, and the proof composes
   `compileC_preserves` for the integer leaves, so
   components may themselves be branches, loops and
   recursive calls, and projections may feed further
   construction.  Proved for every aggregate
   expression, function table, environment, stack,
   frame stack and code placement: if the source
   evaluates to `v` within its fuel, the compiled
   segment steps to just past itself with exactly
   `slotsOf v` pushed and environment/frames restored
   (`compileA_preserves`); whole programs halt holding
   those slots (`compileA_program_halts`), and the
   projection/swap beta laws hold at source level.
   Honest scope: flat pairs of mathematical integers
   only -- no nested pairs (a pair component must
   evaluate to an integer), no heap aggregates,
   records, arrays, closures or FFI, and the C++
   emitter's aggregate lowering is outside; this is
   not a verified compiler.  Sources: Leroy, "Formal
   Verification of a Realistic Compiler", CACM 52(7),
   2009 (simulation/preservation discipline); Appel,
   *Modern Compiler Implementation*, 1998 (aggregate
   layout on the stack / in frames).  The model and
   proofs are this project's own. -/

/-- Aggregate values: an integer, or a flat pair of
    integers. -/
inductive AVal where
  | int (n : Int)
  | pair (x y : Int)
  deriving DecidableEq, Repr

/-- Aggregate expressions over the control-flow/call
    fragment: an integer leaf, pair construction from
    integer-valued components, and the projections and
    swap of a pair-valued expression. -/
inductive AExpr where
  | ofC (e : CExpr)
  | mkPair (a b : AExpr)
  | fst (a : AExpr)
  | snd (a : AExpr)
  | swap (a : AExpr)
  deriving DecidableEq, Repr

/-- Source evaluation; `none` on fuel exhaustion, a
    non-integer pair component, or projecting/swapping
    a non-pair. -/
def aEval (fuel : Nat) (funcs : List CExpr)
    (env : List Int) : AExpr → Option AVal
  | .ofC e => (cEval fuel funcs env e).map .int
  | .mkPair a b =>
      match aEval fuel funcs env a,
          aEval fuel funcs env b with
      | some (.int x), some (.int y) =>
          some (.pair x y)
      | _, _ => none
  | .fst a =>
      match aEval fuel funcs env a with
      | some (.pair x _) => some (.int x)
      | _ => none
  | .snd a =>
      match aEval fuel funcs env a with
      | some (.pair _ y) => some (.int y)
      | _ => none
  | .swap a =>
      match aEval fuel funcs env a with
      | some (.pair x y) => some (.pair y x)
      | _ => none

/-- The flat stack layout of a value: one slot for an
    integer, two adjacent slots for a pair with the
    second component on top. -/
def slotsOf : AVal → List Int
  | .int n => [n]
  | .pair x y => [y, x]

/-- Compilation: construction concatenates the
    component segments; `fst` drops the top slot,
    `snd` parks the top slot in the environment while
    the first component is dropped, and `swap` parks
    both slots and reloads them in the other order. -/
def compileA : AExpr → List CInstr
  | .ofC e => compileC e
  | .mkPair a b => compileA a ++ compileA b
  | .fst a => compileA a ++ [.drop]
  | .snd a =>
      compileA a ++ [.base .bind, .drop, .popEnv]
  | .swap a =>
      compileA a ++ [.base .bind, .base .bind,
        .base (.load 1), .base (.load 0),
        .base .unbind, .base .unbind]

/-- Projection after construction, first component. -/
theorem aEval_fst_mkPair {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a b : AExpr} {x y : Int}
    (ha : aEval fuel funcs env a = some (.int x))
    (hb : aEval fuel funcs env b = some (.int y)) :
    aEval fuel funcs env (.fst (.mkPair a b)) =
      some (.int x) := by
  simp [aEval, ha, hb]

/-- Projection after construction, second component. -/
theorem aEval_snd_mkPair {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a b : AExpr} {x y : Int}
    (ha : aEval fuel funcs env a = some (.int x))
    (hb : aEval fuel funcs env b = some (.int y)) :
    aEval fuel funcs env (.snd (.mkPair a b)) =
      some (.int y) := by
  simp [aEval, ha, hb]

/-- Swap after construction exchanges the components. -/
theorem aEval_swap_mkPair {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a b : AExpr} {x y : Int}
    (ha : aEval fuel funcs env a = some (.int x))
    (hb : aEval fuel funcs env b = some (.int y)) :
    aEval fuel funcs env (.swap (.mkPair a b)) =
      some (.pair y x) := by
  simp [aEval, ha, hb]

/-- Aggregate preservation: compiled pair
    construction/projection/swap placed anywhere steps
    to just past itself with exactly the source
    value's slots pushed and environment/frames
    restored, whenever the source evaluates. -/
theorem compileA_preserves {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (a : AExpr) (v : AVal),
      aEval fuel funcs env a = some v →
      ∀ (code : List CInstr) (pc : Nat)
        (stack : List Int) (frames : List Frame),
        Seg code pc (compileA a) →
        CSteps (compileFuncs funcs)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileA a).length, env,
            slotsOf v ++ stack, frames⟩ := by
  intro a
  induction a with
  | ofC e =>
      intro v h code pc stack frames hseg
      cases hc : cEval fuel funcs env e with
      | none => simp [aEval, hc] at h
      | some n =>
          simp only [aEval, hc, Option.map_some] at h
          injection h with h
          subst h
          have hseg' : Seg code pc (compileC e) := hseg
          have := compileC_preserves hc code pc stack
            frames hseg'
          simpa [compileA, slotsOf] using this
  | mkPair a b iha ihb =>
      intro v h code pc stack frames hseg
      cases ha : aEval fuel funcs env a with
      | none => simp [aEval, ha] at h
      | some va =>
          cases va with
          | pair x y => simp [aEval, ha] at h
          | int x =>
              cases hb : aEval fuel funcs env b with
              | none => simp [aEval, ha, hb] at h
              | some vb =>
                  cases vb with
                  | pair x' y' =>
                      simp [aEval, ha, hb] at h
                  | int y =>
                      simp only [aEval, ha, hb] at h
                      injection h with h
                      subst h
                      have hsegA : Seg code pc
                          (compileA a) :=
                        hseg.append_left (compileA a)
                      have hsegB : Seg code
                          (pc + (compileA a).length)
                          (compileA b) :=
                        hseg.append_right (compileA b)
                      have hsteps := CSteps.trans
                        (iha (.int x) ha code pc stack
                          frames hsegA)
                        (ihb (.int y) hb code
                          (pc + (compileA a).length)
                          (x :: stack) frames hsegB)
                      simpa [compileA, slotsOf,
                        Nat.add_assoc] using hsteps
  | fst a ih =>
      intro v h code pc stack frames hseg
      cases ha : aEval fuel funcs env a with
      | none => simp [aEval, ha] at h
      | some va =>
          cases va with
          | int n => simp [aEval, ha] at h
          | pair x y =>
              simp only [aEval, ha] at h
              injection h with h
              subst h
              have hsegA : Seg code pc (compileA a) :=
                hseg.append_left (compileA a)
              have hsegTail : Seg code
                  (pc + (compileA a).length) [.drop] :=
                hseg.append_right [.drop]
              have hdrop : cStep (compileFuncs funcs)
                  ⟨code, pc + (compileA a).length, env,
                    y :: x :: stack, frames⟩ =
                  some ⟨code,
                    pc + (compileA a).length + 1, env,
                    x :: stack, frames⟩ := by
                simp [cStep, hsegTail.head]
              have hsteps := CSteps.trans
                (ih (.pair x y) ha code pc stack frames
                  hsegA)
                (CSteps.one hdrop)
              simpa [compileA, slotsOf, Nat.add_assoc]
                using hsteps
  | snd a ih =>
      intro v h code pc stack frames hseg
      cases ha : aEval fuel funcs env a with
      | none => simp [aEval, ha] at h
      | some va =>
          cases va with
          | int n => simp [aEval, ha] at h
          | pair x y =>
              simp only [aEval, ha] at h
              injection h with h
              subst h
              have hsegA : Seg code pc (compileA a) :=
                hseg.append_left (compileA a)
              have hsegTail : Seg code
                  (pc + (compileA a).length)
                  [.base .bind, .drop, .popEnv] :=
                hseg.append_right
                  [.base .bind, .drop, .popEnv]
              have hbind : cStep (compileFuncs funcs)
                  ⟨code, pc + (compileA a).length, env,
                    y :: x :: stack, frames⟩ =
                  some ⟨code,
                    pc + (compileA a).length + 1,
                    y :: env, x :: stack, frames⟩ := by
                simp [cStep, hsegTail.head, execInstr]
              have hdrop : cStep (compileFuncs funcs)
                  ⟨code, pc + (compileA a).length + 1,
                    y :: env, x :: stack, frames⟩ =
                  some ⟨code,
                    pc + (compileA a).length + 1 + 1,
                    y :: env, stack, frames⟩ := by
                simp [cStep, hsegTail.tail.head]
              have hpop : cStep (compileFuncs funcs)
                  ⟨code,
                    pc + (compileA a).length + 1 + 1,
                    y :: env, stack, frames⟩ =
                  some ⟨code,
                    pc + (compileA a).length + 1 + 1 + 1,
                    env, y :: stack, frames⟩ := by
                simp [cStep, hsegTail.tail.tail.head]
              have hsteps := CSteps.trans
                (ih (.pair x y) ha code pc stack frames
                  hsegA)
                (CSteps.trans (CSteps.one hbind)
                  (CSteps.trans (CSteps.one hdrop)
                    (CSteps.one hpop)))
              simpa [compileA, slotsOf, Nat.add_assoc]
                using hsteps
  | swap a ih =>
      intro v h code pc stack frames hseg
      cases ha : aEval fuel funcs env a with
      | none => simp [aEval, ha] at h
      | some va =>
          cases va with
          | int n => simp [aEval, ha] at h
          | pair x y =>
              simp only [aEval, ha] at h
              injection h with h
              subst h
              have hsegA : Seg code pc (compileA a) :=
                hseg.append_left (compileA a)
              have hsegTail : Seg code
                  (pc + (compileA a).length)
                  [.base .bind, .base .bind,
                    .base (.load 1), .base (.load 0),
                    .base .unbind, .base .unbind] :=
                hseg.append_right
                  [.base .bind, .base .bind,
                    .base (.load 1), .base (.load 0),
                    .base .unbind, .base .unbind]
              have hbind₁ : cStep (compileFuncs funcs)
                  ⟨code, pc + (compileA a).length, env,
                    y :: x :: stack, frames⟩ =
                  some ⟨code,
                    pc + (compileA a).length + 1,
                    y :: env, x :: stack, frames⟩ := by
                simp [cStep, hsegTail.head, execInstr]
              have hbind₂ : cStep (compileFuncs funcs)
                  ⟨code, pc + (compileA a).length + 1,
                    y :: env, x :: stack, frames⟩ =
                  some ⟨code,
                    pc + (compileA a).length + 1 + 1,
                    x :: y :: env, stack, frames⟩ := by
                simp [cStep, hsegTail.tail.head,
                  execInstr]
              have hload₁ : cStep (compileFuncs funcs)
                  ⟨code,
                    pc + (compileA a).length + 1 + 1,
                    x :: y :: env, stack, frames⟩ =
                  some ⟨code,
                    pc + (compileA a).length + 1 + 1 + 1,
                    x :: y :: env, y :: stack,
                    frames⟩ := by
                simp [cStep, hsegTail.tail.tail.head,
                  execInstr]
              have hload₀ : cStep (compileFuncs funcs)
                  ⟨code,
                    pc + (compileA a).length + 1 + 1 + 1,
                    x :: y :: env, y :: stack, frames⟩ =
                  some ⟨code,
                    pc + (compileA a).length + 1 + 1 +
                      1 + 1,
                    x :: y :: env, x :: y :: stack,
                    frames⟩ := by
                simp [cStep,
                  hsegTail.tail.tail.tail.head,
                  execInstr]
              have hunbind₁ :
                  cStep (compileFuncs funcs)
                    ⟨code,
                      pc + (compileA a).length + 1 + 1 +
                        1 + 1,
                      x :: y :: env, x :: y :: stack,
                      frames⟩ =
                    some ⟨code,
                      pc + (compileA a).length + 1 + 1 +
                        1 + 1 + 1,
                      y :: env, x :: y :: stack,
                      frames⟩ := by
                simp [cStep,
                  hsegTail.tail.tail.tail.tail.head,
                  execInstr]
              have hunbind₂ :
                  cStep (compileFuncs funcs)
                    ⟨code,
                      pc + (compileA a).length + 1 + 1 +
                        1 + 1 + 1,
                      y :: env, x :: y :: stack,
                      frames⟩ =
                    some ⟨code,
                      pc + (compileA a).length + 1 + 1 +
                        1 + 1 + 1 + 1,
                      env, x :: y :: stack, frames⟩ := by
                simp [cStep,
                  hsegTail.tail.tail.tail.tail.tail.head,
                  execInstr]
              have hsteps := CSteps.trans
                (ih (.pair x y) ha code pc stack frames
                  hsegA)
                (CSteps.trans (CSteps.one hbind₁)
                  (CSteps.trans (CSteps.one hbind₂)
                    (CSteps.trans (CSteps.one hload₁)
                      (CSteps.trans (CSteps.one hload₀)
                        (CSteps.trans
                          (CSteps.one hunbind₁)
                          (CSteps.one hunbind₂))))))
              simpa [compileA, slotsOf, Nat.add_assoc]
                using hsteps

/-- Whole-program form: the compiled aggregate
    program steps to a halted state holding exactly
    the source value's slots. -/
theorem compileA_program_halts {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a : AExpr} {v : AVal}
    (h : aEval fuel funcs env a = some v) :
    CSteps (compileFuncs funcs)
      ⟨compileA a, 0, env, [], []⟩
      ⟨compileA a, (compileA a).length, env,
        slotsOf v, []⟩ ∧
    cStep (compileFuncs funcs)
      ⟨compileA a, (compileA a).length, env,
        slotsOf v, []⟩ = none := by
  constructor
  · have := compileA_preserves a v h (compileA a) 0
      [] [] (Seg.self _)
    simpa using this
  · simp [cStep]

-- A pair whose components are a recursive call and an
-- accumulator loop, projected and swapped; source and
-- machine agreeing via `compileA_program_halts`.
example :
    aEval 100 factFuncs []
        (.mkPair (.ofC (.call 0 (.lit 5)))
          (.ofC (.whileLt (.var 0) (.lit 5)
            (.base (.add (.var 0) (.lit 1)))))) =
      some (.pair 120 5) := by decide

example :
    aEval 100 factFuncs []
        (.fst (.mkPair (.ofC (.call 0 (.lit 5)))
          (.ofC (.base (.lit 7))))) =
      some (.int 120) := by decide

example :
    aEval 100 [] []
        (.swap (.mkPair (.ofC (.base (.lit 3)))
          (.ofC (.base (.lit 4))))) =
      some (.pair 4 3) := by decide

example :
    CSteps (compileFuncs factFuncs)
      ⟨compileA (.snd (.mkPair
          (.ofC (.call 0 (.lit 5)))
          (.ofC (.base (.lit 7))))), 0, [], [], []⟩
      ⟨compileA (.snd (.mkPair
          (.ofC (.call 0 (.lit 5)))
          (.ofC (.base (.lit 7))))),
        (compileA (.snd (.mkPair
          (.ofC (.call 0 (.lit 5)))
          (.ofC (.base (.lit 7)))))).length, [],
        [7], []⟩ :=
  (compileA_program_halts (fuel := 100)
    (funcs := factFuncs) (env := [])
    (a := .snd (.mkPair (.ofC (.call 0 (.lit 5)))
      (.ofC (.base (.lit 7)))))
    (v := .int 7) (by decide)).1


/- ── Aggregates: nested pairs by flattening ───────────

   The flat-pair layer above excluded nesting: a pair
   component had to evaluate to an integer.  This layer
   removes that restriction by flattening -- a nested
   pair value occupies the concatenation of its
   components' stack slots (second component on top,
   recursively), so its width is the sum of the
   component widths and no heap cell or header is
   needed.  The static shape of an expression (integer
   leaf, or pair of shapes) determines every shuffle
   width at compile time: `fst` drops the right
   component's slots, `snd` parks them in the
   environment while the left slots are dropped and
   then restores them, and `swap` parks every slot,
   reloads the two components in the other order with
   contiguous `load` ranges, and unbinds.  No new
   machine instruction; the proof composes
   `compileC_preserves` for the integer leaves, so
   leaves may be branches, loops and recursive calls,
   and projections/swaps of nested pairs may feed
   further construction at any depth.  The key
   invariant is shape soundness (`nEval_shapeOf`): a
   successful evaluation's value shape is exactly the
   expression's static shape, so the compile-time
   widths always match the run-time slot counts
   (`nSlots_length`).

   Proved for every nested aggregate expression,
   function table, environment, stack, frame stack and
   code placement: if the source evaluates to `v`
   within its fuel, the compiled segment steps to just
   past itself with exactly `nSlots v` pushed and
   environment/frames restored
   (`compileN_preserves`); whole programs halt holding
   those slots (`compileN_program_halts`), and the
   projection/swap beta laws hold at source level for
   components of any shape.  Honest scope: nested
   pairs of mathematical integers only -- no heap
   aggregates, records, arrays, sums, closures or FFI,
   shapes are static (a pair's component shapes are
   fixed by the expression, as in a typed surface),
   and the C++ emitter's aggregate lowering is
   outside; this is not a verified compiler and not a
   whole-language claim.  Sources: Leroy, "Formal
   Verification of a Realistic Compiler", CACM 52(7),
   2009 (simulation/preservation discipline); Appel,
   *Modern Compiler Implementation*, 1998 (aggregate
   layout on the stack / in frames); MLton's tuple
   flattening (mlton.org: nested tuples flattened to
   concatenated component representations, selects
   becoming slot offsets).  The model and proofs are
   this project's own. -/

/-- Static shape of a nested aggregate: an integer
    leaf, or a pair of shapes. -/
inductive NShape where
  | int
  | pair (l r : NShape)
  deriving DecidableEq, Repr

/-- Stack slots a value of this shape occupies: the
    flattened width. -/
def NShape.width : NShape → Nat
  | .int => 1
  | .pair l r => l.width + r.width

theorem NShape.width_pos : ∀ s : NShape, 0 < s.width
  | .int => Nat.one_pos
  | .pair l r => by
      have := NShape.width_pos l
      simp [NShape.width]; omega

/-- Nested aggregate values: an integer, or a pair of
    nested values at any depth. -/
inductive NVal where
  | int (n : Int)
  | pair (l r : NVal)
  deriving DecidableEq, Repr

/-- The shape of a value. -/
def NVal.shape : NVal → NShape
  | .int _ => .int
  | .pair l r => .pair l.shape r.shape

/-- The flattened stack layout of a nested value:
    the right component's slots on top of the left
    component's, recursively -- the order
    left-to-right construction leaves. -/
def nSlots : NVal → List Int
  | .int n => [n]
  | .pair l r => nSlots r ++ nSlots l

/-- The slot count of a value is its shape's width. -/
theorem nSlots_length : ∀ v : NVal,
    (nSlots v).length = v.shape.width
  | .int _ => rfl
  | .pair l r => by
      simp [nSlots, NVal.shape, NShape.width,
        nSlots_length l, nSlots_length r, Nat.add_comm]

/-- Nested aggregate expressions over the
    control-flow/call fragment: an integer leaf, pair
    construction from components of any shape, and
    the projections and swap of a pair-valued
    expression. -/
inductive NExpr where
  | ofC (e : CExpr)
  | mkPair (a b : NExpr)
  | fst (a : NExpr)
  | snd (a : NExpr)
  | swap (a : NExpr)
  deriving DecidableEq, Repr

/-- The static shape of an expression; `none` when a
    projection/swap is applied to a non-pair shape or
    a component has no shape. -/
def NExpr.shapeOf : NExpr → Option NShape
  | .ofC _ => some .int
  | .mkPair a b =>
      match a.shapeOf, b.shapeOf with
      | some l, some r => some (.pair l r)
      | _, _ => none
  | .fst a =>
      match a.shapeOf with
      | some (.pair l _) => some l
      | _ => none
  | .snd a =>
      match a.shapeOf with
      | some (.pair _ r) => some r
      | _ => none
  | .swap a =>
      match a.shapeOf with
      | some (.pair l r) => some (.pair r l)
      | _ => none

/-- Source evaluation; `none` on fuel exhaustion or
    projecting/swapping a non-pair.  Pair components
    may themselves be pairs. -/
def nEval (fuel : Nat) (funcs : List CExpr)
    (env : List Int) : NExpr → Option NVal
  | .ofC e => (cEval fuel funcs env e).map .int
  | .mkPair a b =>
      match nEval fuel funcs env a,
          nEval fuel funcs env b with
      | some x, some y => some (.pair x y)
      | _, _ => none
  | .fst a =>
      match nEval fuel funcs env a with
      | some (.pair l _) => some l
      | _ => none
  | .snd a =>
      match nEval fuel funcs env a with
      | some (.pair _ r) => some r
      | _ => none
  | .swap a =>
      match nEval fuel funcs env a with
      | some (.pair l r) => some (.pair r l)
      | _ => none

/-- Shape soundness: a successful evaluation's value
    shape is exactly the expression's static shape, so
    compile-time shuffle widths match run-time slot
    counts. -/
theorem nEval_shapeOf {fuel : Nat} {funcs : List CExpr}
    {env : List Int} :
    ∀ (a : NExpr) (v : NVal),
      nEval fuel funcs env a = some v →
      a.shapeOf = some v.shape := by
  intro a
  induction a with
  | ofC e =>
      intro v h
      cases hc : cEval fuel funcs env e with
      | none => simp [nEval, hc] at h
      | some n =>
          simp only [nEval, hc, Option.map_some] at h
          injection h with h
          subst h
          rfl
  | mkPair a b iha ihb =>
      intro v h
      cases ha : nEval fuel funcs env a with
      | none => simp [nEval, ha] at h
      | some x =>
          cases hb : nEval fuel funcs env b with
          | none => simp [nEval, ha, hb] at h
          | some y =>
              simp only [nEval, ha, hb] at h
              injection h with h
              subst h
              simp [NExpr.shapeOf, iha x ha, ihb y hb,
                NVal.shape]
  | fst a ih =>
      intro v h
      cases ha : nEval fuel funcs env a with
      | none => simp [nEval, ha] at h
      | some w =>
          cases w with
          | int n => simp [nEval, ha] at h
          | pair l r =>
              simp only [nEval, ha] at h
              injection h with h
              subst h
              have hshape := ih (.pair l r) ha
              simp [NExpr.shapeOf, hshape, NVal.shape]
  | snd a ih =>
      intro v h
      cases ha : nEval fuel funcs env a with
      | none => simp [nEval, ha] at h
      | some w =>
          cases w with
          | int n => simp [nEval, ha] at h
          | pair l r =>
              simp only [nEval, ha] at h
              injection h with h
              subst h
              have hshape := ih (.pair l r) ha
              simp [NExpr.shapeOf, hshape, NVal.shape]
  | swap a ih =>
      intro v h
      cases ha : nEval fuel funcs env a with
      | none => simp [nEval, ha] at h
      | some w =>
          cases w with
          | int n => simp [nEval, ha] at h
          | pair l r =>
              simp only [nEval, ha] at h
              injection h with h
              subst h
              have hshape := ih (.pair l r) ha
              simp [NExpr.shapeOf, hshape, NVal.shape]

/-- The component widths of a pair-shaped expression,
    `(0, 0)` for any other shape (unreachable when
    evaluation succeeds, by `nEval_shapeOf`). -/
def NExpr.pairWidths (a : NExpr) : Nat × Nat :=
  match a.shapeOf with
  | some (.pair l r) => (l.width, r.width)
  | _ => (0, 0)

/-- A contiguous range of environment loads:
    `load k`, `load (k+1)`, ..., `load (k+m-1)`. -/
def loadSeq (k : Nat) : Nat → List CInstr
  | 0 => []
  | m + 1 => .base (.load k) :: loadSeq (k + 1) m

theorem loadSeq_length : ∀ (m k : Nat),
    (loadSeq k m).length = m
  | 0, _ => rfl
  | m + 1, k => by
      simp [loadSeq, loadSeq_length m (k + 1)]

/-- Compilation: construction concatenates the
    component segments; `fst` drops the right
    component's slots; `snd` parks the right slots in
    the environment while the left slots are dropped,
    then restores them; `swap` parks every slot,
    reloads the right then the left component (the
    parked environment holds the left component
    reversed above the right reversed, so two
    contiguous load ranges rebuild the swapped
    layout), and unbinds.  All widths come from the
    static shape. -/
def compileN : NExpr → List CInstr
  | .ofC e => compileC e
  | .mkPair a b => compileN a ++ compileN b
  | .fst a =>
      compileN a ++
        List.replicate a.pairWidths.2 .drop
  | .snd a =>
      compileN a ++
        (List.replicate a.pairWidths.2 (.base .bind) ++
          (List.replicate a.pairWidths.1 .drop ++
            List.replicate a.pairWidths.2 .popEnv))
  | .swap a =>
      compileN a ++
        (List.replicate
            (a.pairWidths.1 + a.pairWidths.2)
            (.base .bind) ++
          (loadSeq a.pairWidths.1 a.pairWidths.2 ++
            (loadSeq 0 a.pairWidths.1 ++
              List.replicate
                (a.pairWidths.1 + a.pairWidths.2)
                (.base .unbind))))

/-- Projection after construction, first component,
    for components of any shape. -/
theorem nEval_fst_mkPair {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a b : NExpr} {x y : NVal}
    (ha : nEval fuel funcs env a = some x)
    (hb : nEval fuel funcs env b = some y) :
    nEval fuel funcs env (.fst (.mkPair a b)) =
      some x := by
  simp [nEval, ha, hb]

/-- Projection after construction, second component,
    for components of any shape. -/
theorem nEval_snd_mkPair {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a b : NExpr} {x y : NVal}
    (ha : nEval fuel funcs env a = some x)
    (hb : nEval fuel funcs env b = some y) :
    nEval fuel funcs env (.snd (.mkPair a b)) =
      some y := by
  simp [nEval, ha, hb]

/-- Swap after construction exchanges the components,
    for components of any shape. -/
theorem nEval_swap_mkPair {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a b : NExpr} {x y : NVal}
    (ha : nEval fuel funcs env a = some x)
    (hb : nEval fuel funcs env b = some y) :
    nEval fuel funcs env (.swap (.mkPair a b)) =
      some (.pair y x) := by
  simp [nEval, ha, hb]

/-- Dropping `n` slots: `n` drops remove exactly the
    top `n` stack slots, environment and frames
    untouched. -/
theorem steps_drops {funcs : List (List CInstr)} :
    ∀ (n : Nat) (xs : List Int), xs.length = n →
    ∀ (code : List CInstr) (pc : Nat)
      (env stack : List Int) (frames : List Frame),
      Seg code pc (List.replicate n .drop) →
      CSteps funcs ⟨code, pc, env, xs ++ stack, frames⟩
        ⟨code, pc + n, env, stack, frames⟩ := by
  intro n
  induction n with
  | zero =>
      intro xs hxs code pc env stack frames _
      have hnil : xs = [] :=
        List.length_eq_zero_iff.mp hxs
      subst hnil
      simpa using CSteps.refl
        (⟨code, pc, env, stack, frames⟩ : CState)
  | succ n ih =>
      intro xs hxs code pc env stack frames hseg
      cases xs with
      | nil => simp at hxs
      | cons x xs =>
          simp only [List.length_cons,
            Nat.succ.injEq] at hxs
          rw [List.replicate_succ] at hseg
          have hstep : cStep funcs
              ⟨code, pc, env, (x :: xs) ++ stack,
                frames⟩ =
              some ⟨code, pc + 1, env, xs ++ stack,
                frames⟩ := by
            simp [cStep, hseg.head]
          have hsteps := CSteps.trans
            (CSteps.one hstep)
            (ih xs hxs code (pc + 1) env stack frames
              hseg.tail)
          have hpc : pc + 1 + n = pc + (n + 1) := by
            omega
          rwa [hpc] at hsteps

/-- Parking `n` slots: `n` binds move the top `n`
    stack slots onto the environment, reversed. -/
theorem steps_binds {funcs : List (List CInstr)} :
    ∀ (n : Nat) (xs : List Int), xs.length = n →
    ∀ (code : List CInstr) (pc : Nat)
      (env stack : List Int) (frames : List Frame),
      Seg code pc (List.replicate n (.base .bind)) →
      CSteps funcs ⟨code, pc, env, xs ++ stack, frames⟩
        ⟨code, pc + n, xs.reverse ++ env, stack,
          frames⟩ := by
  intro n
  induction n with
  | zero =>
      intro xs hxs code pc env stack frames _
      have hnil : xs = [] :=
        List.length_eq_zero_iff.mp hxs
      subst hnil
      simpa using CSteps.refl
        (⟨code, pc, env, stack, frames⟩ : CState)
  | succ n ih =>
      intro xs hxs code pc env stack frames hseg
      cases xs with
      | nil => simp at hxs
      | cons x xs =>
          simp only [List.length_cons,
            Nat.succ.injEq] at hxs
          rw [List.replicate_succ] at hseg
          have hstep : cStep funcs
              ⟨code, pc, env, (x :: xs) ++ stack,
                frames⟩ =
              some ⟨code, pc + 1, x :: env,
                xs ++ stack, frames⟩ := by
            simp [cStep, hseg.head, execInstr]
          have hsteps := CSteps.trans
            (CSteps.one hstep)
            (ih xs hxs code (pc + 1) (x :: env) stack
              frames hseg.tail)
          have hpc : pc + 1 + n = pc + (n + 1) := by
            omega
          rw [hpc] at hsteps
          simpa [List.reverse_cons, List.append_assoc]
            using hsteps

/-- Restoring `n` parked slots: `n` pop-envs move the
    top `n` environment slots back onto the stack,
    reversing them again -- so a bind-park followed
    by a pop-restore is the identity on those slots. -/
theorem steps_popEnvs {funcs : List (List CInstr)} :
    ∀ (n : Nat) (xs : List Int), xs.length = n →
    ∀ (code : List CInstr) (pc : Nat)
      (env stack : List Int) (frames : List Frame),
      Seg code pc (List.replicate n .popEnv) →
      CSteps funcs ⟨code, pc, xs ++ env, stack, frames⟩
        ⟨code, pc + n, env, xs.reverse ++ stack,
          frames⟩ := by
  intro n
  induction n with
  | zero =>
      intro xs hxs code pc env stack frames _
      have hnil : xs = [] :=
        List.length_eq_zero_iff.mp hxs
      subst hnil
      simpa using CSteps.refl
        (⟨code, pc, env, stack, frames⟩ : CState)
  | succ n ih =>
      intro xs hxs code pc env stack frames hseg
      cases xs with
      | nil => simp at hxs
      | cons x xs =>
          simp only [List.length_cons,
            Nat.succ.injEq] at hxs
          rw [List.replicate_succ] at hseg
          have hstep : cStep funcs
              ⟨code, pc, (x :: xs) ++ env, stack,
                frames⟩ =
              some ⟨code, pc + 1, xs ++ env,
                x :: stack, frames⟩ := by
            simp [cStep, hseg.head]
          have hsteps := CSteps.trans
            (CSteps.one hstep)
            (ih xs hxs code (pc + 1) env (x :: stack)
              frames hseg.tail)
          have hpc : pc + 1 + n = pc + (n + 1) := by
            omega
          rw [hpc] at hsteps
          simpa [List.reverse_cons, List.append_assoc]
            using hsteps

/-- Discarding `n` parked slots: `n` unbinds remove
    the top `n` environment slots, stack untouched. -/
theorem steps_unbinds {funcs : List (List CInstr)} :
    ∀ (n : Nat) (xs : List Int), xs.length = n →
    ∀ (code : List CInstr) (pc : Nat)
      (env stack : List Int) (frames : List Frame),
      Seg code pc (List.replicate n (.base .unbind)) →
      CSteps funcs ⟨code, pc, xs ++ env, stack, frames⟩
        ⟨code, pc + n, env, stack, frames⟩ := by
  intro n
  induction n with
  | zero =>
      intro xs hxs code pc env stack frames _
      have hnil : xs = [] :=
        List.length_eq_zero_iff.mp hxs
      subst hnil
      simpa using CSteps.refl
        (⟨code, pc, env, stack, frames⟩ : CState)
  | succ n ih =>
      intro xs hxs code pc env stack frames hseg
      cases xs with
      | nil => simp at hxs
      | cons x xs =>
          simp only [List.length_cons,
            Nat.succ.injEq] at hxs
          rw [List.replicate_succ] at hseg
          have hstep : cStep funcs
              ⟨code, pc, (x :: xs) ++ env, stack,
                frames⟩ =
              some ⟨code, pc + 1, xs ++ env, stack,
                frames⟩ := by
            simp [cStep, hseg.head, execInstr]
          have hsteps := CSteps.trans
            (CSteps.one hstep)
            (ih xs hxs code (pc + 1) env stack frames
              hseg.tail)
          have hpc : pc + 1 + n = pc + (n + 1) := by
            omega
          rwa [hpc] at hsteps

/-- Loading a contiguous environment range pushes
    that range reversed (each load lands on top of
    the previous), environment untouched. -/
theorem steps_loadSeq {funcs : List (List CInstr)} :
    ∀ (m k : Nat) (code : List CInstr) (pc : Nat)
      (env stack : List Int) (frames : List Frame),
      k + m ≤ env.length →
      Seg code pc (loadSeq k m) →
      CSteps funcs ⟨code, pc, env, stack, frames⟩
        ⟨code, pc + m, env,
          ((env.drop k).take m).reverse ++ stack,
          frames⟩ := by
  intro m
  induction m with
  | zero =>
      intro k code pc env stack frames _ _
      simpa using CSteps.refl
        (⟨code, pc, env, stack, frames⟩ : CState)
  | succ m ih =>
      intro k code pc env stack frames hbound hseg
      have hk : k < env.length := by omega
      have hseg' : Seg code pc
          (.base (.load k) :: loadSeq (k + 1) m) :=
        hseg
      have hstep : cStep funcs
          ⟨code, pc, env, stack, frames⟩ =
          some ⟨code, pc + 1, env,
            env.getD k 0 :: stack, frames⟩ := by
        simp [cStep, hseg'.head, execInstr]
      have hsteps := CSteps.trans
        (CSteps.one hstep)
        (ih (k + 1) code (pc + 1) env
          (env.getD k 0 :: stack) frames (by omega)
          hseg'.tail)
      have hpc : pc + 1 + m = pc + (m + 1) := by omega
      rw [hpc] at hsteps
      have hid : ((env.drop k).take (m + 1)).reverse =
          ((env.drop (k + 1)).take m).reverse ++
            [env.getD k 0] := by
        cases hd : env.drop k with
        | nil =>
            have hlen := List.length_drop (l := env)
              (i := k)
            rw [hd] at hlen
            simp at hlen
            omega
        | cons x xs =>
            have htail : env.drop (k + 1) = xs := by
              rw [← List.tail_drop, hd]; rfl
            have hget : env.getD k 0 = x := by
              rw [List.getD_eq_getElem?_getD]
              have h1 : env[k]? = some x := by
                have h2 : (env.drop k)[0]? = some x := by
                  rw [hd]; rfl
                rwa [List.getElem?_drop] at h2
              rw [h1]; rfl
            rw [htail, hget]
            simp [List.reverse_cons]
      rw [hid]
      simpa [List.append_assoc] using hsteps

/-- Nested aggregate preservation: compiled nested
    pair construction/projection/swap placed anywhere
    steps to just past itself with exactly the source
    value's flattened slots pushed and
    environment/frames restored, whenever the source
    evaluates. -/
theorem compileN_preserves {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (a : NExpr) (v : NVal),
      nEval fuel funcs env a = some v →
      ∀ (code : List CInstr) (pc : Nat)
        (stack : List Int) (frames : List Frame),
        Seg code pc (compileN a) →
        CSteps (compileFuncs funcs)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileN a).length, env,
            nSlots v ++ stack, frames⟩ := by
  intro a
  induction a with
  | ofC e =>
      intro v h code pc stack frames hseg
      cases hc : cEval fuel funcs env e with
      | none => simp [nEval, hc] at h
      | some n =>
          simp only [nEval, hc, Option.map_some] at h
          injection h with h
          subst h
          have hseg' : Seg code pc (compileC e) := hseg
          have hsteps := compileC_preserves hc code pc
            stack frames hseg'
          simpa [compileN, nSlots] using hsteps
  | mkPair a b iha ihb =>
      intro v h code pc stack frames hseg
      cases ha : nEval fuel funcs env a with
      | none => simp [nEval, ha] at h
      | some x =>
          cases hb : nEval fuel funcs env b with
          | none => simp [nEval, ha, hb] at h
          | some y =>
              simp only [nEval, ha, hb] at h
              injection h with h
              subst h
              have hsegA : Seg code pc (compileN a) :=
                hseg.append_left (compileN a)
              have hsegB : Seg code
                  (pc + (compileN a).length)
                  (compileN b) :=
                hseg.append_right (compileN b)
              have hsteps := CSteps.trans
                (iha x ha code pc stack frames hsegA)
                (ihb y hb code
                  (pc + (compileN a).length)
                  (nSlots x ++ stack) frames hsegB)
              simpa [compileN, nSlots, List.append_assoc,
                Nat.add_assoc] using hsteps
  | fst a ih =>
      intro v h code pc stack frames hseg
      cases ha : nEval fuel funcs env a with
      | none => simp [nEval, ha] at h
      | some w =>
          cases w with
          | int n => simp [nEval, ha] at h
          | pair l r =>
              simp only [nEval, ha] at h
              injection h with h
              subst h
              have hpw : a.pairWidths =
                  (l.shape.width, r.shape.width) := by
                have hshape := nEval_shapeOf a
                  (.pair l r) ha
                simp [NExpr.pairWidths, hshape, NVal.shape]
              have hcomp : compileN (.fst a) =
                  compileN a ++
                    List.replicate r.shape.width .drop := by
                simp [compileN, hpw]
              rw [hcomp] at hseg
              have hsegA : Seg code pc (compileN a) :=
                hseg.append_left (compileN a)
              have hsegTail : Seg code
                  (pc + (compileN a).length)
                  (List.replicate r.shape.width
                    .drop) :=
                hseg.append_right _
              have hih := ih (.pair l r) ha code pc stack
                frames hsegA
              rw [show nSlots (.pair l r) =
                  nSlots r ++ nSlots l from rfl,
                List.append_assoc] at hih
              have hsteps := CSteps.trans hih
                (steps_drops r.shape.width (nSlots r)
                  (nSlots_length r) code
                  (pc + (compileN a).length) env
                  (nSlots l ++ stack) frames hsegTail)
              have hlen : (compileN (.fst a)).length =
                  (compileN a).length +
                    r.shape.width := by
                simp [hcomp]
              rw [hlen]
              simpa [nSlots, List.append_assoc,
                Nat.add_assoc] using hsteps
  | snd a ih =>
      intro v h code pc stack frames hseg
      cases ha : nEval fuel funcs env a with
      | none => simp [nEval, ha] at h
      | some w =>
          cases w with
          | int n => simp [nEval, ha] at h
          | pair l r =>
              simp only [nEval, ha] at h
              injection h with h
              subst h
              have hpw : a.pairWidths =
                  (l.shape.width, r.shape.width) := by
                have hshape := nEval_shapeOf a
                  (.pair l r) ha
                simp [NExpr.pairWidths, hshape, NVal.shape]
              have hcomp : compileN (.snd a) =
                  compileN a ++
                    (List.replicate r.shape.width
                        (.base .bind) ++
                      (List.replicate l.shape.width
                          .drop ++
                        List.replicate r.shape.width
                          .popEnv)) := by
                simp [compileN, hpw]
              rw [hcomp] at hseg
              have hsegA : Seg code pc (compileN a) :=
                hseg.append_left (compileN a)
              have hsegRest := hseg.append_right
                (List.replicate r.shape.width
                    (.base .bind) ++
                  (List.replicate l.shape.width .drop ++
                    List.replicate r.shape.width
                      .popEnv))
              have hsegBind : Seg code
                  (pc + (compileN a).length)
                  (List.replicate r.shape.width
                    (.base .bind)) :=
                hsegRest.append_left _
              have hsegRest2 := hsegRest.append_right
                (List.replicate l.shape.width .drop ++
                  List.replicate r.shape.width .popEnv)
              have hsegDrop : Seg code
                  (pc + (compileN a).length +
                    r.shape.width)
                  (List.replicate l.shape.width
                    .drop) := by
                have h := hsegRest2.append_left
                  (List.replicate l.shape.width .drop)
                simpa [List.length_replicate] using h
              have hsegPop : Seg code
                  (pc + (compileN a).length +
                    r.shape.width + l.shape.width)
                  (List.replicate r.shape.width
                    .popEnv) := by
                have h := hsegRest2.append_right
                  (List.replicate r.shape.width .popEnv)
                simpa [List.length_replicate,
                  Nat.add_assoc] using h
              have hih := ih (.pair l r) ha code pc stack
                frames hsegA
              rw [show nSlots (.pair l r) =
                  nSlots r ++ nSlots l from rfl,
                List.append_assoc] at hih
              have hsteps := CSteps.trans hih
                (CSteps.trans
                  (steps_binds r.shape.width (nSlots r)
                    (nSlots_length r) code
                    (pc + (compileN a).length) env
                    (nSlots l ++ stack) frames hsegBind)
                  (CSteps.trans
                    (steps_drops l.shape.width
                      (nSlots l) (nSlots_length l) code
                      (pc + (compileN a).length +
                        r.shape.width)
                      ((nSlots r).reverse ++ env) stack
                      frames hsegDrop)
                    (steps_popEnvs r.shape.width
                      (nSlots r).reverse
                      (by simp [nSlots_length r]) code
                      (pc + (compileN a).length +
                        r.shape.width + l.shape.width)
                      env stack frames hsegPop)))
              have hlen : (compileN (.snd a)).length =
                  (compileN a).length + r.shape.width +
                    l.shape.width + r.shape.width := by
                simp only [hcomp, List.length_append,
                  List.length_replicate]
                omega
              rw [hlen]
              simpa [nSlots, List.append_assoc,
                List.reverse_reverse, Nat.add_assoc]
                using hsteps
  | swap a ih =>
      intro v h code pc stack frames hseg
      cases ha : nEval fuel funcs env a with
      | none => simp [nEval, ha] at h
      | some w =>
          cases w with
          | int n => simp [nEval, ha] at h
          | pair l r =>
              simp only [nEval, ha] at h
              injection h with h
              subst h
              have hpw : a.pairWidths =
                  (l.shape.width, r.shape.width) := by
                have hshape := nEval_shapeOf a
                  (.pair l r) ha
                simp [NExpr.pairWidths, hshape, NVal.shape]
              have hcomp : compileN (.swap a) =
                  compileN a ++
                    (List.replicate
                        (l.shape.width + r.shape.width)
                        (.base .bind) ++
                      (loadSeq l.shape.width
                          r.shape.width ++
                        (loadSeq 0 l.shape.width ++
                          List.replicate
                            (l.shape.width +
                              r.shape.width)
                            (.base .unbind)))) := by
                simp [compileN, hpw]
              rw [hcomp] at hseg
              have hsegA : Seg code pc (compileN a) :=
                hseg.append_left (compileN a)
              have hsegRest := hseg.append_right
                (List.replicate
                    (l.shape.width + r.shape.width)
                    (.base .bind) ++
                  (loadSeq l.shape.width r.shape.width ++
                    (loadSeq 0 l.shape.width ++
                      List.replicate
                        (l.shape.width + r.shape.width)
                        (.base .unbind))))
              have hsegBind : Seg code
                  (pc + (compileN a).length)
                  (List.replicate
                    (l.shape.width + r.shape.width)
                    (.base .bind)) :=
                hsegRest.append_left _
              have hsegRest2 := hsegRest.append_right
                (loadSeq l.shape.width r.shape.width ++
                  (loadSeq 0 l.shape.width ++
                    List.replicate
                      (l.shape.width + r.shape.width)
                      (.base .unbind)))
              have hsegLoadR : Seg code
                  (pc + (compileN a).length +
                    (l.shape.width + r.shape.width))
                  (loadSeq l.shape.width
                    r.shape.width) := by
                have h := hsegRest2.append_left
                  (loadSeq l.shape.width r.shape.width)
                simpa [List.length_replicate] using h
              have hsegRest3 := hsegRest2.append_right
                (loadSeq 0 l.shape.width ++
                  List.replicate
                    (l.shape.width + r.shape.width)
                    (.base .unbind))
              have hsegLoadL : Seg code
                  (pc + (compileN a).length +
                    (l.shape.width + r.shape.width) +
                    r.shape.width)
                  (loadSeq 0 l.shape.width) := by
                have h := hsegRest3.append_left
                  (loadSeq 0 l.shape.width)
                simpa [loadSeq_length, Nat.add_assoc]
                  using h
              have hsegUnbind : Seg code
                  (pc + (compileN a).length +
                    (l.shape.width + r.shape.width) +
                    r.shape.width + l.shape.width)
                  (List.replicate
                    (l.shape.width + r.shape.width)
                    (.base .unbind)) := by
                have h := hsegRest3.append_right
                  (List.replicate
                    (l.shape.width + r.shape.width)
                    (.base .unbind))
                simpa [loadSeq_length, Nat.add_assoc]
                  using h
              -- The parked environment: left component
              -- reversed above right reversed.
              have hpark : (nSlots r ++ nSlots l).reverse =
                  (nSlots l).reverse ++
                    (nSlots r).reverse :=
                List.reverse_append
              have hlenPark :
                  ((nSlots l).reverse ++
                    (nSlots r).reverse).length =
                    l.shape.width + r.shape.width := by
                simp [nSlots_length l, nSlots_length r]
              have hloadR :
                  (((((nSlots l).reverse ++
                      (nSlots r).reverse) ++ env).drop
                    l.shape.width).take
                      r.shape.width).reverse =
                    nSlots r := by
                have hdrop :
                    ((nSlots l).reverse ++
                      ((nSlots r).reverse ++ env)).drop
                        l.shape.width =
                      (nSlots r).reverse ++ env := by
                  have hlen : (nSlots l).reverse.length =
                      l.shape.width := by
                    simp [nSlots_length l]
                  rw [← hlen, List.drop_left]
                rw [List.append_assoc, hdrop]
                have htake :
                    ((nSlots r).reverse ++ env).take
                        r.shape.width =
                      (nSlots r).reverse := by
                  have hlen : (nSlots r).reverse.length =
                      r.shape.width := by
                    simp [nSlots_length r]
                  rw [← hlen, List.take_left]
                rw [htake, List.reverse_reverse]
              have hloadL :
                  (((((nSlots l).reverse ++
                      (nSlots r).reverse) ++ env).drop
                    0).take l.shape.width).reverse =
                    nSlots l := by
                simp only [List.drop_zero]
                have htake :
                    ((nSlots l).reverse ++
                      ((nSlots r).reverse ++ env)).take
                        l.shape.width =
                      (nSlots l).reverse := by
                  have hlen : (nSlots l).reverse.length =
                      l.shape.width := by
                    simp [nSlots_length l]
                  rw [← hlen, List.take_left]
                rw [List.append_assoc, htake,
                  List.reverse_reverse]
              have hbind := steps_binds
                  (funcs := compileFuncs funcs)
                (l.shape.width + r.shape.width)
                (nSlots r ++ nSlots l)
                (by simp [nSlots_length l,
                  nSlots_length r, Nat.add_comm])
                code (pc + (compileN a).length) env
                stack frames hsegBind
              have henv : (nSlots r ++ nSlots l).reverse ++
                    env =
                  ((nSlots l).reverse ++
                    (nSlots r).reverse) ++ env := by
                rw [hpark]
              rw [henv] at hbind
              have henvLen :
                  (((nSlots l).reverse ++
                      (nSlots r).reverse) ++
                    env).length =
                    (l.shape.width + r.shape.width) +
                      env.length := by
                simp [nSlots_length l, nSlots_length r,
                  Nat.add_assoc]
              have hloadRstep : CSteps
                  (compileFuncs funcs)
                  ⟨code,
                    pc + (compileN a).length +
                      (l.shape.width + r.shape.width),
                    ((nSlots l).reverse ++
                      (nSlots r).reverse) ++ env,
                    stack, frames⟩
                  ⟨code,
                    pc + (compileN a).length +
                      (l.shape.width + r.shape.width) +
                      r.shape.width,
                    ((nSlots l).reverse ++
                      (nSlots r).reverse) ++ env,
                    nSlots r ++ stack, frames⟩ := by
                have hstep := steps_loadSeq
                  (funcs := compileFuncs funcs)
                  r.shape.width l.shape.width code
                  (pc + (compileN a).length +
                    (l.shape.width + r.shape.width))
                  (((nSlots l).reverse ++
                    (nSlots r).reverse) ++ env)
                  stack frames (by rw [henvLen]; omega)
                  hsegLoadR
                rwa [hloadR] at hstep
              have hloadLstep : CSteps
                  (compileFuncs funcs)
                  ⟨code,
                    pc + (compileN a).length +
                      (l.shape.width + r.shape.width) +
                      r.shape.width,
                    ((nSlots l).reverse ++
                      (nSlots r).reverse) ++ env,
                    nSlots r ++ stack, frames⟩
                  ⟨code,
                    pc + (compileN a).length +
                      (l.shape.width + r.shape.width) +
                      r.shape.width + l.shape.width,
                    ((nSlots l).reverse ++
                      (nSlots r).reverse) ++ env,
                    nSlots l ++ (nSlots r ++ stack),
                    frames⟩ := by
                have hstep := steps_loadSeq
                  (funcs := compileFuncs funcs)
                  l.shape.width 0 code
                  (pc + (compileN a).length +
                    (l.shape.width + r.shape.width) +
                    r.shape.width)
                  (((nSlots l).reverse ++
                    (nSlots r).reverse) ++ env)
                  (nSlots r ++ stack) frames
                  (by rw [henvLen]; omega) hsegLoadL
                rwa [hloadL] at hstep
              have hunbind : CSteps (compileFuncs funcs)
                  ⟨code,
                    pc + (compileN a).length +
                      (l.shape.width + r.shape.width) +
                      r.shape.width + l.shape.width,
                    ((nSlots l).reverse ++
                      (nSlots r).reverse) ++ env,
                    nSlots l ++ (nSlots r ++ stack),
                    frames⟩
                  ⟨code,
                    pc + (compileN a).length +
                      (l.shape.width + r.shape.width) +
                      r.shape.width + l.shape.width +
                      (l.shape.width + r.shape.width),
                    env,
                    nSlots l ++ (nSlots r ++ stack),
                    frames⟩ :=
                steps_unbinds
                  (funcs := compileFuncs funcs)
                  (l.shape.width + r.shape.width)
                  ((nSlots l).reverse ++
                    (nSlots r).reverse)
                  hlenPark code
                  (pc + (compileN a).length +
                    (l.shape.width + r.shape.width) +
                    r.shape.width + l.shape.width)
                  env (nSlots l ++ (nSlots r ++ stack))
                  frames hsegUnbind
              have hsteps := CSteps.trans
                (ih (.pair l r) ha code pc stack frames
                  hsegA)
                (CSteps.trans hbind
                  (CSteps.trans hloadRstep
                    (CSteps.trans hloadLstep hunbind)))
              have hlen : (compileN (.swap a)).length =
                  (compileN a).length +
                    (l.shape.width + r.shape.width) +
                    r.shape.width + l.shape.width +
                    (l.shape.width + r.shape.width) := by
                simp only [hcomp, List.length_append,
                  List.length_replicate, loadSeq_length]
                omega
              rw [hlen]
              simpa [nSlots, List.append_assoc,
                Nat.add_assoc] using hsteps

/-- Whole-program form: the compiled nested aggregate
    program steps to a halted state holding exactly
    the source value's flattened slots. -/
theorem compileN_program_halts {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a : NExpr} {v : NVal}
    (h : nEval fuel funcs env a = some v) :
    CSteps (compileFuncs funcs)
      ⟨compileN a, 0, env, [], []⟩
      ⟨compileN a, (compileN a).length, env,
        nSlots v, []⟩ ∧
    cStep (compileFuncs funcs)
      ⟨compileN a, (compileN a).length, env,
        nSlots v, []⟩ = none := by
  constructor
  · have hsteps := compileN_preserves a v h
      (compileN a) 0 [] [] (Seg.self _)
    simpa using hsteps
  · simp [cStep]

-- A nested pair `((fact 5, 7), (3, 4))`: construction,
-- projection to a pair, projection inside that pair,
-- and swap of pair components, source and machine
-- agreeing via `compileN_program_halts`.
example :
    nEval 100 factFuncs []
        (.mkPair
          (.mkPair (.ofC (.call 0 (.lit 5)))
            (.ofC (.base (.lit 7))))
          (.mkPair (.ofC (.base (.lit 3)))
            (.ofC (.base (.lit 4))))) =
      some (.pair (.pair (.int 120) (.int 7))
        (.pair (.int 3) (.int 4))) := by decide

example :
    nEval 100 factFuncs []
        (.fst
          (.mkPair
            (.mkPair (.ofC (.call 0 (.lit 5)))
              (.ofC (.base (.lit 7))))
            (.mkPair (.ofC (.base (.lit 3)))
              (.ofC (.base (.lit 4)))))) =
      some (.pair (.int 120) (.int 7)) := by decide

example :
    nEval 100 factFuncs []
        (.snd
          (.fst
            (.mkPair
              (.mkPair (.ofC (.call 0 (.lit 5)))
                (.ofC (.base (.lit 7))))
              (.mkPair (.ofC (.base (.lit 3)))
                (.ofC (.base (.lit 4))))))) =
      some (.int 7) := by decide

example :
    nEval 100 factFuncs []
        (.swap
          (.mkPair
            (.mkPair (.ofC (.call 0 (.lit 5)))
              (.ofC (.base (.lit 7))))
            (.mkPair (.ofC (.base (.lit 3)))
              (.ofC (.base (.lit 4)))))) =
      some (.pair (.pair (.int 3) (.int 4))
        (.pair (.int 120) (.int 7))) := by decide

example :
    CSteps (compileFuncs factFuncs)
      ⟨compileN
          (.swap
            (.mkPair
              (.mkPair (.ofC (.call 0 (.lit 5)))
                (.ofC (.base (.lit 7))))
              (.mkPair (.ofC (.base (.lit 3)))
                (.ofC (.base (.lit 4)))))),
        0, [], [], []⟩
      ⟨compileN
          (.swap
            (.mkPair
              (.mkPair (.ofC (.call 0 (.lit 5)))
                (.ofC (.base (.lit 7))))
              (.mkPair (.ofC (.base (.lit 3)))
                (.ofC (.base (.lit 4)))))),
        (compileN
          (.swap
            (.mkPair
              (.mkPair (.ofC (.call 0 (.lit 5)))
                (.ofC (.base (.lit 7))))
              (.mkPair (.ofC (.base (.lit 3)))
                (.ofC (.base (.lit 4))))))).length,
        [], [7, 120, 4, 3], []⟩ :=
  (compileN_program_halts (fuel := 100)
    (funcs := factFuncs) (env := [])
    (a := .swap
      (.mkPair
        (.mkPair (.ofC (.call 0 (.lit 5)))
          (.ofC (.base (.lit 7))))
        (.mkPair (.ofC (.base (.lit 3)))
          (.ofC (.base (.lit 4))))))
    (v := .pair (.pair (.int 3) (.int 4))
      (.pair (.int 120) (.int 7))) (by decide)).1

/- ── Aggregates: records by flattening ───────────────

   The nested-pair layer above has no named fields.
   This layer adds records whose fields are nested
   aggregate expressions: a record value occupies the
   concatenation of its fields' flattened slots (last
   field on top, as left-to-right construction
   leaves), so no heap cell, header or field-name
   table is needed at run time.  Field projection is
   a static shuffle: the widths above the field, of
   the field, and below it come from the record's
   static shape, so projection drops the slots above,
   parks the field's slots in the environment, drops
   the slots below, and restores the field.  Duplicate
   field names resolve to the first field, at source
   level and in the shape alike, so the compile-time
   widths always describe the field the source
   selects.  No new machine instruction; the proof
   composes `compileN_preserves` for the fields, so a
   field may be a branch, loop, recursive call or
   nested pair, and a projection may feed further
   construction through the nested-pair layer.

   Proved for every record expression, function
   table, environment, stack, frame stack and code
   placement: if the source evaluates to `v` within
   its fuel, the compiled segment steps to just past
   itself with exactly `rSlots v` pushed and
   environment/frames restored
   (`compileR_preserves`); whole programs halt
   holding those slots (`compileR_program_halts`),
   shape soundness ties evaluation to the static
   shape (`rEval_shapeOf`), and projection after
   construction is a beta law
   (`rEval_field_mkRecord`).  Honest scope: one
   record level over nested pairs of mathematical
   integers -- no records inside records, heap
   aggregates, arrays, sums, closures or FFI, field
   names are static, and the C++ emitter's aggregate
   lowering is outside; this is not a verified
   compiler and not a whole-language claim.  Sources:
   Leroy, "Formal Verification of a Realistic
   Compiler", CACM 52(7), 2009 (simulation/
   preservation discipline); Appel, *Modern Compiler
   Implementation*, 1998 (record layout as field
   offsets in frames); MLton's tuple flattening
   (mlton.org: aggregates flattened to concatenated
   component representations, selects becoming slot
   offsets).  The model and proofs are this
   project's own. -/

/-- Static shape of a record-layer value: a nested
    aggregate, or a record of named nested shapes. -/
inductive RShape where
  | ofN (s : NShape)
  | record (fields : List (String × NShape))
  deriving DecidableEq, Repr

/-- Record-layer values: a nested aggregate, or a
    record of named nested values. -/
inductive RVal where
  | ofN (v : NVal)
  | record (fields : List (String × NVal))
  deriving DecidableEq, Repr

/-- The shape of a record-layer value. -/
def RVal.shape : RVal → RShape
  | .ofN v => .ofN v.shape
  | .record fs =>
      .record (fs.map fun p => (p.1, p.2.shape))

/-- Flattened slots of a field list: the last field's
    slots on top, as left-to-right construction
    leaves them. -/
def fieldSlots : List (String × NVal) → List Int
  | [] => []
  | (_, v) :: rest => fieldSlots rest ++ nSlots v

/-- Flattened stack layout of a record-layer value. -/
def rSlots : RVal → List Int
  | .ofN v => nSlots v
  | .record fs => fieldSlots fs

/-- Total width of a field-shape list. -/
def fieldWidths : List (String × NShape) → Nat
  | [] => 0
  | (_, s) :: rest => s.width + fieldWidths rest

/-- The slot count of a field list is the total width
    of its fields' shapes. -/
theorem fieldSlots_length :
    ∀ fs : List (String × NVal),
      (fieldSlots fs).length =
        fieldWidths (fs.map fun p => (p.1, p.2.shape))
  | [] => rfl
  | (_, v) :: rest => by
      simp [fieldSlots, fieldWidths, List.length_append,
        nSlots_length, fieldSlots_length rest,
        Nat.add_comm]

/-- First-match field lookup, at source level and in
    shapes alike. -/
def lookupField {α : Type} :
    List (String × α) → String → Option α
  | [], _ => none
  | (n, v) :: rest, name =>
      if n = name then some v
      else lookupField rest name

/-- A successful lookup splits the field list around
    the selected field, with no earlier field of the
    same name. -/
theorem lookupField_split {α : Type} :
    ∀ (fs : List (String × α)) (name : String)
      (v : α), lookupField fs name = some v →
      ∃ before after,
        fs = before ++ (name, v) :: after ∧
        lookupField before name = none
  | [], _, _, h => by simp [lookupField] at h
  | (n, w) :: rest, name, v, h => by
      by_cases hn : n = name
      · subst hn
        simp only [lookupField, if_pos rfl] at h
        injection h with h
        subst h
        exact ⟨[], rest, rfl, rfl⟩
      · simp only [lookupField, if_neg hn] at h
        obtain ⟨before, after, hfs, hnone⟩ :=
          lookupField_split rest name v h
        refine ⟨(n, w) :: before, after, ?_, ?_⟩
        · simp [hfs]
        · simp [lookupField, hn, hnone]

/-- Looking up a name in a shape list built from a
    value list gives the selected value's shape. -/
theorem lookupField_map_shape :
    ∀ (fs : List (String × NVal)) (name : String)
      (v : NVal), lookupField fs name = some v →
      lookupField (fs.map fun p => (p.1, p.2.shape))
          name =
        some v.shape
  | [], _, _, h => by simp [lookupField] at h
  | (n, w) :: rest, name, v, h => by
      by_cases hn : n = name
      · subst hn
        simp only [lookupField, if_pos rfl] at h
        injection h with h
        subst h
        simp [lookupField]
      · simp only [lookupField, if_neg hn] at h
        simp [lookupField, hn,
          lookupField_map_shape rest name v h]

/-- A name absent from a value list is absent from
    its shape list. -/
theorem lookupField_map_none :
    ∀ (fs : List (String × NVal)) (name : String),
      lookupField fs name = none →
      lookupField (fs.map fun p => (p.1, p.2.shape))
          name =
        none
  | [], _, _ => rfl
  | (n, w) :: rest, name, h => by
      by_cases hn : n = name
      · subst hn
        simp [lookupField] at h
      · simp only [lookupField, if_neg hn] at h
        simp [lookupField, hn,
          lookupField_map_none rest name h]

/-- Slot decomposition around a selected field: the
    fields after it on top, then the field, then the
    fields before it. -/
theorem fieldSlots_split :
    ∀ (before after : List (String × NVal))
      (name : String) (v : NVal),
      fieldSlots (before ++ (name, v) :: after) =
        fieldSlots after ++ nSlots v ++
          fieldSlots before
  | [], after, name, v => by simp [fieldSlots]
  | (n, w) :: rest, after, name, v => by
      simp only [List.cons_append, fieldSlots,
        fieldSlots_split rest after name v,
        List.append_assoc]

/-- The shuffle widths for projecting `name` from a
    record shape: width above the field, the field's
    width, width below it; `(0, 0, 0)` when absent. -/
def widthsAround :
    List (String × NShape) → String → Nat × Nat × Nat
  | [], _ => (0, 0, 0)
  | (n, s) :: rest, name =>
      if n = name then (fieldWidths rest, s.width, 0)
      else
        let (a, w, b) := widthsAround rest name
        (a, w, b + s.width)

/-- The shuffle widths around the first field of a
    name are the widths of the fields after it, of
    the field, and of the fields before it. -/
theorem widthsAround_split :
    ∀ (before after : List (String × NShape))
      (name : String) (s : NShape),
      lookupField before name = none →
      widthsAround (before ++ (name, s) :: after)
          name =
        (fieldWidths after, s.width,
          fieldWidths before)
  | [], after, name, s, _ => by
      simp [widthsAround, fieldWidths]
  | (n, t) :: rest, after, name, s, h => by
      by_cases hn : n = name
      · subst hn
        simp [lookupField] at h
      · simp only [lookupField, if_neg hn] at h
        simp [widthsAround, hn,
          widthsAround_split rest after name s h,
          fieldWidths, Nat.add_comm]

/-- Record-layer expressions: a nested aggregate, a
    record construction from nested fields, and
    named field projection. -/
inductive RExpr where
  | ofN (a : NExpr)
  | mkRecord (fields : List (String × NExpr))
  | field (a : RExpr) (name : String)
  deriving DecidableEq, Repr

/-- Evaluating a field list, left to right; `none`
    when any field fails. -/
def evalFields (fuel : Nat) (funcs : List CExpr)
    (env : List Int) :
    List (String × NExpr) →
      Option (List (String × NVal))
  | [] => some []
  | (n, a) :: rest =>
      match nEval fuel funcs env a,
          evalFields fuel funcs env rest with
      | some v, some vs => some ((n, v) :: vs)
      | _, _ => none

/-- Source evaluation; `none` on fuel exhaustion,
    projecting a non-record, or an absent field. -/
def rEval (fuel : Nat) (funcs : List CExpr)
    (env : List Int) : RExpr → Option RVal
  | .ofN a => (nEval fuel funcs env a).map .ofN
  | .mkRecord fs =>
      (evalFields fuel funcs env fs).map .record
  | .field a name =>
      match rEval fuel funcs env a with
      | some (.record fs) =>
          (lookupField fs name).map .ofN
      | _ => none

/-- Static shapes of a field list; `none` when any
    field has no shape. -/
def fieldShapes :
    List (String × NExpr) →
      Option (List (String × NShape))
  | [] => some []
  | (n, a) :: rest =>
      match a.shapeOf, fieldShapes rest with
      | some s, some ss => some ((n, s) :: ss)
      | _, _ => none

/-- The static shape of a record expression; `none`
    when projecting a non-record shape or an absent
    field. -/
def RExpr.shapeOf : RExpr → Option RShape
  | .ofN a => a.shapeOf.map .ofN
  | .mkRecord fs => (fieldShapes fs).map .record
  | .field a name =>
      match a.shapeOf with
      | some (.record fs) =>
          (lookupField fs name).map .ofN
      | _ => none

/-- Field-list shape soundness: successful evaluation
    gives exactly the static field shapes. -/
theorem evalFields_shape {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (fs : List (String × NExpr))
      (vs : List (String × NVal)),
      evalFields fuel funcs env fs = some vs →
      fieldShapes fs =
        some (vs.map fun p => (p.1, p.2.shape))
  | [], vs, h => by
      simp only [evalFields] at h
      injection h with h
      subst h
      rfl
  | (n, a) :: rest, vs, h => by
      cases ha : nEval fuel funcs env a with
      | none => simp [evalFields, ha] at h
      | some v =>
          cases hr : evalFields fuel funcs env rest with
          | none => simp [evalFields, ha, hr] at h
          | some ws =>
              simp only [evalFields, ha, hr] at h
              injection h with h
              subst h
              simp [fieldShapes, nEval_shapeOf a v ha,
                evalFields_shape rest ws hr]

/-- Shape soundness: a successful evaluation's value
    shape is exactly the expression's static shape,
    so compile-time shuffle widths match run-time
    slot counts. -/
theorem rEval_shapeOf {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (a : RExpr) (v : RVal),
      rEval fuel funcs env a = some v →
      a.shapeOf = some v.shape := by
  intro a
  induction a with
  | ofN a =>
      intro v h
      cases ha : nEval fuel funcs env a with
      | none => simp [rEval, ha] at h
      | some w =>
          simp only [rEval, ha, Option.map_some] at h
          injection h with h
          subst h
          simp [RExpr.shapeOf, nEval_shapeOf a w ha,
            RVal.shape]
  | mkRecord fs =>
      intro v h
      cases hf : evalFields fuel funcs env fs with
      | none => simp [rEval, hf] at h
      | some vs =>
          simp only [rEval, hf, Option.map_some] at h
          injection h with h
          subst h
          simp [RExpr.shapeOf,
            evalFields_shape fs vs hf, RVal.shape]
  | field a name ih =>
      intro v h
      cases ha : rEval fuel funcs env a with
      | none => simp [rEval, ha] at h
      | some val =>
        cases val with
        | ofN w => simp [rEval, ha] at h
        | record fs =>
          cases hl : lookupField fs name with
          | none => simp [rEval, ha, hl] at h
          | some w =>
              simp only [rEval, ha, hl,
                Option.map_some] at h
              injection h with h
              subst h
              have hshape := ih (.record fs) ha
              simp [RExpr.shapeOf, hshape, RVal.shape,
                lookupField_map_shape fs name w hl]

/-- Projection after construction selects the first
    field of the name. -/
theorem rEval_field_mkRecord {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {fs : List (String × NExpr)}
    {vs : List (String × NVal)} {name : String}
    {w : NVal}
    (hf : evalFields fuel funcs env fs = some vs)
    (hl : lookupField vs name = some w) :
    rEval fuel funcs env (.field (.mkRecord fs) name) =
      some (.ofN w) := by
  simp [rEval, hf, hl]

/-- Compiling a field list concatenates the field
    segments, left to right. -/
def compileFields :
    List (String × NExpr) → List CInstr
  | [] => []
  | (_, a) :: rest => compileN a ++ compileFields rest

/-- The shuffle widths for projecting `name` from an
    expression, from its static shape; `(0, 0, 0)`
    for any other shape (unreachable when evaluation
    succeeds, by `rEval_shapeOf`). -/
def RExpr.fieldWidthsOf (a : RExpr) (name : String) :
    Nat × Nat × Nat :=
  match a.shapeOf with
  | some (.record fs) => widthsAround fs name
  | _ => (0, 0, 0)

/-- Compilation: construction concatenates the field
    segments; projection drops the slots above the
    field, parks the field's slots in the
    environment, drops the slots below, and restores
    the field.  All widths come from the static
    shape. -/
def compileR : RExpr → List CInstr
  | .ofN a => compileN a
  | .mkRecord fs => compileFields fs
  | .field a name =>
      compileR a ++
        (List.replicate (a.fieldWidthsOf name).1
            .drop ++
          (List.replicate (a.fieldWidthsOf name).2.1
              (.base .bind) ++
            (List.replicate (a.fieldWidthsOf name).2.2
                .drop ++
              List.replicate (a.fieldWidthsOf name).2.1
                .popEnv)))

/-- Field-list preservation: the compiled field
    segments push exactly the fields' flattened
    slots, environment and frames restored. -/
theorem compileFields_preserves {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (fs : List (String × NExpr))
      (vs : List (String × NVal)),
      evalFields fuel funcs env fs = some vs →
      ∀ (code : List CInstr) (pc : Nat)
        (stack : List Int) (frames : List Frame),
        Seg code pc (compileFields fs) →
        CSteps (compileFuncs funcs)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileFields fs).length, env,
            fieldSlots vs ++ stack, frames⟩
  | [], vs, h => by
      intro code pc stack frames _
      simp only [evalFields] at h
      injection h with h
      subst h
      simpa [compileFields, fieldSlots] using
        CSteps.refl
          (⟨code, pc, env, stack, frames⟩ : CState)
  | (n, a) :: rest, vs, h => by
      intro code pc stack frames hseg
      cases ha : nEval fuel funcs env a with
      | none => simp [evalFields, ha] at h
      | some v =>
          cases hr : evalFields fuel funcs env rest with
          | none => simp [evalFields, ha, hr] at h
          | some ws =>
              simp only [evalFields, ha, hr] at h
              injection h with h
              subst h
              have hsegA : Seg code pc (compileN a) :=
                Seg.append_left _ hseg
              have hsegR :
                  Seg code (pc + (compileN a).length)
                    (compileFields rest) :=
                Seg.append_right _ hseg
              have h1 := compileN_preserves a v ha
                code pc stack frames hsegA
              have h2 := compileFields_preserves rest ws
                hr code (pc + (compileN a).length)
                (nSlots v ++ stack) frames hsegR
              have hsteps := CSteps.trans h1 h2
              have hpc : pc + (compileN a).length +
                  (compileFields rest).length =
                  pc + (compileFields
                    ((n, a) :: rest)).length := by
                simp [compileFields, List.length_append]
                omega
              rw [hpc] at hsteps
              simpa [fieldSlots, List.append_assoc]
                using hsteps

/-- Record preservation: compiled record
    construction/projection placed anywhere steps to
    just past itself with exactly the source value's
    flattened slots pushed and environment/frames
    restored, whenever the source evaluates. -/
theorem compileR_preserves {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (a : RExpr) (v : RVal),
      rEval fuel funcs env a = some v →
      ∀ (code : List CInstr) (pc : Nat)
        (stack : List Int) (frames : List Frame),
        Seg code pc (compileR a) →
        CSteps (compileFuncs funcs)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileR a).length, env,
            rSlots v ++ stack, frames⟩ := by
  intro a
  induction a with
  | ofN a =>
      intro v h code pc stack frames hseg
      cases ha : nEval fuel funcs env a with
      | none => simp [rEval, ha] at h
      | some w =>
          simp only [rEval, ha, Option.map_some] at h
          injection h with h
          subst h
          simpa [compileR, rSlots] using
            compileN_preserves a w ha code pc stack
              frames hseg
  | mkRecord fs =>
      intro v h code pc stack frames hseg
      cases hf : evalFields fuel funcs env fs with
      | none => simp [rEval, hf] at h
      | some vs =>
          simp only [rEval, hf, Option.map_some] at h
          injection h with h
          subst h
          simpa [compileR, rSlots] using
            compileFields_preserves fs vs hf code pc
              stack frames hseg
  | field a name ih =>
      intro v h code pc stack frames hseg
      cases ha : rEval fuel funcs env a with
      | none => simp [rEval, ha] at h
      | some val =>
        cases val with
        | ofN w => simp [rEval, ha] at h
        | record fs =>
          cases hl : lookupField fs name with
          | none => simp [rEval, ha, hl] at h
          | some w =>
              simp only [rEval, ha, hl,
                Option.map_some] at h
              injection h with h
              subst h
              obtain ⟨before, after, hfs, hnone⟩ :=
                lookupField_split fs name w hl
              have hshape := rEval_shapeOf a
                (.record fs) ha
              have hwidths : a.fieldWidthsOf name =
                  (fieldWidths
                      (after.map
                        fun p => (p.1, p.2.shape)),
                    w.shape.width,
                    fieldWidths
                      (before.map
                        fun p => (p.1, p.2.shape))) := by
                have hmap :
                    fs.map (fun p => (p.1, p.2.shape)) =
                      before.map
                          (fun p => (p.1, p.2.shape)) ++
                        (name, w.shape) ::
                          after.map
                            (fun p =>
                              (p.1, p.2.shape)) := by
                  rw [hfs]; simp
                simp [RExpr.fieldWidthsOf, hshape,
                  RVal.shape, hmap,
                  widthsAround_split _ _ _ _
                    (lookupField_map_none before name
                      hnone)]
              have hsegA : Seg code pc (compileR a) :=
                Seg.append_left _ hseg
              have hseg' : Seg code pc
                  (compileR a ++
                    (List.replicate
                        (a.fieldWidthsOf name).1 .drop ++
                      (List.replicate
                          (a.fieldWidthsOf name).2.1
                          (.base .bind) ++
                        (List.replicate
                            (a.fieldWidthsOf name).2.2
                            .drop ++
                          List.replicate
                            (a.fieldWidthsOf name).2.1
                            .popEnv)))) := hseg
              have hsegSh := Seg.append_right _ hseg'
              rw [hwidths] at hsegSh
              dsimp only at hsegSh
              have hseg1 := Seg.append_left
                (List.replicate
                  (fieldWidths
                    (after.map
                      fun p => (p.1, p.2.shape)))
                  .drop) hsegSh
              have hsegRest := Seg.append_right
                (List.replicate w.shape.width
                    (.base .bind) ++
                  (List.replicate
                      (fieldWidths
                        (before.map
                          fun p => (p.1, p.2.shape)))
                      .drop ++
                    List.replicate w.shape.width
                      .popEnv)) hsegSh
              have hseg2 := Seg.append_left
                (List.replicate w.shape.width
                  (.base .bind)) hsegRest
              have hsegRest2 := Seg.append_right
                (List.replicate
                    (fieldWidths
                      (before.map
                        fun p => (p.1, p.2.shape)))
                    .drop ++
                  List.replicate w.shape.width
                    .popEnv) hsegRest
              have hseg3 := Seg.append_left
                (List.replicate
                  (fieldWidths
                    (before.map
                      fun p => (p.1, p.2.shape)))
                  .drop) hsegRest2
              have hseg4 := Seg.append_right
                (List.replicate w.shape.width
                  .popEnv) hsegRest2
              simp only [List.length_replicate] at hseg2 hseg3 hseg4
              have h0 := ih (.record fs) ha code pc stack
                frames hsegA
              have hstack :
                  rSlots (.record fs) ++ stack =
                    fieldSlots after ++
                      (nSlots w ++
                        (fieldSlots before ++
                          stack)) := by
                simp [rSlots, hfs, fieldSlots_split,
                  List.append_assoc]
              rw [hstack] at h0
              have h1 := steps_drops (funcs := compileFuncs funcs)
                (fieldWidths
                  (after.map
                    fun p => (p.1, p.2.shape)))
                (fieldSlots after)
                (fieldSlots_length after)
                code (pc + (compileR a).length) env
                (nSlots w ++ (fieldSlots before ++ stack))
                frames hseg1
              have h2 := steps_binds (funcs := compileFuncs funcs) w.shape.width
                (nSlots w) (nSlots_length w)
                code (pc + (compileR a).length +
                  fieldWidths
                    (after.map
                      fun p => (p.1, p.2.shape)))
                env (fieldSlots before ++ stack) frames
                hseg2
              have h3 := steps_drops (funcs := compileFuncs funcs)
                (fieldWidths
                  (before.map
                    fun p => (p.1, p.2.shape)))
                (fieldSlots before)
                (fieldSlots_length before)
                code (pc + (compileR a).length +
                  fieldWidths
                    (after.map
                      fun p => (p.1, p.2.shape)) +
                  w.shape.width)
                ((nSlots w).reverse ++ env) stack frames
                hseg3
              have h4 := steps_popEnvs (funcs := compileFuncs funcs) w.shape.width
                (nSlots w).reverse
                (by simp [nSlots_length])
                code (pc + (compileR a).length +
                  fieldWidths
                    (after.map
                      fun p => (p.1, p.2.shape)) +
                  w.shape.width +
                  fieldWidths
                    (before.map
                      fun p => (p.1, p.2.shape)))
                env stack frames hseg4
              have hsteps := CSteps.trans h0
                (CSteps.trans h1
                  (CSteps.trans h2
                    (CSteps.trans h3 h4)))
              have hpc : pc + (compileR a).length +
                  fieldWidths
                    (after.map
                      fun p => (p.1, p.2.shape)) +
                  w.shape.width +
                  fieldWidths
                    (before.map
                      fun p => (p.1, p.2.shape)) +
                  w.shape.width =
                  pc + (compileR
                    (.field a name)).length := by
                simp [compileR, hwidths,
                  List.length_append,
                  List.length_replicate]
                omega
              rw [hpc] at hsteps
              simpa [rSlots] using hsteps

/-- Whole-program form: the compiled record program
    steps to a halted state holding exactly the
    source value's flattened slots. -/
theorem compileR_program_halts {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a : RExpr} {v : RVal}
    (h : rEval fuel funcs env a = some v) :
    CSteps (compileFuncs funcs)
      ⟨compileR a, 0, env, [], []⟩
      ⟨compileR a, (compileR a).length, env,
        rSlots v, []⟩ ∧
    cStep (compileFuncs funcs)
      ⟨compileR a, (compileR a).length, env,
        rSlots v, []⟩ = none := by
  constructor
  · have hsteps := compileR_preserves a v h
      (compileR a) 0 [] [] (Seg.self _)
    simpa using hsteps
  · simp [cStep]

-- A record `{point: (3, 4), n: fact 5}`: projection
-- to a pair field, projection to an integer field,
-- first-match on a duplicate name, source and
-- machine agreeing via `compileR_program_halts`.
example :
    rEval 100 factFuncs []
        (.field
          (.mkRecord
            [("point",
              .mkPair (.ofC (.base (.lit 3)))
                (.ofC (.base (.lit 4)))),
             ("n", .ofC (.call 0 (.lit 5)))])
          "point") =
      some (.ofN (.pair (.int 3) (.int 4))) := by
  decide

example :
    rEval 100 factFuncs []
        (.field
          (.mkRecord
            [("point",
              .mkPair (.ofC (.base (.lit 3)))
                (.ofC (.base (.lit 4)))),
             ("n", .ofC (.call 0 (.lit 5)))])
          "n") =
      some (.ofN (.int 120)) := by decide

example :
    rEval 100 factFuncs []
        (.field
          (.mkRecord
            [("x", .ofC (.base (.lit 1))),
             ("x", .ofC (.base (.lit 2)))])
          "x") =
      some (.ofN (.int 1)) := by decide

example :
    CSteps (compileFuncs factFuncs)
      ⟨compileR
          (.field
            (.mkRecord
              [("point",
                .mkPair (.ofC (.base (.lit 3)))
                  (.ofC (.base (.lit 4)))),
               ("n", .ofC (.call 0 (.lit 5)))])
            "point"),
        0, [], [], []⟩
      ⟨compileR
          (.field
            (.mkRecord
              [("point",
                .mkPair (.ofC (.base (.lit 3)))
                  (.ofC (.base (.lit 4)))),
               ("n", .ofC (.call 0 (.lit 5)))])
            "point"),
        (compileR
          (.field
            (.mkRecord
              [("point",
                .mkPair (.ofC (.base (.lit 3)))
                  (.ofC (.base (.lit 4)))),
               ("n", .ofC (.call 0 (.lit 5)))])
            "point")).length,
        [], [4, 3], []⟩ :=
  (compileR_program_halts (fuel := 100)
    (funcs := factFuncs) (env := [])
    (a := .field
      (.mkRecord
        [("point",
          .mkPair (.ofC (.base (.lit 3)))
            (.ofC (.base (.lit 4)))),
         ("n", .ofC (.call 0 (.lit 5)))])
      "point")
    (v := .ofN (.pair (.int 3) (.int 4)))
    (by decide)).1


/- Deep record aggregate flattening (records inside
   records at any depth).

   The record layer above closes "no records" at one
   level: fields are nested pairs.  This layer closes
   its stated gap -- no records inside records -- by
   making the record layer recursive: a field value
   may itself be a record, at any depth, and a field
   expression may construct or project such records.
   The layout discipline is unchanged: a record value
   occupies the concatenation of its fields'
   flattened slots, recursively, with no heap cell,
   header or field-name table at run time; the static
   shape of the expression fixes every shuffle width
   at compile time, and named projection is the same
   static shuffle (drop above, park the field, drop
   below, restore), now selecting a field of any
   shape, record fields included.  Duplicate field
   names resolve to the first field at source level
   and in the shape alike.  No new machine
   instruction; the proof composes `compileN_preserves`
   for the leaves, so a leaf may be a branch, loop,
   recursive call or nested pair, and projections
   compose at any depth.

   Proved for every deep record expression, function
   table, environment, stack, frame stack and code
   placement: if the source evaluates to `v` within
   its fuel, the compiled segment steps to just past
   itself with exactly `dSlots v` pushed and
   environment/frames restored
   (`compileD_preserves`); whole programs halt
   holding those slots (`compileD_program_halts`),
   shape soundness ties evaluation to the static
   shape (`dEval_shapeOf`), the slot count law
   (`dSlots_length`) ties widths to the run-time
   layout, and projection after construction is a
   beta law (`dEval_field_mkRecord`).  Honest scope:
   records over nested pairs of mathematical
   integers at any depth -- no heap aggregates,
   arrays, sums, closures or FFI, field names are
   static, and the C++ emitter's aggregate lowering
   is outside; this is not a verified compiler and
   not a whole-language claim.  Sources: Leroy,
   "Formal Verification of a Realistic Compiler",
   CACM 52(7), 2009 (simulation/preservation
   discipline); Appel, *Modern Compiler
   Implementation*, 1998 (record layout as field
   offsets in frames); MLton's tuple flattening
   (mlton.org: aggregates flattened to concatenated
   component representations, selects becoming slot
   offsets).  The model and proofs are this
   project's own. -/

/- Static shape of a deep record value: a nested
    aggregate, or a record of named deep shapes.
    The field list is its own inductive so the
    recursion stays structural. -/
mutual
inductive DShape where
  | ofN (s : NShape)
  | record (fields : DShapeFields)
  deriving DecidableEq, Repr
inductive DShapeFields where
  | nil
  | cons (name : String) (s : DShape)
      (rest : DShapeFields)
  deriving DecidableEq, Repr
end

/- Stack slots a value of this shape occupies: the
    flattened width, recursively. -/
mutual
def DShape.width : DShape → Nat
  | .ofN s => s.width
  | .record fs => fs.width
def DShapeFields.width : DShapeFields → Nat
  | .nil => 0
  | .cons _ s rest => s.width + rest.width
end

/- Deep record values: a nested aggregate, or a
    record of named deep values at any depth. -/
mutual
inductive DVal where
  | ofN (v : NVal)
  | record (fields : DValFields)
  deriving DecidableEq, Repr
inductive DValFields where
  | nil
  | cons (name : String) (v : DVal)
      (rest : DValFields)
  deriving DecidableEq, Repr
end

/- The shape of a deep record value. -/
mutual
def DVal.shape : DVal → DShape
  | .ofN v => .ofN v.shape
  | .record fs => .record fs.shape
def DValFields.shape : DValFields → DShapeFields
  | .nil => .nil
  | .cons n v rest => .cons n v.shape rest.shape
end

/- Flattened stack layout of a deep record value:
    the last field's slots on top, recursively, as
    left-to-right construction leaves them. -/
mutual
def dSlots : DVal → List Int
  | .ofN v => nSlots v
  | .record fs => dFieldSlots fs
def dFieldSlots : DValFields → List Int
  | .nil => []
  | .cons _ v rest => dFieldSlots rest ++ dSlots v
end

/- The slot count of a deep value is its shape's
    width, at any depth. -/
mutual
theorem dSlots_length : ∀ v : DVal,
    (dSlots v).length = v.shape.width
  | .ofN v => by
      simp [dSlots, DVal.shape, DShape.width,
        nSlots_length]
  | .record fs => by
      simp [dSlots, DVal.shape, DShape.width,
        dFieldSlots_length fs]
theorem dFieldSlots_length : ∀ fs : DValFields,
    (dFieldSlots fs).length = fs.shape.width
  | .nil => rfl
  | .cons _ v rest => by
      simp [dFieldSlots, DValFields.shape,
        DShapeFields.width, List.length_append,
        dSlots_length v, dFieldSlots_length rest,
        Nat.add_comm]
end

/-- Concatenating field lists, values and shapes
    alike. -/
def appendDValFields :
    DValFields → DValFields → DValFields
  | .nil, b => b
  | .cons n v rest, b =>
      .cons n v (appendDValFields rest b)

def appendDShapeFields :
    DShapeFields → DShapeFields → DShapeFields
  | .nil, b => b
  | .cons n s rest, b =>
      .cons n s (appendDShapeFields rest b)

/-- Slots of a concatenated field list: the second
    list's slots on top of the first's. -/
theorem dFieldSlots_append :
    ∀ a b : DValFields,
      dFieldSlots (appendDValFields a b) =
        dFieldSlots b ++ dFieldSlots a
  | .nil, _ => by simp [appendDValFields, dFieldSlots]
  | .cons _ v rest, b => by
      simp [appendDValFields, dFieldSlots,
        dFieldSlots_append rest b, List.append_assoc]

/-- The shape of a concatenated field list is the
    concatenation of the shapes. -/
theorem DValFields.shape_append :
    ∀ a b : DValFields,
      (appendDValFields a b).shape =
        appendDShapeFields a.shape b.shape
  | .nil, _ => rfl
  | .cons _ _ rest, b => by
      simp [appendDValFields, appendDShapeFields,
        DValFields.shape,
        DValFields.shape_append rest b]

/-- First-match field lookup, at source level and in
    shapes alike. -/
def lookupDVal : DValFields → String → Option DVal
  | .nil, _ => none
  | .cons n v rest, name =>
      if n = name then some v
      else lookupDVal rest name

def lookupDShape :
    DShapeFields → String → Option DShape
  | .nil, _ => none
  | .cons n s rest, name =>
      if n = name then some s
      else lookupDShape rest name

/-- A successful lookup splits the field list around
    the selected field, with no earlier field of the
    same name. -/
theorem lookupDVal_split :
    ∀ (fs : DValFields) (name : String) (v : DVal),
      lookupDVal fs name = some v →
      ∃ before after,
        fs = appendDValFields before
          (.cons name v after) ∧
        lookupDVal before name = none
  | .nil, _, _, h => by simp [lookupDVal] at h
  | .cons n w rest, name, v, h => by
      by_cases hn : n = name
      · subst hn
        simp only [lookupDVal, if_pos rfl] at h
        injection h with h
        subst h
        exact ⟨.nil, rest, rfl, rfl⟩
      · simp only [lookupDVal, if_neg hn] at h
        obtain ⟨before, after, hfs, hnone⟩ :=
          lookupDVal_split rest name v h
        refine ⟨.cons n w before, after, ?_, ?_⟩
        · simp [appendDValFields, hfs]
        · simp [lookupDVal, hn, hnone]

/-- Looking up a name in the shape of a field list
    gives the selected value's shape. -/
theorem lookupDShape_shape :
    ∀ (fs : DValFields) (name : String) (v : DVal),
      lookupDVal fs name = some v →
      lookupDShape fs.shape name = some v.shape
  | .nil, _, _, h => by simp [lookupDVal] at h
  | .cons n w rest, name, v, h => by
      by_cases hn : n = name
      · subst hn
        simp only [lookupDVal, if_pos rfl] at h
        injection h with h
        subst h
        simp [DValFields.shape, lookupDShape]
      · simp only [lookupDVal, if_neg hn] at h
        simp [DValFields.shape, lookupDShape, hn,
          lookupDShape_shape rest name v h]

/-- A name absent from a field list is absent from
    its shape. -/
theorem lookupDShape_shape_none :
    ∀ (fs : DValFields) (name : String),
      lookupDVal fs name = none →
      lookupDShape fs.shape name = none
  | .nil, _, _ => rfl
  | .cons n _ rest, name, h => by
      by_cases hn : n = name
      · subst hn
        simp [lookupDVal] at h
      · simp only [lookupDVal, if_neg hn] at h
        simp [DValFields.shape, lookupDShape, hn,
          lookupDShape_shape_none rest name h]

/-- The shuffle widths for projecting `name` from a
    record shape: width above the field, the
    field's width, width below it; `(0, 0, 0)` when
    absent. -/
def widthsAroundD :
    DShapeFields → String → Nat × Nat × Nat
  | .nil, _ => (0, 0, 0)
  | .cons n s rest, name =>
      if n = name then (rest.width, s.width, 0)
      else
        let (a, w, b) := widthsAroundD rest name
        (a, w, b + s.width)

/-- The shuffle widths around the first field of a
    name are the widths of the fields after it, of
    the field, and of the fields before it. -/
theorem widthsAroundD_split :
    ∀ (before after : DShapeFields) (name : String)
      (s : DShape),
      lookupDShape before name = none →
      widthsAroundD
          (appendDShapeFields before
            (.cons name s after)) name =
        (after.width, s.width, before.width)
  | .nil, after, name, s, _ => by
      simp [appendDShapeFields, widthsAroundD,
        DShapeFields.width]
  | .cons n t rest, after, name, s, h => by
      by_cases hn : n = name
      · subst hn
        simp [lookupDShape] at h
      · simp only [lookupDShape, if_neg hn] at h
        simp [appendDShapeFields, widthsAroundD, hn,
          widthsAroundD_split rest after name s h,
          DShapeFields.width, Nat.add_comm]

/- Deep record expressions: a nested aggregate, a
    record construction from deep fields, and named
    field projection at any depth. -/
mutual
inductive DExpr where
  | ofN (a : NExpr)
  | mkRecord (fields : DExprFields)
  | field (a : DExpr) (name : String)
  deriving DecidableEq, Repr
inductive DExprFields where
  | nil
  | cons (name : String) (a : DExpr)
      (rest : DExprFields)
  deriving DecidableEq, Repr
end

/- Source evaluation; `none` on fuel exhaustion,
    projecting a non-record, or an absent field.
    Fields evaluate left to right. -/
mutual
def dEval (fuel : Nat) (funcs : List CExpr)
    (env : List Int) : DExpr → Option DVal
  | .ofN a => (nEval fuel funcs env a).map .ofN
  | .mkRecord fs =>
      (evalDFields fuel funcs env fs).map .record
  | .field a name =>
      match dEval fuel funcs env a with
      | some (.record fs) => lookupDVal fs name
      | _ => none
def evalDFields (fuel : Nat) (funcs : List CExpr)
    (env : List Int) :
    DExprFields → Option DValFields
  | .nil => some .nil
  | .cons n a rest =>
      match dEval fuel funcs env a,
          evalDFields fuel funcs env rest with
      | some v, some vs => some (.cons n v vs)
      | _, _ => none
end

/- The static shape of a deep record expression;
    `none` when projecting a non-record shape or an
    absent field. -/
mutual
def DExpr.shapeOf : DExpr → Option DShape
  | .ofN a => a.shapeOf.map .ofN
  | .mkRecord fs => fs.shapeOf.map .record
  | .field a name =>
      match a.shapeOf with
      | some (.record fs) => lookupDShape fs name
      | _ => none
def DExprFields.shapeOf :
    DExprFields → Option DShapeFields
  | .nil => some .nil
  | .cons n a rest =>
      match a.shapeOf, rest.shapeOf with
      | some s, some ss => some (.cons n s ss)
      | _, _ => none
end

/- Shape soundness: a successful evaluation's value
    shape is exactly the expression's static shape,
    so compile-time shuffle widths match run-time
    slot counts at any depth. -/
mutual
theorem dEval_shapeOf {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (a : DExpr) (v : DVal),
      dEval fuel funcs env a = some v →
      a.shapeOf = some v.shape
  | .ofN a, v, h => by
      cases ha : nEval fuel funcs env a with
      | none => simp [dEval, ha] at h
      | some w =>
          simp only [dEval, ha, Option.map_some] at h
          injection h with h
          subst h
          simp [DExpr.shapeOf, nEval_shapeOf a w ha,
            DVal.shape]
  | .mkRecord fs, v, h => by
      cases hf : evalDFields fuel funcs env fs with
      | none => simp [dEval, hf] at h
      | some vs =>
          simp only [dEval, hf, Option.map_some] at h
          injection h with h
          subst h
          simp [DExpr.shapeOf,
            evalDFields_shape fs vs hf, DVal.shape]
  | .field a name, v, h => by
      cases ha : dEval fuel funcs env a with
      | none => simp [dEval, ha] at h
      | some val =>
        cases val with
        | ofN w => simp [dEval, ha] at h
        | record fs =>
          cases hl : lookupDVal fs name with
          | none => simp [dEval, ha, hl] at h
          | some w =>
              simp only [dEval, ha, hl] at h
              injection h with h
              subst h
              have hshape :=
                dEval_shapeOf a (.record fs) ha
              simp [DExpr.shapeOf, hshape, DVal.shape,
                lookupDShape_shape fs name w hl]
theorem evalDFields_shape {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (fs : DExprFields) (vs : DValFields),
      evalDFields fuel funcs env fs = some vs →
      fs.shapeOf = some vs.shape
  | .nil, vs, h => by
      simp only [evalDFields] at h
      injection h with h
      subst h
      rfl
  | .cons n a rest, vs, h => by
      cases ha : dEval fuel funcs env a with
      | none => simp [evalDFields, ha] at h
      | some v =>
          cases hr :
              evalDFields fuel funcs env rest with
          | none => simp [evalDFields, ha, hr] at h
          | some ws =>
              simp only [evalDFields, ha, hr] at h
              injection h with h
              subst h
              simp [DExprFields.shapeOf,
                dEval_shapeOf a v ha,
                evalDFields_shape rest ws hr,
                DValFields.shape]
end

/-- Projection after construction selects the first
    field of the name, record fields included. -/
theorem dEval_field_mkRecord {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {fs : DExprFields} {vs : DValFields}
    {name : String} {w : DVal}
    (hf : evalDFields fuel funcs env fs = some vs)
    (hl : lookupDVal vs name = some w) :
    dEval fuel funcs env (.field (.mkRecord fs) name) =
      some w := by
  simp [dEval, hf, hl]

/-- The shuffle widths for projecting `name` from an
    expression, from its static shape; `(0, 0, 0)`
    for any other shape (unreachable when evaluation
    succeeds, by `dEval_shapeOf`). -/
def DExpr.fieldWidthsOf (a : DExpr) (name : String) :
    Nat × Nat × Nat :=
  match a.shapeOf with
  | some (.record fs) => widthsAroundD fs name
  | _ => (0, 0, 0)

/- Compilation: construction concatenates the field
    segments left to right; projection drops the
    slots above the field, parks the field's slots
    in the environment, drops the slots below, and
    restores the field.  All widths come from the
    static shape. -/
mutual
def compileD : DExpr → List CInstr
  | .ofN a => compileN a
  | .mkRecord fs => compileDFields fs
  | .field a name =>
      compileD a ++
        (List.replicate (a.fieldWidthsOf name).1
            .drop ++
          (List.replicate (a.fieldWidthsOf name).2.1
              (.base .bind) ++
            (List.replicate (a.fieldWidthsOf name).2.2
                .drop ++
              List.replicate (a.fieldWidthsOf name).2.1
                .popEnv)))
def compileDFields : DExprFields → List CInstr
  | .nil => []
  | .cons _ a rest =>
      compileD a ++ compileDFields rest
end


/- Deep record preservation: compiled construction
    and projection at any depth, placed anywhere,
    step to just past themselves with exactly the
    source value's flattened slots pushed and
    environment/frames restored, whenever the source
    evaluates. -/
mutual
theorem compileD_preserves {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (a : DExpr) (v : DVal),
      dEval fuel funcs env a = some v →
      ∀ (code : List CInstr) (pc : Nat)
        (stack : List Int) (frames : List Frame),
        Seg code pc (compileD a) →
        CSteps (compileFuncs funcs)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileD a).length, env,
            dSlots v ++ stack, frames⟩
  | .ofN a, v, h => by
      intro code pc stack frames hseg
      cases ha : nEval fuel funcs env a with
      | none => simp [dEval, ha] at h
      | some w =>
          simp only [dEval, ha, Option.map_some] at h
          injection h with h
          subst h
          simpa [compileD, dSlots] using
            compileN_preserves a w ha code pc stack
              frames hseg
  | .mkRecord fs, v, h => by
      intro code pc stack frames hseg
      cases hf : evalDFields fuel funcs env fs with
      | none => simp [dEval, hf] at h
      | some vs =>
          simp only [dEval, hf, Option.map_some] at h
          injection h with h
          subst h
          simpa [compileD, dSlots] using
            compileDFields_preserves fs vs hf code pc
              stack frames hseg
  | .field a name, v, h => by
      intro code pc stack frames hseg
      cases ha : dEval fuel funcs env a with
      | none => simp [dEval, ha] at h
      | some val =>
        cases val with
        | ofN w => simp [dEval, ha] at h
        | record fs =>
          cases hl : lookupDVal fs name with
          | none => simp [dEval, ha, hl] at h
          | some w =>
              simp only [dEval, ha, hl] at h
              injection h with h
              subst h
              obtain ⟨before, after, hfs, hnone⟩ :=
                lookupDVal_split fs name w hl
              have hshape :=
                dEval_shapeOf a (.record fs) ha
              have hwidths : a.fieldWidthsOf name =
                  (after.shape.width, w.shape.width,
                    before.shape.width) := by
                simp [DExpr.fieldWidthsOf, hshape,
                  DVal.shape, hfs,
                  DValFields.shape_append,
                  DValFields.shape,
                  widthsAroundD_split _ _ _ _
                    (lookupDShape_shape_none before
                      name hnone)]
              have hsegA : Seg code pc (compileD a) :=
                Seg.append_left _ hseg
              have hseg' : Seg code pc
                  (compileD a ++
                    (List.replicate
                        (a.fieldWidthsOf name).1
                        .drop ++
                      (List.replicate
                          (a.fieldWidthsOf name).2.1
                          (.base .bind) ++
                        (List.replicate
                            (a.fieldWidthsOf name).2.2
                            .drop ++
                          List.replicate
                            (a.fieldWidthsOf name).2.1
                            .popEnv)))) := hseg
              have hsegSh := Seg.append_right _ hseg'
              rw [hwidths] at hsegSh
              dsimp only at hsegSh
              have hseg1 := Seg.append_left
                (List.replicate after.shape.width
                  .drop) hsegSh
              have hsegRest := Seg.append_right
                (List.replicate w.shape.width
                    (.base .bind) ++
                  (List.replicate before.shape.width
                      .drop ++
                    List.replicate w.shape.width
                      .popEnv)) hsegSh
              have hseg2 := Seg.append_left
                (List.replicate w.shape.width
                  (.base .bind)) hsegRest
              have hsegRest2 := Seg.append_right
                (List.replicate before.shape.width
                    .drop ++
                  List.replicate w.shape.width
                    .popEnv) hsegRest
              have hseg3 := Seg.append_left
                (List.replicate before.shape.width
                  .drop) hsegRest2
              have hseg4 := Seg.append_right
                (List.replicate w.shape.width
                  .popEnv) hsegRest2
              simp only [List.length_replicate] at hseg2 hseg3 hseg4
              have h0 := compileD_preserves a
                  (.record fs) ha code pc stack
                  frames hsegA
              have hstack :
                  dSlots (.record fs) ++ stack =
                    dFieldSlots after ++
                      (dSlots w ++
                        (dFieldSlots before ++
                          stack)) := by
                simp [dSlots, hfs, dFieldSlots_append,
                  dFieldSlots, List.append_assoc]
              rw [hstack] at h0
              have h1 := steps_drops
                (funcs := compileFuncs funcs)
                after.shape.width (dFieldSlots after)
                (dFieldSlots_length after)
                code (pc + (compileD a).length) env
                (dSlots w ++
                  (dFieldSlots before ++ stack))
                frames hseg1
              have h2 := steps_binds
                (funcs := compileFuncs funcs)
                w.shape.width (dSlots w)
                (dSlots_length w)
                code (pc + (compileD a).length +
                  after.shape.width)
                env (dFieldSlots before ++ stack)
                frames hseg2
              have h3 := steps_drops
                (funcs := compileFuncs funcs)
                before.shape.width (dFieldSlots before)
                (dFieldSlots_length before)
                code (pc + (compileD a).length +
                  after.shape.width + w.shape.width)
                ((dSlots w).reverse ++ env) stack
                frames hseg3
              have h4 := steps_popEnvs
                (funcs := compileFuncs funcs)
                w.shape.width (dSlots w).reverse
                (by simp [dSlots_length])
                code (pc + (compileD a).length +
                  after.shape.width + w.shape.width +
                  before.shape.width)
                env stack frames hseg4
              have hsteps := CSteps.trans h0
                (CSteps.trans h1
                  (CSteps.trans h2
                    (CSteps.trans h3 h4)))
              have hpc : pc + (compileD a).length +
                  after.shape.width + w.shape.width +
                  before.shape.width + w.shape.width =
                  pc + (compileD
                    (.field a name)).length := by
                simp [compileD, hwidths,
                  List.length_append,
                  List.length_replicate]
                omega
              rw [hpc] at hsteps
              simpa using hsteps
theorem compileDFields_preserves {fuel : Nat}
    {funcs : List CExpr} {env : List Int} :
    ∀ (fs : DExprFields) (vs : DValFields),
      evalDFields fuel funcs env fs = some vs →
      ∀ (code : List CInstr) (pc : Nat)
        (stack : List Int) (frames : List Frame),
        Seg code pc (compileDFields fs) →
        CSteps (compileFuncs funcs)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileDFields fs).length, env,
            dFieldSlots vs ++ stack, frames⟩
  | .nil, vs, h => by
      intro code pc stack frames _
      simp only [evalDFields] at h
      injection h with h
      subst h
      simpa [compileDFields, dFieldSlots] using
        CSteps.refl
          (⟨code, pc, env, stack, frames⟩ : CState)
  | .cons n a rest, vs, h => by
      intro code pc stack frames hseg
      cases ha : dEval fuel funcs env a with
      | none => simp [evalDFields, ha] at h
      | some v =>
          cases hr :
              evalDFields fuel funcs env rest with
          | none => simp [evalDFields, ha, hr] at h
          | some ws =>
              simp only [evalDFields, ha, hr] at h
              injection h with h
              subst h
              have hsegA : Seg code pc (compileD a) :=
                Seg.append_left _ hseg
              have hsegR :
                  Seg code (pc + (compileD a).length)
                    (compileDFields rest) :=
                Seg.append_right _ hseg
              have h1 := compileD_preserves a v ha
                code pc stack frames hsegA
              have h2 := compileDFields_preserves rest
                ws hr code (pc + (compileD a).length)
                (dSlots v ++ stack) frames hsegR
              have hsteps := CSteps.trans h1 h2
              have hpc : pc + (compileD a).length +
                  (compileDFields rest).length =
                  pc + (compileDFields
                    (.cons n a rest)).length := by
                simp [compileDFields,
                  List.length_append]
                omega
              rw [hpc] at hsteps
              simpa [dFieldSlots, List.append_assoc]
                using hsteps
end

/-- Whole-program form: the compiled deep record
    program steps to a halted state holding exactly
    the source value's flattened slots. -/
theorem compileD_program_halts {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a : DExpr} {v : DVal}
    (h : dEval fuel funcs env a = some v) :
    CSteps (compileFuncs funcs)
      ⟨compileD a, 0, env, [], []⟩
      ⟨compileD a, (compileD a).length, env,
        dSlots v, []⟩ ∧
    cStep (compileFuncs funcs)
      ⟨compileD a, (compileD a).length, env,
        dSlots v, []⟩ = none := by
  constructor
  · have hsteps := compileD_preserves a v h
      (compileD a) 0 [] [] (Seg.self _)
    simpa using hsteps
  · simp [cStep]

-- A record inside a record,
-- `{outer: {inner: (3, 4), n: fact 5}, tag: 7}`:
-- projecting the inner record, then its pair
-- field, source and machine agreeing via
-- `compileD_program_halts`.
example :
    dEval 100 factFuncs []
        (.field
          (.field
            (.mkRecord
              (.cons "outer"
                (.mkRecord
                  (.cons "inner"
                    (.ofN (.mkPair
                      (.ofC (.base (.lit 3)))
                      (.ofC (.base (.lit 4)))))
                    (.cons "n"
                      (.ofN (.ofC (.call 0 (.lit 5))))
                      .nil)))
                (.cons "tag"
                  (.ofN (.ofC (.base (.lit 7))))
                  .nil)))
            "outer")
          "inner") =
      some (.ofN (.pair (.int 3) (.int 4))) := by
  decide

example :
    dEval 100 factFuncs []
        (.field
          (.field
            (.mkRecord
              (.cons "outer"
                (.mkRecord
                  (.cons "inner"
                    (.ofN (.mkPair
                      (.ofC (.base (.lit 3)))
                      (.ofC (.base (.lit 4)))))
                    (.cons "n"
                      (.ofN (.ofC (.call 0 (.lit 5))))
                      .nil)))
                (.cons "tag"
                  (.ofN (.ofC (.base (.lit 7))))
                  .nil)))
            "outer")
          "n") =
      some (.ofN (.int 120)) := by decide

example :
    dSlots (.ofN (.pair (.int 3) (.int 4))) =
      [4, 3] := rfl

/- ── Sum/variant aggregates over deep records ──
   A sum value is a tag slot on top, zero padding,
   then the payload's flattened slots: both sides
   occupy the same width, `1 + max` of the payload
   widths, so a sum nested in a record or another
   sum has a static layout.  Construction knows the
   other side's shape (the variant type), case
   dispatch is the compare-and-jump already in the
   machine, and each branch runs with the payload
   slots bound in the environment.  No new machine
   instruction.  Honest scope: payloads are deep
   records/sums over the control-flow/call
   fragment; heap aggregates, arrays, closures and
   FFI are outside, and the C++ emitter's variant
   lowering is not linked here.  Sources: Leroy,
   "Formal Verification of a Realistic Compiler",
   CACM 52(7), 2009 (simulation discipline);
   Appel, *Modern Compiler Implementation*, 1998
   (tagged unions as tag plus padded payload);
   MLton's representation flattening (mlton.org).
   The model and proofs are this project's own. -/

/-- Static shape of a sum-layer value: a deep
    record, or a sum of two sum-layer shapes. -/
inductive VShape where
  | ofD (s : DShape)
  | sum (l r : VShape)
  deriving DecidableEq, Repr

/-- Stack slots a value of this shape occupies:
    tag plus the wider payload, recursively. -/
def VShape.width : VShape → Nat
  | .ofD s => s.width
  | .sum l r => 1 + max l.width r.width

/-- Sum-layer values.  Construction carries the
    other side's shape, as a variant construction
    knows its enum type, so every value has a
    definite shape. -/
inductive VVal where
  | ofD (v : DVal)
  | inl (other : VShape) (v : VVal)
  | inr (other : VShape) (v : VVal)
  deriving DecidableEq, Repr

/-- The shape of a sum-layer value. -/
def VVal.shape : VVal → VShape
  | .ofD v => .ofD v.shape
  | .inl other v => .sum v.shape other
  | .inr other v => .sum other v.shape

/-- Flattened stack layout: tag on top (`0` left,
    `1` right), then zero padding up to the wider
    payload width, then the payload's slots. -/
def vSlots : VVal → List Int
  | .ofD v => dSlots v
  | .inl other v =>
      0 :: (List.replicate
        (max v.shape.width other.width -
          v.shape.width) 0 ++ vSlots v)
  | .inr other v =>
      1 :: (List.replicate
        (max v.shape.width other.width -
          v.shape.width) 0 ++ vSlots v)

/-- The slot count of a sum-layer value is its
    shape's width: padding makes both sides the
    same size. -/
theorem vSlots_length : ∀ v : VVal,
    (vSlots v).length = v.shape.width
  | .ofD v => by
      simp [vSlots, VVal.shape, VShape.width,
        dSlots_length]
  | .inl other v => by
      simp [vSlots, VVal.shape, VShape.width,
        vSlots_length v]
      omega
  | .inr other v => by
      simp [vSlots, VVal.shape, VShape.width,
        vSlots_length v]
      omega

/-- Sum-layer expressions: a deep record, left or
    right construction against a known other side,
    and case dispatch.  A branch runs with the
    payload's slots bound in the environment,
    reversed, as `bind` leaves them. -/
inductive VExpr where
  | ofD (a : DExpr)
  | inl (other : VShape) (a : VExpr)
  | inr (other : VShape) (a : VExpr)
  | case (a l r : VExpr)
  deriving DecidableEq, Repr

/-- Source evaluation; `none` on fuel exhaustion
    in a leaf, or casing a non-sum value. -/
def vEval (fuel : Nat) (funcs : List CExpr)
    (env : List Int) : VExpr → Option VVal
  | .ofD a => (dEval fuel funcs env a).map .ofD
  | .inl other a =>
      (vEval fuel funcs env a).map (.inl other)
  | .inr other a =>
      (vEval fuel funcs env a).map (.inr other)
  | .case a l r =>
      match vEval fuel funcs env a with
      | some (.inl _ v) =>
          vEval fuel funcs
            ((vSlots v).reverse ++ env) l
      | some (.inr _ v) =>
          vEval fuel funcs
            ((vSlots v).reverse ++ env) r
      | _ => none

/-- The static shape of a sum-layer expression;
    `none` when casing a non-sum shape or when the
    branches disagree on shape. -/
def VExpr.shapeOf : VExpr → Option VShape
  | .ofD a => a.shapeOf.map .ofD
  | .inl other a =>
      a.shapeOf.map (fun s => .sum s other)
  | .inr other a =>
      a.shapeOf.map (fun s => .sum other s)
  | .case a l r =>
      match a.shapeOf, l.shapeOf, r.shapeOf with
      | some (.sum _ _), some s, some t =>
          if s = t then some s else none
      | _, _, _ => none

/-- Inverting a case shape: the scrutinee is a sum
    and both branches have the case's shape. -/
theorem VExpr.shapeOf_case_inv {a l r : VExpr}
    {s : VShape}
    (h : (VExpr.case a l r).shapeOf = some s) :
    ∃ x y, a.shapeOf = some (.sum x y) ∧
      l.shapeOf = some s ∧ r.shapeOf = some s := by
  cases hsa : a.shapeOf with
  | none => simp [VExpr.shapeOf, hsa] at h
  | some sh =>
      cases sh with
      | ofD d => simp [VExpr.shapeOf, hsa] at h
      | sum x y =>
          cases hsl : l.shapeOf with
          | none =>
              simp [VExpr.shapeOf, hsa, hsl] at h
          | some t =>
              cases hsr : r.shapeOf with
              | none =>
                  simp [VExpr.shapeOf, hsa, hsl,
                    hsr] at h
              | some u =>
                  by_cases htu : t = u
                  · subst htu
                    simp [VExpr.shapeOf, hsa, hsl,
                      hsr] at h
                    exact ⟨x, y, rfl,
                      congrArg some h,
                      congrArg some h⟩
                  · simp [VExpr.shapeOf, hsa, hsl,
                      hsr, htu] at h

/-- Shape soundness under a static shape: a
    well-shaped expression that evaluates produces
    a value of exactly that shape, so compile-time
    padding and dispatch widths match run-time
    slot counts. -/
theorem vEval_shapeOf {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (a : VExpr) (s : VShape)
      (v : VVal),
      a.shapeOf = some s →
      vEval fuel funcs env a = some v →
      v.shape = s
  | env, .ofD a, s, v, hs, h => by
      cases hd : dEval fuel funcs env a with
      | none => simp [vEval, hd] at h
      | some w =>
          simp only [vEval, hd, Option.map_some] at h
          injection h with h
          subst h
          have hshape := dEval_shapeOf a w hd
          simp [VExpr.shapeOf, hshape] at hs
          exact hs
  | env, .inl other a, s, v, hs, h => by
      cases ha : vEval fuel funcs env a with
      | none => simp [vEval, ha] at h
      | some w =>
          simp only [vEval, ha, Option.map_some] at h
          injection h with h
          subst h
          cases hsa : a.shapeOf with
          | none => simp [VExpr.shapeOf, hsa] at hs
          | some t =>
              simp only [VExpr.shapeOf, hsa,
                Option.map_some] at hs
              injection hs with hs
              have hw := vEval_shapeOf env a t w hsa ha
              simp [VVal.shape, hw, ← hs]
  | env, .inr other a, s, v, hs, h => by
      cases ha : vEval fuel funcs env a with
      | none => simp [vEval, ha] at h
      | some w =>
          simp only [vEval, ha, Option.map_some] at h
          injection h with h
          subst h
          cases hsa : a.shapeOf with
          | none => simp [VExpr.shapeOf, hsa] at hs
          | some t =>
              simp only [VExpr.shapeOf, hsa,
                Option.map_some] at hs
              injection hs with hs
              have hw := vEval_shapeOf env a t w hsa ha
              simp [VVal.shape, hw, ← hs]
  | env, .case a l r, s, v, hs, h => by
      obtain ⟨x, y, hsa, hsl, hsr⟩ :=
        VExpr.shapeOf_case_inv hs
      cases ha : vEval fuel funcs env a with
      | none => simp [vEval, ha] at h
      | some val =>
          cases val with
          | ofD w =>
              have hw := vEval_shapeOf env a
                (.sum x y) (.ofD w) hsa ha
              simp [VVal.shape] at hw
          | inl other w =>
              simp only [vEval, ha] at h
              exact vEval_shapeOf
                ((vSlots w).reverse ++ env) l s v
                hsl h
          | inr other w =>
              simp only [vEval, ha] at h
              exact vEval_shapeOf
                ((vSlots w).reverse ++ env) r s v
                hsr h

/-- Case after left construction runs the left
    branch with the payload bound. -/
theorem vEval_case_inl {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {other : VShape} {a l r : VExpr} {w : VVal}
    (ha : vEval fuel funcs env a = some w) :
    vEval fuel funcs env
        (.case (.inl other a) l r) =
      vEval fuel funcs
        ((vSlots w).reverse ++ env) l := by
  simp [vEval, ha]

/-- Case after right construction runs the right
    branch with the payload bound. -/
theorem vEval_case_inr {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {other : VShape} {a l r : VExpr} {w : VVal}
    (ha : vEval fuel funcs env a = some w) :
    vEval fuel funcs env
        (.case (.inr other a) l r) =
      vEval fuel funcs
        ((vSlots w).reverse ++ env) r := by
  simp [vEval, ha]

/-- Padding a construction needs, from the static
    shape: the wider payload width minus this
    side's width. -/
def VExpr.padOf (a : VExpr) (other : VShape) :
    Nat :=
  match a.shapeOf with
  | some s => max s.width other.width - s.width
  | none => 0

/-- The payload widths a case dispatch shuffles,
    from the scrutinee's static sum shape. -/
def VExpr.caseWidths (a : VExpr) : Nat × Nat :=
  match a.shapeOf with
  | some (.sum x y) => (x.width, y.width)
  | _ => (0, 0)

/-- One case branch segment: drop the padding,
    bind the payload slots into the environment,
    run the branch, unbind. -/
def caseSeg (pad w : Nat) (branch : List CInstr) :
    List CInstr :=
  List.replicate pad .drop ++
    (List.replicate w (.base .bind) ++
      (branch ++
        List.replicate w (.base .unbind)))

/-- Compilation: construction pads with zeros and
    pushes the tag; case pushes `1`, compare-jumps
    to the left segment when the tag is `0`, and
    each segment drops its padding, binds the
    payload, runs its branch and unbinds.  All
    widths come from the static shape. -/
def compileV : VExpr → List CInstr
  | .ofD a => compileD a
  | .inl other a =>
      compileV a ++
        (List.replicate (a.padOf other)
            (.base (.push 0)) ++
          [.base (.push 0)])
  | .inr other a =>
      compileV a ++
        (List.replicate (a.padOf other)
            (.base (.push 0)) ++
          [.base (.push 1)])
  | .case a l r =>
      compileV a ++
        ([.base (.push 1),
          .jumpIfLtFwd
            ((caseSeg
                (max (a.caseWidths).1
                    (a.caseWidths).2 -
                  (a.caseWidths).2)
                (a.caseWidths).2
                (compileV r)).length + 1)] ++
          (caseSeg
              (max (a.caseWidths).1
                  (a.caseWidths).2 -
                (a.caseWidths).2)
              (a.caseWidths).2 (compileV r) ++
            ([.jumpFwd
                (caseSeg
                  (max (a.caseWidths).1
                      (a.caseWidths).2 -
                    (a.caseWidths).1)
                  (a.caseWidths).1
                  (compileV l)).length] ++
              caseSeg
                (max (a.caseWidths).1
                    (a.caseWidths).2 -
                  (a.caseWidths).1)
                (a.caseWidths).1 (compileV l))))

/-- Padding with zeros: `n` zero pushes leave `n`
    zero slots on top. -/
theorem steps_pushes {funcs : List (List CInstr)} :
    ∀ (n : Nat) (code : List CInstr) (pc : Nat)
      (env stack : List Int) (frames : List Frame),
      Seg code pc
        (List.replicate n (.base (.push 0))) →
      CSteps funcs ⟨code, pc, env, stack, frames⟩
        ⟨code, pc + n, env,
          List.replicate n 0 ++ stack, frames⟩ := by
  intro n
  induction n with
  | zero =>
      intro code pc env stack frames _
      simpa using CSteps.refl
        (⟨code, pc, env, stack, frames⟩ : CState)
  | succ n ih =>
      intro code pc env stack frames hseg
      rw [List.replicate_succ] at hseg
      have hstep : cStep funcs
          ⟨code, pc, env, stack, frames⟩ =
          some ⟨code, pc + 1, env, 0 :: stack,
            frames⟩ := by
        simp [cStep, hseg.head, execInstr]
      have hsteps := CSteps.trans
        (CSteps.one hstep)
        (ih code (pc + 1) env (0 :: stack) frames
          hseg.tail)
      have hpc : pc + 1 + n = pc + (n + 1) := by
        omega
      rw [hpc] at hsteps
      simpa [List.replicate_succ'] using hsteps

/-- Sum preservation: a well-shaped compiled
    construction or case dispatch, placed anywhere,
    steps to just past itself with exactly the
    source value's flattened slots pushed and
    environment/frames restored, whenever the
    source evaluates. -/
theorem compileV_preserves {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (a : VExpr) (v : VVal),
      a.shapeOf = some v.shape →
      vEval fuel funcs env a = some v →
      ∀ (code : List CInstr) (pc : Nat)
        (stack : List Int) (frames : List Frame),
        Seg code pc (compileV a) →
        CSteps (compileFuncs funcs)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileV a).length, env,
            vSlots v ++ stack, frames⟩
  | env, .ofD a, v, _hs, h => by
      intro code pc stack frames hseg
      cases hd : dEval fuel funcs env a with
      | none => simp [vEval, hd] at h
      | some w =>
          simp only [vEval, hd, Option.map_some] at h
          injection h with h
          subst h
          simpa [compileV, vSlots] using
            compileD_preserves a w hd code pc stack
              frames hseg
  | env, .inl other a, v, hs, h => by
      intro code pc stack frames hseg
      cases ha : vEval fuel funcs env a with
      | none => simp [vEval, ha] at h
      | some w =>
          simp only [vEval, ha, Option.map_some] at h
          injection h with h
          subst h
          have hsa : a.shapeOf = some w.shape := by
            cases h' : a.shapeOf with
            | none => simp [VExpr.shapeOf, h'] at hs
            | some t =>
                simp only [VExpr.shapeOf, h',
                  Option.map_some, VVal.shape] at hs
                injection hs with hs
                injection hs with hs1 _
                exact congrArg some hs1
          have hpad : a.padOf other =
              max w.shape.width other.width -
                w.shape.width := by
            simp [VExpr.padOf, hsa]
          have hseg' : Seg code pc
              (compileV a ++
                (List.replicate (a.padOf other)
                    (.base (.push 0)) ++
                  [.base (.push 0)])) := hseg
          have hsegA := Seg.append_left _ hseg'
          have hsegRest := Seg.append_right _ hseg'
          have hsegPad := Seg.append_left _ hsegRest
          have hsegTag := Seg.append_right _ hsegRest
          simp only [List.length_replicate] at hsegTag
          have h0 := compileV_preserves env a w hsa ha
            code pc stack frames hsegA
          have h1 := steps_pushes (funcs := compileFuncs funcs)
            (a.padOf other) code
            (pc + (compileV a).length) env
            (vSlots w ++ stack) frames hsegPad
          have htag : cStep (compileFuncs funcs)
              ⟨code, pc + (compileV a).length +
                  a.padOf other, env,
                List.replicate (a.padOf other) 0 ++
                  (vSlots w ++ stack), frames⟩ =
              some ⟨code, pc + (compileV a).length +
                  a.padOf other + 1, env,
                0 :: (List.replicate (a.padOf other) 0 ++
                  (vSlots w ++ stack)), frames⟩ := by
            simp [cStep, hsegTag.head, execInstr]
          have hsteps := CSteps.trans h0
            (CSteps.trans h1 (CSteps.one htag))
          have hpc : pc + (compileV a).length +
                a.padOf other + 1 =
              pc + (compileV (.inl other a)).length := by
            simp [compileV, List.length_append,
              List.length_replicate]
            omega
          rw [hpc] at hsteps
          simpa [vSlots, hpad, List.append_assoc]
            using hsteps
  | env, .inr other a, v, hs, h => by
      intro code pc stack frames hseg
      cases ha : vEval fuel funcs env a with
      | none => simp [vEval, ha] at h
      | some w =>
          simp only [vEval, ha, Option.map_some] at h
          injection h with h
          subst h
          have hsa : a.shapeOf = some w.shape := by
            cases h' : a.shapeOf with
            | none => simp [VExpr.shapeOf, h'] at hs
            | some t =>
                simp only [VExpr.shapeOf, h',
                  Option.map_some, VVal.shape] at hs
                injection hs with hs
                injection hs with _ hs2
                exact congrArg some hs2
          have hpad : a.padOf other =
              max w.shape.width other.width -
                w.shape.width := by
            simp [VExpr.padOf, hsa]
          have hseg' : Seg code pc
              (compileV a ++
                (List.replicate (a.padOf other)
                    (.base (.push 0)) ++
                  [.base (.push 1)])) := hseg
          have hsegA := Seg.append_left _ hseg'
          have hsegRest := Seg.append_right _ hseg'
          have hsegPad := Seg.append_left _ hsegRest
          have hsegTag := Seg.append_right _ hsegRest
          simp only [List.length_replicate] at hsegTag
          have h0 := compileV_preserves env a w hsa ha
            code pc stack frames hsegA
          have h1 := steps_pushes (funcs := compileFuncs funcs)
            (a.padOf other) code
            (pc + (compileV a).length) env
            (vSlots w ++ stack) frames hsegPad
          have htag : cStep (compileFuncs funcs)
              ⟨code, pc + (compileV a).length +
                  a.padOf other, env,
                List.replicate (a.padOf other) 0 ++
                  (vSlots w ++ stack), frames⟩ =
              some ⟨code, pc + (compileV a).length +
                  a.padOf other + 1, env,
                1 :: (List.replicate (a.padOf other) 0 ++
                  (vSlots w ++ stack)), frames⟩ := by
            simp [cStep, hsegTag.head, execInstr]
          have hsteps := CSteps.trans h0
            (CSteps.trans h1 (CSteps.one htag))
          have hpc : pc + (compileV a).length +
                a.padOf other + 1 =
              pc + (compileV (.inr other a)).length := by
            simp [compileV, List.length_append,
              List.length_replicate]
            omega
          rw [hpc] at hsteps
          simpa [vSlots, hpad, List.append_assoc]
            using hsteps
  | env, .case a l r, v, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨x, y, hsa, hsl, hsr⟩ :=
        VExpr.shapeOf_case_inv hs
      have hwidths : a.caseWidths =
          (x.width, y.width) := by
        simp [VExpr.caseWidths, hsa]
      have hrLen : (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length =
          (max x.width y.width - y.width) + (y.width +
            ((compileV r).length + y.width)) := by
        simp [caseSeg, List.length_append,
          List.length_replicate]
      have hlLen : (caseSeg (max x.width y.width - x.width) x.width (compileV l)).length =
          (max x.width y.width - x.width) + (x.width +
            ((compileV l).length + x.width)) := by
        simp [caseSeg, List.length_append,
          List.length_replicate]
      have htotal : (compileV (.case a l r)).length =
          (compileV a).length +
            (2 + ((caseSeg (max x.width y.width - y.width) y.width (compileV r)).length +
              (1 + (caseSeg (max x.width y.width - x.width) x.width (compileV l)).length))) := by
        simp only [compileV, hwidths,
          List.length_append, List.length_cons,
          List.length_nil]
      have hseg' : Seg code pc
          (compileV a ++
            ([.base (.push 1),
              .jumpIfLtFwd ((caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1)] ++
              ((caseSeg (max x.width y.width - y.width) y.width (compileV r)) ++
                ([.jumpFwd (caseSeg (max x.width y.width - x.width) x.width (compileV l)).length] ++
                  (caseSeg (max x.width y.width - x.width) x.width (compileV l)))))) := by
        have hseg0 : Seg code pc
            (compileV a ++
              ([.base (.push 1),
                .jumpIfLtFwd
                  ((caseSeg
                      (max (a.caseWidths).1
                          (a.caseWidths).2 -
                        (a.caseWidths).2)
                      (a.caseWidths).2
                      (compileV r)).length + 1)] ++
                (caseSeg
                    (max (a.caseWidths).1
                        (a.caseWidths).2 -
                      (a.caseWidths).2)
                    (a.caseWidths).2 (compileV r) ++
                  ([.jumpFwd
                      (caseSeg
                        (max (a.caseWidths).1
                            (a.caseWidths).2 -
                          (a.caseWidths).1)
                        (a.caseWidths).1
                        (compileV l)).length] ++
                    caseSeg
                      (max (a.caseWidths).1
                          (a.caseWidths).2 -
                        (a.caseWidths).1)
                      (a.caseWidths).1
                      (compileV l))))) := hseg
        rw [hwidths] at hseg0
        dsimp only at hseg0
        exact hseg0
      have hsegA := Seg.append_left _ hseg'
      have hsegRest := Seg.append_right _ hseg'
      have hsegPJ := Seg.append_left _ hsegRest
      have hsegSegs := Seg.append_right _ hsegRest
      simp only [List.length_cons, List.length_nil]
        at hsegSegs
      have hsegJumpFwd := Seg.append_right _ hsegSegs
      have hsegRight := Seg.append_left _ hsegSegs
      have hsegLeft := Seg.append_right _ hsegJumpFwd
      simp only [List.length_cons, List.length_nil]
        at hsegLeft
      cases ha : vEval fuel funcs env a with
      | none => simp [vEval, ha] at h
      | some val =>
          cases val with
          | ofD w =>
              have hw := vEval_shapeOf env a
                (.sum x y) (.ofD w) hsa ha
              simp [VVal.shape] at hw
          | inl other w =>
              simp only [vEval, ha] at h
              have hshape := vEval_shapeOf env a
                (.sum x y) (.inl other w) hsa ha
              simp only [VVal.shape] at hshape
              injection hshape with hx hy
              have hsaT : a.shapeOf =
                  some (VVal.inl other w).shape := by
                rw [hsa]
                simp [VVal.shape, hx, hy]
              have h0 := compileV_preserves env a
                (.inl other w) hsaT ha code pc stack
                frames hsegA
              have hstack : vSlots (VVal.inl other w) ++
                    stack =
                  0 :: (List.replicate (max x.width y.width - x.width) 0 ++
                    (vSlots w ++ stack)) := by
                simp [vSlots, hx, hy,
                  List.append_assoc]
              rw [hstack] at h0
              have hpush : cStep (compileFuncs funcs)
                  ⟨code, pc + (compileV a).length, env,
                    0 :: (List.replicate (max x.width y.width - x.width) 0 ++
                      (vSlots w ++ stack)), frames⟩ =
                  some ⟨code,
                    pc + (compileV a).length + 1, env,
                    1 :: 0 :: (List.replicate (max x.width y.width - x.width) 0 ++
                      (vSlots w ++ stack)),
                    frames⟩ := by
                simp [cStep, hsegPJ.head, execInstr]
              have hjump : cStep (compileFuncs funcs)
                  ⟨code, pc + (compileV a).length + 1,
                    env,
                    1 :: 0 :: (List.replicate (max x.width y.width - x.width) 0 ++
                      (vSlots w ++ stack)), frames⟩ =
                  some ⟨code,
                    pc + (compileV a).length + 2 +
                      (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1, env,
                    List.replicate (max x.width y.width - x.width) 0 ++
                      (vSlots w ++ stack), frames⟩ := by
                have hhead := hsegPJ.tail.head
                have hjump0 : cStep (compileFuncs funcs)
                    ⟨code, pc + (compileV a).length + 1,
                      env,
                      1 :: 0 :: (List.replicate (max x.width y.width - x.width) 0 ++
                        (vSlots w ++ stack)), frames⟩ =
                    some ⟨code,
                      pc + (compileV a).length + 1 + 1 +
                        ((caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1), env,
                      List.replicate (max x.width y.width - x.width) 0 ++
                        (vSlots w ++ stack), frames⟩ := by
                  simp [cStep, hhead]
                have hpcj : pc + (compileV a).length +
                      1 + 1 + ((caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1) =
                    pc + (compileV a).length + 2 +
                      (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1 := by omega
                rw [hpcj] at hjump0
                exact hjump0
              have hsegL : Seg code
                  (pc + (compileV a).length + 2 +
                    (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1)
                  (List.replicate (max x.width y.width - x.width) .drop ++
                    (List.replicate x.width
                        (.base .bind) ++
                      (compileV l ++
                        List.replicate x.width
                          (.base .unbind)))) := by
                exact hsegLeft
              have hsegDrop := Seg.append_left _ hsegL
              have hsegBinds := Seg.append_right _ hsegL
              simp only [List.length_replicate]
                at hsegBinds
              have hsegBind := Seg.append_left _
                hsegBinds
              have hsegBranchU := Seg.append_right _
                hsegBinds
              simp only [List.length_replicate]
                at hsegBranchU
              have hsegBranch := Seg.append_left _
                hsegBranchU
              have hsegUnbind := Seg.append_right _
                hsegBranchU
              have hdrops := steps_drops (funcs := compileFuncs funcs) (max x.width y.width - x.width)
                (List.replicate (max x.width y.width - x.width) 0) (by simp)
                code
                (pc + (compileV a).length + 2 +
                  (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1)
                env (vSlots w ++ stack) frames
                hsegDrop
              have hbinds := steps_binds (funcs := compileFuncs funcs) x.width
                (vSlots w)
                (by rw [vSlots_length, hx])
                code
                (pc + (compileV a).length + 2 +
                  (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1 + (max x.width y.width - x.width))
                env stack frames hsegBind
              have hbranch := compileV_preserves
                ((vSlots w).reverse ++ env) l v hsl h
                code
                (pc + (compileV a).length + 2 +
                  (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1 + (max x.width y.width - x.width) +
                  x.width)
                stack frames hsegBranch
              have hunbinds := steps_unbinds (funcs := compileFuncs funcs) x.width
                (vSlots w).reverse
                (by simp [vSlots_length, hx])
                code
                (pc + (compileV a).length + 2 +
                  (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1 + (max x.width y.width - x.width) +
                  x.width + (compileV l).length)
                env (vSlots v ++ stack) frames
                hsegUnbind
              have hsteps := CSteps.trans h0
                (CSteps.trans (CSteps.one hpush)
                  (CSteps.trans (CSteps.one hjump)
                    (CSteps.trans hdrops
                      (CSteps.trans hbinds
                        (CSteps.trans hbranch
                          hunbinds)))))
              have hpc : pc + (compileV a).length + 2 +
                    (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1 + (max x.width y.width - x.width) +
                    x.width + (compileV l).length +
                    x.width =
                  pc + (compileV (.case a l r)).length := by
                omega
              rw [hpc] at hsteps
              exact hsteps
          | inr other w =>
              simp only [vEval, ha] at h
              have hshape := vEval_shapeOf env a
                (.sum x y) (.inr other w) hsa ha
              simp only [VVal.shape] at hshape
              injection hshape with hx hy
              have hsaT : a.shapeOf =
                  some (VVal.inr other w).shape := by
                rw [hsa]
                simp [VVal.shape, hx, hy]
              have h0 := compileV_preserves env a
                (.inr other w) hsaT ha code pc stack
                frames hsegA
              have hstack : vSlots (VVal.inr other w) ++
                    stack =
                  1 :: (List.replicate (max x.width y.width - y.width) 0 ++
                    (vSlots w ++ stack)) := by
                simp [vSlots, hy, hx, Nat.max_comm,
                  List.append_assoc]
              rw [hstack] at h0
              have hpush : cStep (compileFuncs funcs)
                  ⟨code, pc + (compileV a).length, env,
                    1 :: (List.replicate (max x.width y.width - y.width) 0 ++
                      (vSlots w ++ stack)), frames⟩ =
                  some ⟨code,
                    pc + (compileV a).length + 1, env,
                    1 :: 1 :: (List.replicate (max x.width y.width - y.width) 0 ++
                      (vSlots w ++ stack)),
                    frames⟩ := by
                simp [cStep, hsegPJ.head, execInstr]
              have hjump : cStep (compileFuncs funcs)
                  ⟨code, pc + (compileV a).length + 1,
                    env,
                    1 :: 1 :: (List.replicate (max x.width y.width - y.width) 0 ++
                      (vSlots w ++ stack)), frames⟩ =
                  some ⟨code,
                    pc + (compileV a).length + 2, env,
                    List.replicate (max x.width y.width - y.width) 0 ++
                      (vSlots w ++ stack), frames⟩ := by
                have hhead := hsegPJ.tail.head
                simp [cStep, hhead]
              have hsegR : Seg code
                  (pc + (compileV a).length + 2)
                  (List.replicate (max x.width y.width - y.width) .drop ++
                    (List.replicate y.width
                        (.base .bind) ++
                      (compileV r ++
                        List.replicate y.width
                          (.base .unbind)))) := by
                exact hsegRight
              have hsegDrop := Seg.append_left _ hsegR
              have hsegBinds := Seg.append_right _ hsegR
              simp only [List.length_replicate]
                at hsegBinds
              have hsegBind := Seg.append_left _
                hsegBinds
              have hsegBranchU := Seg.append_right _
                hsegBinds
              simp only [List.length_replicate]
                at hsegBranchU
              have hsegBranch := Seg.append_left _
                hsegBranchU
              have hsegUnbind := Seg.append_right _
                hsegBranchU
              have hdrops := steps_drops (funcs := compileFuncs funcs) (max x.width y.width - y.width)
                (List.replicate (max x.width y.width - y.width) 0) (by simp)
                code (pc + (compileV a).length + 2)
                env (vSlots w ++ stack) frames
                hsegDrop
              have hbinds := steps_binds (funcs := compileFuncs funcs) y.width
                (vSlots w)
                (by rw [vSlots_length, hy])
                code
                (pc + (compileV a).length + 2 + (max x.width y.width - y.width))
                env stack frames hsegBind
              have hbranch := compileV_preserves
                ((vSlots w).reverse ++ env) r v hsr h
                code
                (pc + (compileV a).length + 2 + (max x.width y.width - y.width) +
                  y.width)
                stack frames hsegBranch
              have hunbinds := steps_unbinds (funcs := compileFuncs funcs) y.width
                (vSlots w).reverse
                (by simp [vSlots_length, hy])
                code
                (pc + (compileV a).length + 2 + (max x.width y.width - y.width) +
                  y.width + (compileV r).length)
                env (vSlots v ++ stack) frames
                hsegUnbind
              have hjumpFwd : cStep (compileFuncs funcs)
                  ⟨code,
                    pc + (compileV a).length + 2 +
                      (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length, env,
                    vSlots v ++ stack, frames⟩ =
                  some ⟨code,
                    pc + (compileV a).length + 2 +
                      (caseSeg (max x.width y.width - y.width) y.width (compileV r)).length + 1 +
                      (caseSeg (max x.width y.width - x.width) x.width (compileV l)).length, env,
                    vSlots v ++ stack, frames⟩ := by
                have hsegJF := Seg.append_left _
                  hsegJumpFwd
                simp [cStep, hsegJF.head]
              have hpcJF : pc + (compileV a).length +
                    2 +
                    (caseSeg
                      (max x.width y.width - y.width)
                      y.width (compileV r)).length =
                  pc + (compileV a).length + 2 +
                    (max x.width y.width - y.width) +
                    y.width + (compileV r).length +
                    y.width := by omega
              rw [hpcJF] at hjumpFwd
              have hsteps := CSteps.trans h0
                (CSteps.trans (CSteps.one hpush)
                  (CSteps.trans (CSteps.one hjump)
                    (CSteps.trans hdrops
                      (CSteps.trans hbinds
                        (CSteps.trans hbranch
                          (CSteps.trans hunbinds
                            (CSteps.one hjumpFwd)))))))
              have hpc : pc + (compileV a).length + 2 +
                    (max x.width y.width - y.width) +
                    y.width + (compileV r).length +
                    y.width + 1 +
                    (caseSeg
                      (max x.width y.width - x.width)
                      x.width (compileV l)).length =
                  pc + (compileV (.case a l r)).length := by
                omega
              rw [hpc] at hsteps
              exact hsteps

/-- Whole-program form: the compiled well-shaped
    sum program steps to a halted state holding
    exactly the source value's flattened slots. -/
theorem compileV_program_halts {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a : VExpr} {v : VVal}
    (hs : a.shapeOf = some v.shape)
    (h : vEval fuel funcs env a = some v) :
    CSteps (compileFuncs funcs)
      ⟨compileV a, 0, env, [], []⟩
      ⟨compileV a, (compileV a).length, env,
        vSlots v, []⟩ ∧
    cStep (compileFuncs funcs)
      ⟨compileV a, (compileV a).length, env,
        vSlots v, []⟩ = none := by
  constructor
  · have hsteps := compileV_preserves env a v hs h
      (compileV a) 0 [] [] (Seg.self _)
    simpa using hsteps
  · simp [cStep]

-- Padding: a one-slot left payload against a
-- two-slot record shape leaves one zero pad slot
-- under the tag.
example :
    vSlots (.inl
      (.ofD (.record
        (.cons "a" (.ofN .int)
          (.cons "b" (.ofN .int) .nil))))
      (.ofD (.ofN (.int 3)))) = [0, 0, 3] := rfl

-- Case dispatch on a right construction carrying
-- a deep record `{n: fact 5, tag: 7}`: the right
-- branch reads the payload's first bound slot,
-- which is `n` = 120.
example :
    vEval 100 factFuncs []
        (.case
          (.inr (.ofD (.ofN .int))
            (.ofD (.mkRecord
              (.cons "n"
                (.ofN (.ofC (.call 0 (.lit 5))))
                (.cons "tag"
                  (.ofN (.ofC (.base (.lit 7))))
                  .nil)))))
          (.ofD (.ofN (.ofC (.base (.lit 0)))))
          (.ofD (.ofN (.ofC (.base (.var 0)))))) =
      some (.ofD (.ofN (.int 120))) := by
  decide



end BackendControl

end XPhageCore
