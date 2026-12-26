/- XPhage formal core — BackendClosureFfi: closures by defunctionalization and FFI extern calls.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.BackendHeap

namespace XPhageCore

namespace BackendControl

/- ── Closures by defunctionalization over the sum layer ──
   A closure value is a code tag slot on top of its
   captured environment flattened into slots: the
   captures are flat mathematical integers, snapshot
   by value at creation, last capture nearest the tag
   as left-to-right construction leaves them.  This
   is Reynolds' defunctionalization shape -- a finite
   lambda table, each lambda named by its tag, the
   free variables carried as data beside the tag --
   with the dispatch made an indirect call: the one
   new machine instruction, `callInd w`, pops the
   argument, the tag and the `w` capture slots, looks
   the tag up in the compiled lambda table, and
   enters that body with environment
   `arg :: captures`, so `var 0` is the argument and
   `var (i+1)` is capture `i` (captured-variable
   projection), over an explicit frame stack exactly
   like the first-order `call`.  The tag is read from
   the value at run time, so a closure chosen by a
   branch, let-bound and reconstructed from its
   parked slots (`closVar`), or created inside a
   lambda body and applied there dispatches to
   whichever body its tag names; a body may recreate
   its own tag with updated captures, which is
   recursion by re-creation, bounded by source fuel.
   Lambda bodies return an integer (the `app` shape),
   so there is no currying / closure-returning body,
   captures are flat scalars only (no captured
   aggregate, closure or heap value, and no
   self-referential closure cell), the heap-vector
   layer is not combined with this one (no vector of
   closures, no captured vector), and FFI, strings
   and the C++ emitter's closure lowering are
   outside.  Compiled sum-layer segments embed into
   the closure machine instruction-for-instruction,
   with the simulation transfer proved as for the
   heap machine, so leaves may be records, sums,
   branches, loops and recursive first-order calls.
   Proved for every well-shaped closure expression,
   function table, lambda table whose bodies are
   integer-shaped, environment, stack, frame stack
   and code placement: if the source evaluates
   within its fuel, the compiled segment steps to
   just past itself with exactly the value's slots
   pushed and environment/frames restored
   (`compileK_preserves`); whole programs halt
   holding exactly those slots
   (`compileK_program_halts`), and the beta laws --
   apply-after-create, capture projection, and
   let-bound reconstruction -- hold at source level.
   Sources: Reynolds, "Definitional Interpreters
   for Higher-Order Programming Languages", Proc.
   ACM Annual Conference 1972, pp. 717-740
   (defunctionalization: lambda as tagged data
   carrying its free variables, application as
   dispatch on the tag); Appel, *Modern Compiler
   Implementation*, 1998, and Appel & Jim,
   "Continuation-Passing, Closure-Passing Style",
   POPL 1989 (closure as code pointer plus flat
   environment record, environment passed at the
   call); Leroy, "Formal Verification of a
   Realistic Compiler", CACM 52(7), 2009
   (simulation/preservation discipline).  The model
   and proofs are this project's own; no code
   copied.  Not a whole-language claim, limitations
   stays, No `sorry`. -/

/-- Closure machine instructions: the control-flow
    core plus one indirect call.  The capture width
    `w` is static, from the closure's shape at the
    apply site; the tag itself is dynamic. -/
inductive KInstr where
  | base (i : Instr)
  | jumpFwd (n : Nat)
  | jumpBack (n : Nat)
  | jumpIfLtFwd (n : Nat)
  | drop
  | popEnv
  | call (f : Nat)
  | ret
  | callInd (w : Nat)
  deriving DecidableEq, Repr

/-- Embedding of control-flow instructions. -/
def CInstr.toK : CInstr → KInstr
  | .base i => .base i
  | .jumpFwd n => .jumpFwd n
  | .jumpBack n => .jumpBack n
  | .jumpIfLtFwd n => .jumpIfLtFwd n
  | .drop => .drop
  | .popEnv => .popEnv
  | .call f => .call f
  | .ret => .ret

/-- A saved closure-machine call frame. -/
structure KFrame where
  code : List KInstr
  pc : Nat
  env : List Int
  deriving DecidableEq, Repr

/-- Closure machine state. -/
structure KState where
  code : List KInstr
  pc : Nat
  env : List Int
  stack : List Int
  frames : List KFrame
  deriving DecidableEq, Repr

/-- One closure machine step; `none` is halted or
    stuck (bad tag, stack underflow).  `callInd w`
    is the defunctionalized dispatch: the stack
    holds argument, tag, then the `w` capture slots
    last-capture-first; the body is entered with
    environment `arg :: captures`, captures back in
    creation order, and the caller frame saved. -/
def kStep (funcs lams : List (List KInstr))
    (st : KState) : Option KState :=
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
  | some (.callInd w) =>
      match st.stack with
      | arg :: tag :: rest =>
          if w ≤ rest.length then
            match lams[tag.toNat]? with
            | some body =>
                if 0 ≤ tag then
                  some ⟨body, 0,
                    arg :: (rest.take w).reverse,
                    rest.drop w,
                    ⟨st.code, st.pc + 1, st.env⟩ ::
                      st.frames⟩
                else none
            | none => none
          else none
      | _ => none

/-- Zero or more closure machine steps. -/
inductive KSteps (funcs lams : List (List KInstr)) :
    KState → KState → Prop where
  | refl (st : KState) : KSteps funcs lams st st
  | step {st st' st'' : KState} :
      kStep funcs lams st = some st' →
      KSteps funcs lams st' st'' →
      KSteps funcs lams st st''

theorem KSteps.one {funcs lams : List (List KInstr)}
    {st st' : KState}
    (h : kStep funcs lams st = some st') :
    KSteps funcs lams st st' :=
  KSteps.step h (KSteps.refl st')

theorem KSteps.trans {funcs lams : List (List KInstr)}
    {a b c : KState} (h₁ : KSteps funcs lams a b)
    (h₂ : KSteps funcs lams b c) :
    KSteps funcs lams a c := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact KSteps.step h (ih h₂)

/-- The segment `seg` occurs in `code` at `pc`. -/
def SegK (code : List KInstr) (pc : Nat)
    (seg : List KInstr) : Prop :=
  ∀ i, i < seg.length → code[pc + i]? = seg[i]?

theorem SegK.head {code : List KInstr} {pc : Nat}
    {i : KInstr} {seg : List KInstr}
    (h : SegK code pc (i :: seg)) :
    code[pc]? = some i := by
  have := h 0 (by simp)
  simpa using this

theorem SegK.tail {code : List KInstr} {pc : Nat}
    {i : KInstr} {seg : List KInstr}
    (h : SegK code pc (i :: seg)) :
    SegK code (pc + 1) seg := by
  intro j hj
  have := h (j + 1) (by simp; omega)
  have hpc : pc + (j + 1) = pc + 1 + j := by omega
  rw [hpc] at this
  simpa using this

theorem SegK.append_left {code : List KInstr}
    {pc : Nat} (xs : List KInstr) {ys : List KInstr}
    (h : SegK code pc (xs ++ ys)) :
    SegK code pc xs := by
  intro i hi
  have := h i (by simp; omega)
  rwa [List.getElem?_append_left hi] at this

theorem SegK.append_right {code : List KInstr}
    {pc : Nat} {xs : List KInstr} (ys : List KInstr)
    (h : SegK code pc (xs ++ ys)) :
    SegK code (pc + xs.length) ys := by
  intro i hi
  have := h (xs.length + i) (by simp; omega)
  have hpc : pc + (xs.length + i) =
      pc + xs.length + i := by omega
  rw [hpc, List.getElem?_append_right (by omega)]
    at this
  have hlen : xs.length + i - xs.length = i := by
    omega
  rw [hlen] at this
  exact this

theorem SegK.self (seg : List KInstr) :
    SegK seg 0 seg := by
  intro i hi
  simp

/-- Pointwise relation between two lists. -/
inductive KForall2 {α β : Type}
    (R : α → β → Prop) : List α → List β → Prop where
  | nil : KForall2 R [] []
  | cons {a : α} {b : β} {as : List α}
      {bs : List β} :
      R a b → KForall2 R as bs →
      KForall2 R (a :: as) (b :: bs)

def BodyFrameRelK (funcsC : List (List CInstr))
    (fr : Frame) (kfr : KFrame) : Prop :=
  ∃ body ∈ funcsC, fr.code = body ∧
    kfr.code = body.map CInstr.toK ∧
    kfr.pc = fr.pc ∧ kfr.env = fr.env

/-- Simulation invariant for an embedded segment:
    either executing the segment in the big code
    with no pushed frames, or executing a function
    body (mapped exactly) over body frames on a
    segment frame, over the initial frame stacks.
    The lambda table is untouched: embedded
    segments contain no `callInd`. -/
def StateRelK (code₀ : List KInstr) (pc₀ : Nat)
    (segment : List CInstr)
    (funcsC : List (List CInstr))
    (frames₀C : List Frame)
    (frames₀ : List KFrame)
    (cst : CState) (kst : KState) : Prop :=
  kst.env = cst.env ∧ kst.stack = cst.stack ∧
  ∃ pushedC pushedK,
    cst.frames = pushedC ++ frames₀C ∧
    kst.frames = pushedK ++ frames₀ ∧
    ((cst.code = segment ∧ kst.code = code₀ ∧
        kst.pc = cst.pc + pc₀ ∧ pushedC = [] ∧
        pushedK = []) ∨
     (∃ body ∈ funcsC, cst.code = body ∧
        kst.code = body.map CInstr.toK ∧
        kst.pc = cst.pc ∧
        ∃ bodyFrames bodyFramesK segFr segFrK,
          pushedC = bodyFrames ++ [segFr] ∧
          pushedK = bodyFramesK ++ [segFrK] ∧
          KForall2 (BodyFrameRelK funcsC)
            bodyFrames bodyFramesK ∧
          (∀ fr ∈ bodyFrames, fr.code ∈ funcsC) ∧
          segFr.code = segment ∧
          segFrK.code = code₀ ∧
          segFrK.pc = segFr.pc + pc₀ ∧
          segFrK.env = segFr.env))

/-- One simulation step: an embedded segment step
    in the control-flow machine is a closure-machine
    step, whatever the lambda table. -/
theorem kStep_of_cStep {code₀ : List KInstr}
    {pc₀ : Nat} {segment : List CInstr}
    {funcsC : List (List CInstr)}
    {lams : List (List KInstr)}
    {frames₀C : List Frame} {frames₀ : List KFrame}
    (hseg : SegK code₀ pc₀
      (segment.map CInstr.toK))
    (hokSeg : JumpBackOK segment)
    (hokFuncs : ∀ body ∈ funcsC, JumpBackOK body)
    (hnoRet : NoRet segment)
    {cst cst' : CState} {kst : KState}
    (hstep : cStep funcsC cst = some cst')
    (hrel : StateRelK code₀ pc₀ segment funcsC
      frames₀C frames₀ cst kst) :
    ∃ kst', kStep (funcsC.map (List.map CInstr.toK))
        lams kst = some kst' ∧
      StateRelK code₀ pc₀ segment funcsC frames₀C
        frames₀ cst' kst' := by
  obtain ⟨henv, hstack, pushedC, pushedK, hframesC,
    hframesK, hcode⟩ := hrel
  cases hcodeInstr : cst.code[cst.pc]? with
  | none => simp [cStep, hcodeInstr] at hstep
  | some instr =>
      have hlt : cst.pc < cst.code.length := by
        obtain ⟨hlt, -⟩ :=
          List.getElem?_eq_some_iff.mp hcodeInstr
        exact hlt
      have hhead : kst.code[kst.pc]? =
          some instr.toK := by
        cases hcode with
        | inl hsegCase =>
            obtain ⟨hcodeEq, hcodeK, hpcK, -, -⟩ :=
              hsegCase
            have h1 := hseg cst.pc (by
              simp only [List.length_map]
              rw [← hcodeEq]
              exact hlt)
            rw [List.getElem?_map, ← hcodeEq,
              hcodeInstr] at h1
            simp only [Option.map_some] at h1
            rw [hcodeK, hpcK, Nat.add_comm]
            exact h1
        | inr hbodyCase =>
            obtain ⟨body, -, hcodeEq, hcodeK, hpcK,
              -⟩ := hbodyCase
            rw [hcodeK, hpcK, List.getElem?_map,
              ← hcodeEq, hcodeInstr]
            rfl
      -- Rebuild the invariant after an instruction
      -- that changes neither code nor frames.
      have hkeep : ∀ (envC' envK' stackC' stackK' :
            List Int) (pcC' pcK' : Nat),
          envK' = envC' → stackK' = stackC' →
          (kst.pc = cst.pc + pc₀ →
            pcK' = pcC' + pc₀) →
          (kst.pc = cst.pc → pcK' = pcC') →
          StateRelK code₀ pc₀ segment funcsC frames₀C
            frames₀
            ⟨cst.code, pcC', envC', stackC',
              cst.frames⟩
            ⟨kst.code, pcK', envK', stackK',
              kst.frames⟩ := by
        intro envC' envK' stackC' stackK' pcC' pcK'
          henv' hstack' hpcSeg hpcBody
        refine ⟨henv', hstack', pushedC, pushedK,
          hframesC, hframesK, ?_⟩
        cases hcode with
        | inl h =>
            obtain ⟨h1, h2, h3, h4, h5⟩ := h
            exact Or.inl ⟨h1, h2, hpcSeg h3, h4, h5⟩
        | inr h =>
            obtain ⟨body, hbody, h1, h2, h3, h4⟩ := h
            exact Or.inr ⟨body, hbody, h1, h2,
              hpcBody h3, h4⟩
      cases instr with
      | base i =>
          simp only [cStep, hcodeInstr] at hstep
          injection hstep with hstep
          subst hstep
          refine ⟨⟨kst.code, kst.pc + 1,
            (execInstr ⟨kst.env, kst.stack⟩ i).env,
            (execInstr ⟨kst.env, kst.stack⟩ i).stack,
            kst.frames⟩, ?_, ?_⟩
          · simp [kStep, hhead, CInstr.toK]
          · exact hkeep _ _ _ _ _ _
              (by simp [henv, hstack])
              (by simp [henv, hstack])
              (by intro h; omega)
              (by intro h; omega)
      | jumpFwd n =>
          simp only [cStep, hcodeInstr] at hstep
          injection hstep with hstep
          subst hstep
          refine ⟨⟨kst.code, kst.pc + 1 + n, kst.env,
            kst.stack, kst.frames⟩, ?_, ?_⟩
          · simp [kStep, hhead, CInstr.toK]
          · exact hkeep _ _ _ _ _ _ henv hstack
              (by intro h; omega)
              (by intro h; omega)
      | jumpBack n =>
          have hn : n ≤ cst.pc := by
            cases hcode with
            | inl h =>
                rw [h.1] at hcodeInstr
                exact hokSeg cst.pc n hcodeInstr
            | inr h =>
                obtain ⟨body, hbody, hcodeEq, -⟩ := h
                rw [hcodeEq] at hcodeInstr
                exact hokFuncs body hbody cst.pc n
                  hcodeInstr
          simp only [cStep, hcodeInstr] at hstep
          injection hstep with hstep
          subst hstep
          refine ⟨⟨kst.code, kst.pc - n, kst.env,
            kst.stack, kst.frames⟩, ?_, ?_⟩
          · simp [kStep, hhead, CInstr.toK]
          · exact hkeep _ _ _ _ _ _ henv hstack
              (by intro h; omega)
              (by intro h; omega)
      | jumpIfLtFwd n =>
          cases hstackC : cst.stack with
          | nil =>
              simp [cStep, hcodeInstr, hstackC] at hstep
          | cons b rest =>
              cases rest with
              | nil =>
                  simp [cStep, hcodeInstr, hstackC]
                    at hstep
              | cons a rest =>
                  have hstackK : kst.stack =
                      b :: a :: rest := by
                    rw [hstack, hstackC]
                  by_cases hlt2 : a < b
                  · simp only [cStep, hcodeInstr,
                      hstackC, if_pos hlt2] at hstep
                    injection hstep with hstep
                    subst hstep
                    refine ⟨⟨kst.code, kst.pc + 1 + n,
                      kst.env, rest, kst.frames⟩,
                      ?_, ?_⟩
                    · simp [kStep, hhead, CInstr.toK,
                        hstackK, hlt2]
                    · exact hkeep _ _ _ _ _ _ henv rfl
                        (by intro h; omega)
                        (by intro h; omega)
                  · simp only [cStep, hcodeInstr,
                      hstackC, if_neg hlt2] at hstep
                    injection hstep with hstep
                    subst hstep
                    refine ⟨⟨kst.code, kst.pc + 1,
                      kst.env, rest, kst.frames⟩,
                      ?_, ?_⟩
                    · simp [kStep, hhead, CInstr.toK,
                        hstackK, hlt2]
                    · exact hkeep _ _ _ _ _ _ henv rfl
                        (by intro h; omega)
                        (by intro h; omega)
      | drop =>
          cases hstackC : cst.stack with
          | nil =>
              simp [cStep, hcodeInstr, hstackC] at hstep
          | cons x rest =>
              have hstackK : kst.stack = x :: rest := by
                rw [hstack, hstackC]
              simp only [cStep, hcodeInstr, hstackC]
                at hstep
              injection hstep with hstep
              subst hstep
              refine ⟨⟨kst.code, kst.pc + 1, kst.env,
                rest, kst.frames⟩, ?_, ?_⟩
              · simp [kStep, hhead, CInstr.toK,
                  hstackK]
              · exact hkeep _ _ _ _ _ _ henv rfl
                  (by intro h; omega)
                  (by intro h; omega)
      | popEnv =>
          cases henvC : cst.env with
          | nil =>
              simp [cStep, hcodeInstr, henvC] at hstep
          | cons x env' =>
              have henvK : kst.env = x :: env' := by
                rw [henv, henvC]
              simp only [cStep, hcodeInstr, henvC]
                at hstep
              injection hstep with hstep
              subst hstep
              refine ⟨⟨kst.code, kst.pc + 1, env',
                x :: kst.stack, kst.frames⟩, ?_, ?_⟩
              · simp [kStep, hhead, CInstr.toK, henvK]
              · exact hkeep _ _ _ _ _ _ rfl
                  (by simp [hstack])
                  (by intro h; omega)
                  (by intro h; omega)
      | call f =>
          cases hfunc : funcsC[f]? with
          | none =>
              simp [cStep, hcodeInstr, hfunc] at hstep
          | some body =>
              cases hstackC : cst.stack with
              | nil =>
                  simp [cStep, hcodeInstr, hfunc,
                    hstackC] at hstep
              | cons arg rest =>
                  have hstackK : kst.stack =
                      arg :: rest := by
                    rw [hstack, hstackC]
                  have hbodyMem : body ∈ funcsC :=
                    List.mem_of_getElem? hfunc
                  simp only [cStep, hcodeInstr, hfunc,
                    hstackC] at hstep
                  injection hstep with hstep
                  subst hstep
                  refine ⟨⟨body.map CInstr.toK, 0,
                    [arg], rest,
                    ⟨kst.code, kst.pc + 1, kst.env⟩ ::
                      kst.frames⟩, ?_, ?_⟩
                  · have hfuncK :
                        (funcsC.map
                          (List.map CInstr.toK))[f]? =
                        some (body.map CInstr.toK) := by
                      rw [List.getElem?_map, hfunc]
                      rfl
                    simp [kStep, hhead, CInstr.toK,
                      hfuncK, hstackK]
                  · refine ⟨rfl, rfl,
                      ⟨cst.code, cst.pc + 1, cst.env⟩ ::
                        pushedC,
                      ⟨kst.code, kst.pc + 1, kst.env⟩ ::
                        pushedK,
                      by simp [hframesC],
                      by simp [hframesK],
                      Or.inr ⟨body, hbodyMem, rfl, rfl,
                        rfl, ?_⟩⟩
                    cases hcode with
                    | inl h =>
                        obtain ⟨h1, h2, h3, h4, h5⟩ := h
                        refine ⟨[], [],
                          ⟨cst.code, cst.pc + 1,
                            cst.env⟩,
                          ⟨kst.code, kst.pc + 1,
                            kst.env⟩,
                          by simp [h4], by simp [h5],
                          KForall2.nil, by simp,
                          h1, h2, by show kst.pc + 1 = cst.pc + 1 + pc₀; omega, henv⟩
                    | inr h =>
                        obtain ⟨body₀, hbody₀, h1, h2, h3,
                          bodyFrames, bodyFramesK, segFr,
                          segFrK, hpushC, hpushK,
                          hforall, hbodyFrames, hsegFr,
                          hsegFrKcode, hsegFrKpc,
                          hsegFrKenv⟩ := h
                        refine ⟨⟨cst.code, cst.pc + 1,
                            cst.env⟩ :: bodyFrames,
                          ⟨kst.code, kst.pc + 1,
                            kst.env⟩ :: bodyFramesK,
                          segFr, segFrK,
                          by simp [hpushC],
                          by simp [hpushK],
                          KForall2.cons
                            ⟨body₀, hbody₀, h1, h2,
                              by simp [h3], henv⟩
                            hforall,
                          ?_, hsegFr, hsegFrKcode,
                          hsegFrKpc, hsegFrKenv⟩
                        intro fr hfr
                        simp only [List.mem_cons] at hfr
                        cases hfr with
                        | inl hfr =>
                            subst hfr
                            show cst.code ∈ funcsC
                            rw [h1]
                            exact hbody₀
                        | inr hfr =>
                            exact hbodyFrames fr hfr
      | ret =>
          cases hcode with
          | inl h =>
              obtain ⟨hcodeEq, -, -, -, -⟩ := h
              rw [hcodeEq] at hcodeInstr
              have hmem : CInstr.ret ∈ segment :=
                List.mem_of_getElem? hcodeInstr
              exact absurd rfl (hnoRet _ hmem)
          | inr h =>
              obtain ⟨body, hbody, hcodeEq, hcodeK,
                hpcK, bodyFrames, bodyFramesK, segFr,
                segFrK, hpushC, hpushK, hforall,
                hbodyFrames, hsegFr, hsegFrKcode,
                hsegFrKpc, hsegFrKenv⟩ := h
              cases bodyFrames with
              | nil =>
                  have hbodyFramesK : bodyFramesK = [] := by
                    cases hforall with
                    | nil => rfl
                  have hframesEqC : cst.frames =
                      segFr :: frames₀C := by
                    rw [hframesC, hpushC]
                    rfl
                  have hframesEqK : kst.frames =
                      segFrK :: frames₀ := by
                    rw [hframesK, hpushK, hbodyFramesK]
                    rfl
                  simp only [cStep, hcodeInstr,
                    hframesEqC] at hstep
                  injection hstep with hstep
                  subst hstep
                  refine ⟨⟨segFrK.code, segFrK.pc,
                    segFrK.env, kst.stack, frames₀⟩,
                    ?_, ?_⟩
                  · simp [kStep, hhead, CInstr.toK,
                      hframesEqK]
                  · refine ⟨by rw [hsegFrKenv],
                      hstack, [], [], rfl, rfl,
                      Or.inl ⟨hsegFr, hsegFrKcode,
                        hsegFrKpc, rfl, rfl⟩⟩
              | cons fr bodyFrames =>
                  obtain ⟨hfrK, bodyFramesK', hrelFr,
                    hforall', hbodyFramesK⟩ :
                      ∃ hfrK bodyFramesK',
                        BodyFrameRelK funcsC fr hfrK ∧
                        KForall2
                          (BodyFrameRelK funcsC)
                          bodyFrames bodyFramesK' ∧
                        bodyFramesK =
                          hfrK :: bodyFramesK' := by
                    cases hforall with
                    | cons h1 h2 => exact ⟨_, _, h1, h2,
                        rfl⟩
                  obtain ⟨body₀, hbody₀, hfrCode,
                    hfrKcode, hfrKpc, hfrKenv⟩ :=
                    hrelFr
                  have hframesEqC : cst.frames =
                      fr :: ((bodyFrames ++ [segFr]) ++
                        frames₀C) := by
                    rw [hframesC, hpushC]
                    simp [List.append_assoc]
                  have hframesEqK : kst.frames =
                      hfrK :: ((bodyFramesK' ++
                        [segFrK]) ++ frames₀) := by
                    rw [hframesK, hpushK, hbodyFramesK]
                    simp [List.append_assoc]
                  simp only [cStep, hcodeInstr,
                    hframesEqC] at hstep
                  injection hstep with hstep
                  subst hstep
                  refine ⟨⟨hfrK.code, hfrK.pc, hfrK.env,
                    kst.stack,
                    (bodyFramesK' ++ [segFrK]) ++
                      frames₀⟩, ?_, ?_⟩
                  · simp [kStep, hhead, CInstr.toK,
                      hframesEqK]
                  · refine ⟨by rw [hfrKenv], hstack,
                      bodyFrames ++ [segFr],
                      bodyFramesK' ++ [segFrK],
                      rfl, rfl,
                      Or.inr ⟨body₀, hbody₀, hfrCode,
                        hfrKcode, hfrKpc,
                        bodyFrames, bodyFramesK',
                        segFr, segFrK, rfl, rfl,
                        hforall', ?_, hsegFr,
                        hsegFrKcode, hsegFrKpc,
                        hsegFrKenv⟩⟩
                    intro fr' hfr'
                    exact hbodyFrames fr'
                      (List.mem_cons_of_mem fr hfr')

/-- Simulation transfer: a whole embedded segment
    execution in the control-flow machine is a
    closure-machine execution, ending in the
    related state. -/
theorem kSteps_of_cSteps {code₀ : List KInstr}
    {pc₀ : Nat} {segment : List CInstr}
    {funcsC : List (List CInstr)}
    {lams : List (List KInstr)}
    {frames₀C : List Frame} {frames₀ : List KFrame}
    (hseg : SegK code₀ pc₀
      (segment.map CInstr.toK))
    (hokSeg : JumpBackOK segment)
    (hokFuncs : ∀ body ∈ funcsC, JumpBackOK body)
    (hnoRet : NoRet segment)
    {cst cst' : CState}
    (h : CSteps funcsC cst cst') :
    ∀ {kst : KState},
      StateRelK code₀ pc₀ segment funcsC frames₀C
        frames₀ cst kst →
      ∃ kst',
        KSteps (funcsC.map (List.map CInstr.toK))
          lams kst kst' ∧
        StateRelK code₀ pc₀ segment funcsC frames₀C
          frames₀ cst' kst' := by
  induction h with
  | refl =>
      intro kst hrel
      exact ⟨kst, KSteps.refl _, hrel⟩
  | step hstep _ ih =>
      intro kst hrel
      obtain ⟨kst₁, hk1, hrel₁⟩ :=
        kStep_of_cStep hseg hokSeg hokFuncs hnoRet
          hstep hrel
      obtain ⟨kst₂, hk2, hrel₂⟩ := ih hrel₁
      exact ⟨kst₂,
        KSteps.trans (KSteps.one hk1) hk2, hrel₂⟩

/-- Embedded segment execution in the closure
    machine: exact code, pc, environment, stack
    and frame restoration, by simulation.  The
    segment runs in isolation in the control-flow
    machine from pc 0 with no frames and ends just
    past itself with no frames; placed anywhere in
    closure code it does the same there. -/
theorem kSteps_embedded_segment {funcs : List CExpr}
    {lams : List (List KInstr)}
    {segment : List CInstr} {m : Nat}
    {env env' stack stack' : List Int}
    (hokSeg : JumpBackOK segment)
    (hnoRet : NoRet segment)
    (h : CSteps (compileFuncs funcs)
      ⟨segment, 0, env, stack, []⟩
      ⟨segment, m, env', stack', []⟩)
    (code : List KInstr) (pc : Nat)
    (frames : List KFrame)
    (hseg : SegK code pc (segment.map CInstr.toK)) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) lams
      ⟨code, pc, env, stack, frames⟩
      ⟨code, pc + m, env', stack', frames⟩ := by
  have hrel : StateRelK code pc segment
      (compileFuncs funcs) [] frames
      ⟨segment, 0, env, stack, []⟩
      ⟨code, pc, env, stack, frames⟩ :=
    ⟨rfl, rfl, [], [], rfl, rfl,
      Or.inl ⟨rfl, rfl, by simp, rfl, rfl⟩⟩
  obtain ⟨kst', hksteps, hrel'⟩ :=
    kSteps_of_cSteps hseg hokSeg
      (fun body hbody =>
        compileFuncs_jumpBackOK hbody)
      hnoRet h hrel
  obtain ⟨henv, hstack, pushedC, pushedK, hframesC,
    hframesK, hcode⟩ := hrel'
  cases hcode with
  | inl hsegCase =>
      obtain ⟨-, hcodeK, hpcK, -, hpushedK⟩ :=
        hsegCase
      have hframesEq : kst'.frames = frames := by
        rw [hframesK, hpushedK]
        rfl
      have hstate : kst' =
          ⟨code, pc + m, env', stack', frames⟩ := by
        cases kst' with
        | mk code' pc' env'' stack'' frames' =>
            dsimp only at hcodeK hpcK henv hstack
            simp only [KState.mk.injEq]
            exact ⟨hcodeK, by omega, henv, hstack,
              hframesEq⟩
      rw [hstate] at hksteps
      exact hksteps
  | inr hbodyCase =>
      obtain ⟨body, -, -, -, -, bodyFrames, -,
        segFr, -, hpushC, -⟩ := hbodyCase
      have hpushed : pushedC = [] := by
        simpa using hframesC.symm
      rw [hpushC] at hpushed
      cases bodyFrames <;> simp at hpushed

/-- Static shape of a closure-layer value: a
    sum-layer value, or a closure with `w` flat
    captured slots beside its tag. -/
inductive KShape where
  | ofV (s : VShape)
  | clos (w : Nat)
  deriving DecidableEq, Repr

/-- Stack slots a value of this shape occupies:
    tag plus captures for a closure. -/
def KShape.width : KShape → Nat
  | .ofV s => s.width
  | .clos w => w + 1

/-- The integer shape: a lambda body's result and
    an application's shape. -/
def intKShape : KShape :=
  .ofV (.ofD (.ofN .int))

theorem intKShape_width : intKShape.width = 1 :=
  rfl

/-- Closure-layer values.  A closure is its code
    tag (an index into the lambda table, kept as an
    integer slot; creation casts a natural tag, so
    a negative tag can only arise from reading raw
    environment slots and never dispatches) and its
    captured environment, flat integers snapshot by
    value in creation order. -/
inductive KVal where
  | ofV (v : VVal)
  | clos (tag : Int) (caps : List Int)
  deriving DecidableEq, Repr

/-- The shape of a closure-layer value. -/
def KVal.shape : KVal → KShape
  | .ofV v => .ofV v.shape
  | .clos _ caps => .clos caps.length

/-- Flattened stack layout: tag on top, then the
    captures last-first, the order left-to-right
    capture construction leaves. -/
def kSlots : KVal → List Int
  | .ofV v => vSlots v
  | .clos tag caps => tag :: caps.reverse

/-- The slot count of a closure-layer value is its
    shape's width. -/
theorem kSlots_length : ∀ v : KVal,
    (kSlots v).length = v.shape.width
  | .ofV v => by
      simp [kSlots, KVal.shape, KShape.width,
        vSlots_length]
  | .clos _ caps => by
      simp [kSlots, KVal.shape, KShape.width]

/-- An integer-shaped value is an integer leaf with
    one slot. -/
theorem KVal.eq_int_of_shape {v : KVal}
    (h : v.shape = intKShape) :
    ∃ n : Int,
      v = .ofV (.ofD (.ofN (.int n))) ∧
      kSlots v = [n] := by
  cases v with
  | clos tag caps =>
      simp [KVal.shape, intKShape] at h
  | ofV v =>
      cases v with
      | inl other w =>
          simp [KVal.shape, VVal.shape, intKShape]
            at h
      | inr other w =>
          simp [KVal.shape, VVal.shape, intKShape]
            at h
      | ofD v =>
          cases v with
          | record fs =>
              simp [KVal.shape, VVal.shape,
                DVal.shape, intKShape] at h
          | ofN v =>
              cases v with
              | pair l r =>
                  simp [KVal.shape, VVal.shape,
                    DVal.shape, NVal.shape,
                    intKShape] at h
              | int n =>
                  exact ⟨n, rfl, rfl⟩

/-- A contiguous range of environment slots,
    `env[i]`, ..., `env[i+w-1]`, reading 0 past the
    end like `load` does.  This is the captured
    environment a `closVar` reconstruction reads
    back from parked slots. -/
def envRange (env : List Int) : Nat → Nat →
    List Int
  | _, 0 => []
  | i, w + 1 => env.getD i 0 :: envRange env (i + 1) w

theorem envRange_length (env : List Int) :
    ∀ (i w : Nat), (envRange env i w).length = w
  | _, 0 => rfl
  | i, w + 1 => by
      simp [envRange, envRange_length env (i + 1) w]

/-- Shifting the range start past a head slot is
    ranging over the tail. -/
theorem envRange_cons_succ (x : Int)
    (env : List Int) :
    ∀ (i w : Nat),
      envRange (x :: env) (i + 1) w =
        envRange env i w
  | _, 0 => rfl
  | i, w + 1 => by
      have hget :
          (x :: env).getD (i + 1) 0 =
            env.getD i 0 := by
        cases i with
        | zero => rfl
        | succ i => rfl
      simp only [envRange, hget,
        envRange_cons_succ x env (i + 1) w]

/-- Reading back a parked prefix: the range over
    `xs ++ rest` at 0 for `xs.length` slots is
    exactly `xs`. -/
theorem envRange_append (rest : List Int) :
    ∀ xs : List Int,
      envRange (xs ++ rest) 0 xs.length = xs
  | [] => rfl
  | x :: xs => by
      have hget :
          (x :: xs ++ rest).getD 0 0 = x := rfl
      have htail :
          envRange (x :: xs ++ rest) 1 xs.length =
            envRange (xs ++ rest) 0 xs.length :=
        envRange_cons_succ x (xs ++ rest) 0
          xs.length
      simp only [List.length_cons, envRange, hget,
        htail, envRange_append rest xs]

/-- Closure-layer expressions: a sum-layer value,
    closure creation naming a lambda-table tag and
    capturing flat scalar expressions by snapshot,
    application of a closure-valued expression to a
    scalar argument, a branch choosing between two
    closure-layer expressions (so the dispatched
    tag is genuinely dynamic), let-binding a
    value's slots into the environment, reading a
    closure back from parked environment slots at
    offset `i` with `w` captures (captures at
    `i .. i+w-1`, tag at `i+w`, the layout a
    let-bound closure parks in), and integer
    addition of two applications. -/
inductive KExpr where
  | ofV (a : VExpr)
  | lam (tag : Nat) (caps : List SExpr)
  | app (f : KExpr) (arg : SExpr)
  | ite (a b : SExpr) (t e : KExpr)
  | letK (a b : KExpr)
  | closVar (i w : Nat)
  | addK (x y : KExpr)
  deriving DecidableEq, Repr

/-- The static shape of a closure-layer
    expression; `none` when applying a non-closure
    shape, when branches disagree, when a let
    binds a shapeless value, or when adding
    non-integer shapes.  An application is
    integer-shaped: lambda bodies return integers. -/
def KExpr.shapeOf : KExpr → Option KShape
  | .ofV a => a.shapeOf.map .ofV
  | .lam _ caps => some (.clos caps.length)
  | .app f _ =>
      match f.shapeOf with
      | some (.clos _) => some intKShape
      | _ => none
  | .ite _ _ t e =>
      match t.shapeOf, e.shapeOf with
      | some s, some u =>
          if s = u then some s else none
      | _, _ => none
  | .letK a b =>
      match a.shapeOf with
      | some _ => b.shapeOf
      | none => none
  | .closVar _ w => some (.clos w)
  | .addK x y =>
      match x.shapeOf, y.shapeOf with
      | some (.ofV (.ofD (.ofN .int))),
        some (.ofV (.ofD (.ofN .int))) =>
          some intKShape
      | _, _ => none

/-- The capture width an apply site shuffles, from
    the closure expression's static shape. -/
def KExpr.closWidth (f : KExpr) : Nat :=
  match f.shapeOf with
  | some (.clos w) => w
  | _ => 0

/-- The slot width a let binding parks, from the
    bound expression's static shape. -/
def KExpr.widthOf (a : KExpr) : Nat :=
  match a.shapeOf with
  | some s => s.width
  | none => 0

/-- A lambda table is well-shaped when every body
    is integer-shaped, the application shape. -/
def LamWF (lams : List KExpr) : Prop :=
  ∀ body ∈ lams, body.shapeOf = some intKShape

/-- Source evaluation; `none` on fuel exhaustion,
    applying a non-closure or a negative/unknown
    tag, or adding non-integers.  Creation
    snapshots the capture values; application
    dispatches on the tag into the lambda table
    and runs the body with environment
    `arg :: captures` -- the argument at `var 0`,
    capture `i` at `var (i+1)`, nothing of the
    apply site visible.  Fuel bounds application
    nesting, recursion by re-creation included. -/
def kEval : Nat → List CExpr → List KExpr →
    List Int → KExpr → Option KVal
  | 0, _, _, _, _ => none
  | fuel + 1, funcs, _, env, .ofV a =>
      (vEval fuel funcs env a).map .ofV
  | _ + 1, _, _, env, .lam tag caps =>
      some (.clos (tag : Int)
        (caps.map (sEval env)))
  | fuel + 1, funcs, lams, env, .app f arg =>
      match kEval fuel funcs lams env f with
      | some (.clos tag caps) =>
          if 0 ≤ tag then
            match lams[tag.toNat]? with
            | some body =>
                kEval fuel funcs lams
                  (sEval env arg :: caps) body
            | none => none
          else none
      | _ => none
  | fuel + 1, funcs, lams, env, .ite a b t e =>
      if sEval env a < sEval env b then
        kEval fuel funcs lams env t
      else kEval fuel funcs lams env e
  | fuel + 1, funcs, lams, env, .letK a b =>
      match kEval fuel funcs lams env a with
      | some v =>
          kEval fuel funcs lams
            ((kSlots v).reverse ++ env) b
      | none => none
  | _ + 1, _, _, env, .closVar i w =>
      some (.clos (env.getD (i + w) 0)
        (envRange env i w))
  | fuel + 1, funcs, lams, env, .addK x y =>
      match kEval fuel funcs lams env x,
          kEval fuel funcs lams env y with
      | some (.ofV (.ofD (.ofN (.int m)))),
        some (.ofV (.ofD (.ofN (.int n)))) =>
          some (.ofV (.ofD (.ofN (.int (m + n)))))
      | _, _ => none

/-- Beta: applying a freshly created closure runs
    the named body with the argument and the
    snapshot captures bound, whatever the apply
    site's environment. -/
theorem kEval_app_lam {fuel : Nat}
    {funcs : List CExpr} {lams : List KExpr}
    {env : List Int} {tag : Nat}
    {caps : List SExpr} {arg : SExpr}
    {body : KExpr} (hbody : lams[tag]? = some body) :
    kEval (fuel + 1) funcs lams env
        (.app (.lam tag caps) arg) =
      kEval fuel funcs lams
        (sEval env arg :: caps.map (sEval env))
        body := by
  have htag : ((tag : Int)).toNat = tag :=
    Int.toNat_natCast tag
  cases fuel with
  | zero => simp [kEval]
  | succ fuel => simp [kEval, htag, hbody]

/-- Captured-variable projection: in a body
    entered by dispatch, `var (i+1)` reads capture
    `i` of the snapshot, and `var 0` the argument. -/
theorem clos_capture_projection
    (arg : Int) (caps : List Int) (i : Nat) :
    (arg :: caps).getD (i + 1) 0 =
      caps.getD i 0 ∧
    (arg :: caps).getD 0 0 = arg :=
  ⟨by cases i with
     | zero => rfl
     | succ i => rfl, rfl⟩

/-- Beta through a let binding: a let-bound closure
    read back with `closVar` and applied runs the
    named body with the creation-time captures --
    the snapshot, not whatever the environment
    holds at the apply site. -/
theorem kEval_letK_closVar_app {fuel : Nat}
    {funcs : List CExpr} {lams : List KExpr}
    {env : List Int} {tag : Nat}
    {caps : List SExpr} {arg : SExpr}
    {body : KExpr} (hbody : lams[tag]? = some body) :
    kEval (fuel + 2) funcs lams env
        (.letK (.lam tag caps)
          (.app (.closVar 0 caps.length) arg)) =
      kEval fuel funcs lams
        (sEval
            ((caps.map (sEval env)) ++
              ((tag : Int) :: env)) arg ::
          caps.map (sEval env))
        body := by
  have hslots :
      (kSlots (.clos (tag : Int)
          (caps.map (sEval env)))).reverse =
        caps.map (sEval env) ++ [(tag : Int)] := by
    simp [kSlots, List.reverse_cons]
  have henv :
      (kSlots (.clos (tag : Int)
          (caps.map (sEval env)))).reverse ++ env =
        caps.map (sEval env) ++
          ((tag : Int) :: env) := by
    rw [hslots]
    simp [List.append_assoc]
  have hrange :
      envRange
          (caps.map (sEval env) ++
            ((tag : Int) :: env))
          0 caps.length =
        caps.map (sEval env) := by
    have h := envRange_append
      ((tag : Int) :: env) (caps.map (sEval env))
    simpa using h
  have htagSlot :
      (caps.map (sEval env) ++
          ((tag : Int) :: env)).getD
          (0 + caps.length) 0 = (tag : Int) := by
    simp
  have htag : ((tag : Int)).toNat = tag :=
    Int.toNat_natCast tag
  cases fuel with
  | zero => simp [kEval]
  | succ fuel =>
      simp [kEval, henv, hrange, htag,
        hbody]

/-- Branch beta: the taken side of an `ite` is the
    value, so a branch-chosen closure is the one
    whose tag dispatches. -/
theorem kEval_ite_true {fuel : Nat}
    {funcs : List CExpr} {lams : List KExpr}
    {env : List Int} {a b : SExpr}
    {t e : KExpr} (h : sEval env a < sEval env b) :
    kEval (fuel + 1) funcs lams env (.ite a b t e) =
      kEval fuel funcs lams env t := by
  simp [kEval, h]

theorem kEval_ite_false {fuel : Nat}
    {funcs : List CExpr} {lams : List KExpr}
    {env : List Int} {a b : SExpr}
    {t e : KExpr}
    (h : ¬ sEval env a < sEval env b) :
    kEval (fuel + 1) funcs lams env (.ite a b t e) =
      kEval fuel funcs lams env e := by
  simp [kEval, h]

/-- Inverting an application shape: the applied
    expression is closure-shaped and the result is
    the integer shape. -/
theorem KExpr.shapeOf_app_inv {f : KExpr}
    {arg : SExpr} {s : KShape}
    (h : (KExpr.app f arg).shapeOf = some s) :
    ∃ w, f.shapeOf = some (.clos w) ∧
      s = intKShape := by
  cases hf : f.shapeOf with
  | none => simp [KExpr.shapeOf, hf] at h
  | some sh =>
      cases sh with
      | ofV v => simp [KExpr.shapeOf, hf] at h
      | clos w =>
          simp only [KExpr.shapeOf, hf] at h
          injection h with h
          exact ⟨w, rfl, h.symm⟩

/-- Inverting a branch shape: both sides have the
    branch's shape. -/
theorem KExpr.shapeOf_ite_inv {a b : SExpr}
    {t e : KExpr} {s : KShape}
    (h : (KExpr.ite a b t e).shapeOf = some s) :
    t.shapeOf = some s ∧ e.shapeOf = some s := by
  cases ht : t.shapeOf with
  | none => simp [KExpr.shapeOf, ht] at h
  | some u =>
      cases he : e.shapeOf with
      | none => simp [KExpr.shapeOf, ht, he] at h
      | some v =>
          by_cases huv : u = v
          · subst huv
            simp only [KExpr.shapeOf, ht, he] at h
            injection h with h
            exact ⟨congrArg some h,
              congrArg some h⟩
          · simp [KExpr.shapeOf, ht, he, huv] at h

/-- Inverting a let shape: the bound expression
    has a shape and the body has the let's shape. -/
theorem KExpr.shapeOf_letK_inv {a b : KExpr}
    {s : KShape}
    (h : (KExpr.letK a b).shapeOf = some s) :
    ∃ u, a.shapeOf = some u ∧
      b.shapeOf = some s := by
  cases ha : a.shapeOf with
  | none => simp [KExpr.shapeOf, ha] at h
  | some u =>
      simp only [KExpr.shapeOf, ha] at h
      exact ⟨u, rfl, h⟩

/-- Inverting an addition shape: both operands
    are integer-shaped. -/
theorem KExpr.shapeOf_addK_inv {x y : KExpr}
    {s : KShape}
    (h : (KExpr.addK x y).shapeOf = some s) :
    x.shapeOf = some intKShape ∧
      y.shapeOf = some intKShape ∧
      s = intKShape := by
  cases hx : x.shapeOf with
  | none => simp [KExpr.shapeOf, hx] at h
  | some u =>
      cases hy : y.shapeOf with
      | none => simp [KExpr.shapeOf, hx, hy] at h
      | some v =>
          cases u with
          | clos w =>
              simp [KExpr.shapeOf, hx, hy] at h
          | ofV u =>
              cases v with
              | clos w =>
                  simp [KExpr.shapeOf, hx, hy] at h
              | ofV v =>
                  cases u with
                  | sum l r =>
                      simp [KExpr.shapeOf, hx, hy]
                        at h
                  | ofD u =>
                      cases v with
                      | sum l r =>
                          simp [KExpr.shapeOf, hx,
                            hy] at h
                      | ofD v =>
                          cases u with
                          | record fs =>
                              simp [KExpr.shapeOf, hx,
                                hy] at h
                          | ofN u =>
                              cases v with
                              | record fs =>
                                  simp [KExpr.shapeOf,
                                    hx, hy] at h
                              | ofN v =>
                                  cases u with
                                  | pair l r =>
                                      simp [KExpr.shapeOf,
                                        hx, hy] at h
                                  | int =>
                                      cases v with
                                      | pair l r =>
                                          simp
                                            [KExpr.shapeOf,
                                              hx, hy] at h
                                      | int =>
                                          simp only
                                            [KExpr.shapeOf,
                                              hx, hy] at h
                                          injection h
                                            with h
                                          exact ⟨rfl, rfl,
                                            h.symm⟩

/-- Shape soundness under a static shape and a
    well-shaped lambda table: a well-shaped
    expression that evaluates produces a value of
    exactly that shape, so compile-time capture
    widths and parking widths match run-time slot
    counts.  By fuel induction, since an
    application's body is a table entry, not a
    subexpression. -/
theorem kEval_shapeOf {funcs : List CExpr}
    {lams : List KExpr} (hwf : LamWF lams) :
    ∀ (fuel : Nat) (env : List Int) (a : KExpr)
      (s : KShape) (v : KVal),
      a.shapeOf = some s →
      kEval fuel funcs lams env a = some v →
      v.shape = s := by
  intro fuel
  induction fuel with
  | zero =>
      intro env a s v _ h
      simp [kEval] at h
  | succ fuel ih =>
      intro env a s v hs h
      cases a with
      | ofV a =>
          cases hv : vEval fuel funcs env a with
          | none => simp [kEval, hv] at h
          | some w =>
              simp only [kEval, hv, Option.map_some]
                at h
              injection h with h
              subst h
              cases ha : a.shapeOf with
              | none =>
                  simp [KExpr.shapeOf, ha] at hs
              | some t =>
                  simp only [KExpr.shapeOf, ha,
                    Option.map_some] at hs
                  injection hs with hs
                  have hw := vEval_shapeOf env a t w
                    ha hv
                  simp [KVal.shape, hw, ← hs]
      | lam tag caps =>
          simp only [kEval] at h
          injection h with h
          subst h
          simp only [KExpr.shapeOf] at hs
          injection hs with hs
          simp [KVal.shape, ← hs]
      | app f arg =>
          obtain ⟨w, hf, rfl⟩ :=
            KExpr.shapeOf_app_inv hs
          cases hfEval :
              kEval fuel funcs lams env f with
          | none => simp [kEval, hfEval] at h
          | some fv =>
              cases fv with
              | ofV wv =>
                  have hshape := ih env f (.clos w)
                    (.ofV wv) hf hfEval
                  simp [KVal.shape] at hshape
              | clos tag caps =>
                  by_cases htag : 0 ≤ tag
                  · cases hbody : lams[tag.toNat]? with
                    | none =>
                        simp [kEval, hfEval, htag,
                          hbody] at h
                    | some body =>
                        have hmem : body ∈ lams :=
                          List.mem_of_getElem? hbody
                        simp only [kEval, hfEval,
                          if_pos htag, hbody] at h
                        exact ih
                          (sEval env arg :: caps)
                          body intKShape v
                          (hwf body hmem) h
                  · simp [kEval, hfEval, htag] at h
      | ite a b t e =>
          obtain ⟨ht, he⟩ :=
            KExpr.shapeOf_ite_inv hs
          by_cases hlt : sEval env a < sEval env b
          · simp only [kEval, if_pos hlt] at h
            exact ih env t s v ht h
          · simp only [kEval, if_neg hlt] at h
            exact ih env e s v he h
      | letK a b =>
          obtain ⟨u, ha, hb⟩ :=
            KExpr.shapeOf_letK_inv hs
          cases haEval :
              kEval fuel funcs lams env a with
          | none => simp [kEval, haEval] at h
          | some w =>
              simp only [kEval, haEval] at h
              exact ih ((kSlots w).reverse ++ env)
                b s v hb h
      | closVar i w =>
          simp only [kEval] at h
          injection h with h
          subst h
          simp only [KExpr.shapeOf] at hs
          injection hs with hs
          simp [KVal.shape, envRange_length, ← hs]
      | addK x y =>
          obtain ⟨hx, hy, rfl⟩ :=
            KExpr.shapeOf_addK_inv hs
          cases hxEval :
              kEval fuel funcs lams env x with
          | none => simp [kEval, hxEval] at h
          | some xv =>
              cases hyEval :
                  kEval fuel funcs lams env y with
              | none =>
                  simp [kEval, hxEval, hyEval] at h
              | some yv =>
                  have hxs := ih env x intKShape xv
                    hx hxEval
                  have hys := ih env y intKShape yv
                    hy hyEval
                  obtain ⟨m, rfl, -⟩ :=
                    KVal.eq_int_of_shape hxs
                  obtain ⟨n, rfl, -⟩ :=
                    KVal.eq_int_of_shape hys
                  simp only [kEval, hxEval, hyEval]
                    at h
                  injection h with h
                  subst h
                  rfl

/-- Capture construction: each capture expression
    compiles to its embedded straight-line segment,
    left to right, so the captures land last-first
    under the tag pushed after them. -/
def compileCaps : List SExpr → List KInstr
  | [] => []
  | c :: rest =>
      ((compile c).map CInstr.base).map CInstr.toK ++
        compileCaps rest

/-- Compilation: sum-layer leaves embed; creation
    builds the captures then pushes the tag;
    application builds the closure, then the
    argument, then dispatches indirectly with the
    static capture width; a branch is the existing
    compare-and-jump over the two compiled sides;
    a let parks the bound value's slots in the
    environment while the body runs and unbinds
    them after; `closVar` reloads the parked
    captures and tag; addition is the base add. -/
def compileK : KExpr → List KInstr
  | .ofV a => (compileV a).map CInstr.toK
  | .lam tag caps =>
      compileCaps caps ++ [.base (.push (tag : Int))]
  | .app f arg =>
      compileK f ++
        (((compile arg).map CInstr.base).map
            CInstr.toK ++
          [.callInd f.closWidth])
  | .ite a b t e =>
      (((compile a).map CInstr.base).map CInstr.toK ++
        ((compile b).map CInstr.base).map
          CInstr.toK) ++
        ([.jumpIfLtFwd ((compileK e).length + 1)] ++
          (compileK e ++
            ([.jumpFwd (compileK t).length] ++
              compileK t)))
  | .letK a b =>
      compileK a ++
        ((List.replicate a.widthOf
            (.base .bind)).map CInstr.toK ++
          (compileK b ++
            (List.replicate a.widthOf
              (.base .unbind)).map CInstr.toK))
  | .closVar i w =>
      (loadSeq i w).map CInstr.toK ++
        [.base (.load (i + w))]
  | .addK x y =>
      compileK x ++ (compileK y ++ [.base .add])

/-- Each lambda body compiles to its own segment
    ending in `ret`, the dispatch target table. -/
def compileLams (lams : List KExpr) :
    List (List KInstr) :=
  lams.map (fun body => compileK body ++ [.ret])

theorem compileLams_get {lams : List KExpr}
    {tag : Nat} {body : KExpr}
    (h : lams[tag]? = some body) :
    (compileLams lams)[tag]? =
      some (compileK body ++ [.ret]) := by
  simp [compileLams, h]

/-- Embedded sum-layer segment execution in the
    closure machine, by simulation. -/
theorem kSteps_compileV_segment {fuel : Nat}
    {funcs : List CExpr}
    {lams : List (List KInstr)} {env : List Int}
    {a : VExpr} {v : VVal}
    (hs : a.shapeOf = some v.shape)
    (h : vEval fuel funcs env a = some v)
    (code : List KInstr) (pc : Nat)
    (stack : List Int) (frames : List KFrame)
    (hseg : SegK code pc
      ((compileV a).map CInstr.toK)) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) lams
      ⟨code, pc, env, stack, frames⟩
      ⟨code, pc + (compileV a).length, env,
        vSlots v ++ stack, frames⟩ := by
  have hcsteps := compileV_preserves env a v hs h
    (compileV a) 0 stack [] (Seg.self _)
  simp only [Nat.zero_add] at hcsteps
  exact kSteps_embedded_segment
    (lams := lams) (compileV_jumpBackOK a)
    (compileV_noRet a) hcsteps code pc frames hseg

/-- Embedded straight-line segment execution: a
    compiled scalar expression pushes its value. -/
theorem kSteps_base_segment {funcs : List CExpr}
    {lams : List (List KInstr)} (e : SExpr)
    (code : List KInstr) (pc : Nat)
    (env stack : List Int) (frames : List KFrame)
    (hseg : SegK code pc
      (((compile e).map CInstr.base).map
        CInstr.toK)) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) lams
      ⟨code, pc, env, stack, frames⟩
      ⟨code, pc + (compile e).length, env,
        sEval env e :: stack, frames⟩ := by
  have hcsteps := steps_compile_base
    (funcs := compileFuncs funcs) e
    ((compile e).map CInstr.base) 0 env stack []
    (Seg.self _)
  simp only [Nat.zero_add] at hcsteps
  exact kSteps_embedded_segment (lams := lams)
    (JumpBackOK.map_base (compile e))
    (NoRet.map_base (compile e)) hcsteps code pc
    frames hseg

/-- Parking `n` slots in the closure machine:
    embedded binds move the top `n` stack slots
    onto the environment, reversed. -/
theorem kSteps_binds {funcs : List CExpr}
    {lams : List (List KInstr)} (n : Nat)
    (xs : List Int) (hxs : xs.length = n)
    (code : List KInstr) (pc : Nat)
    (env stack : List Int) (frames : List KFrame)
    (hseg : SegK code pc
      ((List.replicate n (.base .bind)).map
        CInstr.toK)) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) lams
      ⟨code, pc, env, xs ++ stack, frames⟩
      ⟨code, pc + n, xs.reverse ++ env, stack,
        frames⟩ := by
  have hcsteps := steps_binds
    (funcs := compileFuncs funcs) n xs hxs
    (List.replicate n (.base .bind)) 0 env stack []
    (Seg.self _)
  simp only [Nat.zero_add] at hcsteps
  exact kSteps_embedded_segment (lams := lams)
    (JumpBackOK.replicate (by simp))
    (NoRet.replicate (by simp)) hcsteps code pc
    frames hseg

/-- Discarding `n` parked slots in the closure
    machine: embedded unbinds remove the top `n`
    environment slots, stack untouched. -/
theorem kSteps_unbinds {funcs : List CExpr}
    {lams : List (List KInstr)} (n : Nat)
    (xs : List Int) (hxs : xs.length = n)
    (code : List KInstr) (pc : Nat)
    (env stack : List Int) (frames : List KFrame)
    (hseg : SegK code pc
      ((List.replicate n (.base .unbind)).map
        CInstr.toK)) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) lams
      ⟨code, pc, xs ++ env, stack, frames⟩
      ⟨code, pc + n, env, stack, frames⟩ := by
  have hcsteps := steps_unbinds
    (funcs := compileFuncs funcs) n xs hxs
    (List.replicate n (.base .unbind)) 0 env stack
    [] (Seg.self _)
  simp only [Nat.zero_add] at hcsteps
  exact kSteps_embedded_segment (lams := lams)
    (JumpBackOK.replicate (by simp))
    (NoRet.replicate (by simp)) hcsteps code pc
    frames hseg

/-- Loading a contiguous environment range pushes
    that range reversed, reading 0 past the end
    exactly as `load` does -- no length bound. -/
theorem steps_loadSeq_range
    {funcs : List (List CInstr)} :
    ∀ (m k : Nat) (code : List CInstr) (pc : Nat)
      (env stack : List Int) (frames : List Frame),
      Seg code pc (loadSeq k m) →
      CSteps funcs ⟨code, pc, env, stack, frames⟩
        ⟨code, pc + m, env,
          (envRange env k m).reverse ++ stack,
          frames⟩ := by
  intro m
  induction m with
  | zero =>
      intro k code pc env stack frames _
      simpa [envRange] using CSteps.refl
        (⟨code, pc, env, stack, frames⟩ : CState)
  | succ m ih =>
      intro k code pc env stack frames hseg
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
          (env.getD k 0 :: stack) frames hseg'.tail)
      have hpc : pc + 1 + m = pc + (m + 1) := by
        omega
      rw [hpc] at hsteps
      have hid : (envRange env k (m + 1)).reverse =
          (envRange env (k + 1) m).reverse ++
            [env.getD k 0] := by
        simp [envRange, List.reverse_cons]
      rw [hid]
      simpa [List.append_assoc] using hsteps

/-- Embedded range load in the closure machine:
    the parked captures come back last-first. -/
theorem kSteps_loadSeq_range {funcs : List CExpr}
    {lams : List (List KInstr)} (w i : Nat)
    (code : List KInstr) (pc : Nat)
    (env stack : List Int) (frames : List KFrame)
    (hseg : SegK code pc
      ((loadSeq i w).map CInstr.toK)) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) lams
      ⟨code, pc, env, stack, frames⟩
      ⟨code, pc + w, env,
        (envRange env i w).reverse ++ stack,
        frames⟩ := by
  have hcsteps := steps_loadSeq_range
    (funcs := compileFuncs funcs) w i
    (loadSeq i w) 0 env stack [] (Seg.self _)
  simp only [Nat.zero_add] at hcsteps
  exact kSteps_embedded_segment (lams := lams)
    (JumpBackOK.loadSeq i w) (NoRet.loadSeq i w)
    hcsteps code pc frames hseg

/-- Capture construction preservation: compiled
    captures push their snapshot values last-first,
    environment and frames restored. -/
theorem compileCaps_preserves {funcs : List CExpr}
    {lams : List (List KInstr)} :
    ∀ (caps : List SExpr) (code : List KInstr)
      (pc : Nat) (env stack : List Int)
      (frames : List KFrame),
      SegK code pc (compileCaps caps) →
      KSteps ((compileFuncs funcs).map
          (List.map CInstr.toK)) lams
        ⟨code, pc, env, stack, frames⟩
        ⟨code, pc + (compileCaps caps).length, env,
          (caps.map (sEval env)).reverse ++ stack,
          frames⟩ := by
  intro caps
  induction caps with
  | nil =>
      intro code pc env stack frames _
      simpa [compileCaps] using KSteps.refl
        (⟨code, pc, env, stack, frames⟩ : KState)
  | cons c rest ih =>
      intro code pc env stack frames hseg
      have hseg' : SegK code pc
          (((compile c).map CInstr.base).map
              CInstr.toK ++
            compileCaps rest) := hseg
      have h1 := kSteps_base_segment
        (funcs := funcs) (lams := lams) c code pc
        env stack frames
        (hseg'.append_left _)
      have h2 := ih code
        (pc + (compile c).length) env
        (sEval env c :: stack) frames (by
          have h := hseg'.append_right
            (compileCaps rest)
          simp only [List.length_map] at h
          exact h)
      have hsteps := KSteps.trans h1 h2
      have hpc : pc + (compile c).length +
            (compileCaps rest).length =
          pc + (compileCaps (c :: rest)).length := by
        simp [compileCaps, List.length_append]
        omega
      rw [hpc] at hsteps
      have hstack :
          (List.map (sEval env) (c :: rest)).reverse ++
              stack =
            (List.map (sEval env) rest).reverse ++
              sEval env c :: stack := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hstack]
      exact hsteps

/-- Closure preservation: a well-shaped compiled
    closure expression, placed anywhere, steps to
    just past itself with exactly the source
    value's slots pushed and environment/frames
    restored, whenever the source evaluates within
    its fuel and the lambda table is well-shaped.
    By fuel induction: an application's body is a
    table entry evaluated at one less fuel, entered
    by the indirect dispatch and left by `ret`. -/
theorem compileK_preserves {funcs : List CExpr}
    {lams : List KExpr} (hwf : LamWF lams) :
    ∀ (fuel : Nat) (env : List Int) (a : KExpr)
      (v : KVal),
      a.shapeOf = some v.shape →
      kEval fuel funcs lams env a = some v →
      ∀ (code : List KInstr) (pc : Nat)
        (stack : List Int) (frames : List KFrame),
        SegK code pc (compileK a) →
        KSteps ((compileFuncs funcs).map
            (List.map CInstr.toK)) (compileLams lams)
          ⟨code, pc, env, stack, frames⟩
          ⟨code, pc + (compileK a).length, env,
            kSlots v ++ stack, frames⟩ := by
  intro fuel
  induction fuel with
  | zero =>
      intro env a v _ h
      simp [kEval] at h
  | succ fuel ih =>
      intro env a v hs h code pc stack frames hseg
      cases a with
      | ofV a =>
          cases hv : vEval fuel funcs env a with
          | none => simp [kEval, hv] at h
          | some w =>
              simp only [kEval, hv, Option.map_some]
                at h
              injection h with h
              subst h
              have hsa : a.shapeOf = some w.shape := by
                cases ha : a.shapeOf with
                | none =>
                    simp [KExpr.shapeOf, ha] at hs
                | some t =>
                    simp only [KExpr.shapeOf, ha,
                      Option.map_some, KVal.shape] at hs
                    injection hs with hs
                    injection hs with hs
                    exact congrArg some hs
              have hsteps := kSteps_compileV_segment
                (lams := compileLams lams) hsa hv code
                pc stack frames hseg
              simpa [compileK, kSlots] using hsteps
      | lam tag caps =>
          simp only [kEval] at h
          injection h with h
          subst h
          have hseg' : SegK code pc
              (compileCaps caps ++
                [.base (.push (tag : Int))]) := hseg
          have h1 := compileCaps_preserves
            (funcs := funcs)
            (lams := compileLams lams) caps code pc
            env stack frames (hseg'.append_left _)
          have hhead := (hseg'.append_right
            [.base (.push (tag : Int))]).head
          have hstep : kStep
              ((compileFuncs funcs).map
                (List.map CInstr.toK))
              (compileLams lams)
              ⟨code, pc + (compileCaps caps).length,
                env,
                (caps.map (sEval env)).reverse ++
                  stack, frames⟩ =
              some ⟨code,
                pc + (compileCaps caps).length + 1,
                env,
                (tag : Int) ::
                  (caps.map (sEval env)).reverse ++
                    stack, frames⟩ := by
            simp [kStep, hhead, execInstr]
          have hsteps := KSteps.trans h1
            (KSteps.one hstep)
          have hpc : pc + (compileCaps caps).length +
                1 =
              pc + (compileK (.lam tag caps)).length := by
            simp only [compileK, List.length_append,
              List.length_singleton]
            omega
          rw [hpc] at hsteps
          simpa [kSlots] using hsteps
      | app f arg =>
          obtain ⟨w, hfshape, hvshape⟩ :=
            KExpr.shapeOf_app_inv hs
          cases hfEval :
              kEval fuel funcs lams env f with
          | none => simp [kEval, hfEval] at h
          | some fv =>
              cases fv with
              | ofV wv =>
                  have hshape := kEval_shapeOf hwf fuel
                    env f (.clos w) (.ofV wv) hfshape
                    hfEval
                  simp [KVal.shape] at hshape
              | clos tag caps =>
                  by_cases htag : 0 ≤ tag
                  · cases hbody : lams[tag.toNat]? with
                    | none =>
                        simp [kEval, hfEval, htag,
                          hbody] at h
                    | some body =>
                        simp only [kEval, hfEval,
                          if_pos htag, hbody] at h
                        have hcaplen : caps.length = w := by
                          have hshape :=
                            kEval_shapeOf hwf fuel env f
                              (.clos w) (.clos tag caps)
                              hfshape hfEval
                          simpa [KVal.shape] using hshape
                        have hwidth : f.closWidth = w := by
                          simp [KExpr.closWidth, hfshape]
                        have hseg' : SegK code pc
                            (compileK f ++
                              (((compile arg).map
                                  CInstr.base).map
                                  CInstr.toK ++
                                [.callInd
                                  f.closWidth])) :=
                          hseg
                        have h1 := ih env f
                          (.clos tag caps)
                          (by rw [hfshape]
                              simp [KVal.shape, hcaplen])
                          hfEval code pc stack frames
                          (hseg'.append_left _)
                        have hsegArg := (hseg'.append_right
                          (((compile arg).map
                              CInstr.base).map
                              CInstr.toK ++
                            [.callInd f.closWidth]))
                        have h2 := kSteps_base_segment
                          (funcs := funcs)
                          (lams := compileLams lams) arg
                          code (pc + (compileK f).length)
                          env
                          (kSlots (.clos tag caps) ++
                            stack) frames
                          (hsegArg.append_left _)
                        have hhead :=
                          (hsegArg.append_right
                            [.callInd
                              f.closWidth]).head
                        simp only [List.length_map] at hhead
                        have htake :
                            (caps.reverse ++
                                stack).take w =
                              caps.reverse := by
                          rw [← hcaplen]
                          simp
                        have hdrop :
                            (caps.reverse ++
                                stack).drop w =
                              stack := by
                          rw [← hcaplen]
                          simp
                        have hstep : kStep
                            ((compileFuncs funcs).map
                              (List.map CInstr.toK))
                            (compileLams lams)
                            ⟨code,
                              pc + (compileK f).length +
                                (compile arg).length,
                              env,
                              sEval env arg ::
                                kSlots (.clos tag caps) ++
                                  stack, frames⟩ =
                            some ⟨compileK body ++
                                [.ret], 0,
                              sEval env arg :: caps,
                              stack,
                              ⟨code,
                                pc + (compileK f).length +
                                  (compile arg).length +
                                  1, env⟩ ::
                                frames⟩ := by
                          simp [kStep, hhead, kSlots,
                            hwidth, htake, hdrop,
                            compileLams_get hbody, htag,
                            hcaplen]
                        have hmem : body ∈ lams :=
                          List.mem_of_getElem? hbody
                        have h3 := ih
                          (sEval env arg :: caps) body v
                          (by rw [hwf body hmem,
                            hvshape]) h
                          (compileK body ++ [.ret]) 0
                          stack
                          (⟨code,
                            pc + (compileK f).length +
                              (compile arg).length + 1,
                            env⟩ :: frames)
                          ((SegK.self
                            (compileK body ++
                              [.ret])).append_left _)
                        simp only [Nat.zero_add] at h3
                        have hretHead :
                            (compileK body ++
                                [.ret])[
                              (compileK body).length]? =
                              some KInstr.ret := by
                          simp
                        have hret : kStep
                            ((compileFuncs funcs).map
                              (List.map CInstr.toK))
                            (compileLams lams)
                            ⟨compileK body ++ [.ret],
                              (compileK body).length,
                              sEval env arg :: caps,
                              kSlots v ++ stack,
                              ⟨code,
                                pc + (compileK f).length +
                                  (compile arg).length +
                                  1, env⟩ ::
                                frames⟩ =
                            some ⟨code,
                              pc + (compileK f).length +
                                (compile arg).length + 1,
                              env, kSlots v ++ stack,
                              frames⟩ := by
                          simp [kStep]
                        have hsteps :=
                          KSteps.trans h1
                            (KSteps.trans h2
                              (KSteps.trans
                                (KSteps.one hstep)
                                (KSteps.trans h3
                                  (KSteps.one hret))))
                        have hpc : pc +
                              (compileK f).length +
                              (compile arg).length + 1 =
                            pc + (compileK
                              (.app f arg)).length := by
                          simp only [compileK,
                            List.length_append,
                            List.length_singleton,
                            List.length_map]
                          omega
                        rw [hpc] at hsteps
                        exact hsteps
                  · simp [kEval, hfEval, htag] at h
      | ite a b t e =>
          obtain ⟨ht, he⟩ :=
            KExpr.shapeOf_ite_inv hs
          have hseg' : SegK code pc
              ((((compile a).map CInstr.base).map
                  CInstr.toK ++
                ((compile b).map CInstr.base).map
                  CInstr.toK) ++
                ([.jumpIfLtFwd
                    ((compileK e).length + 1)] ++
                  (compileK e ++
                    ([.jumpFwd
                        (compileK t).length] ++
                      compileK t)))) := hseg
          have hsegCond := hseg'.append_left _
          have h1 := kSteps_base_segment
            (funcs := funcs)
            (lams := compileLams lams) a code pc env
            stack frames (hsegCond.append_left _)
          have hsegB := hsegCond.append_right
            (((compile b).map CInstr.base).map
              CInstr.toK)
          simp only [List.length_map] at hsegB
          have h2 := kSteps_base_segment
            (funcs := funcs)
            (lams := compileLams lams) b code
            (pc + (compile a).length) env
            (sEval env a :: stack) frames hsegB
          have hsegRest := hseg'.append_right
            ([.jumpIfLtFwd ((compileK e).length + 1)] ++
              (compileK e ++
                ([.jumpFwd (compileK t).length] ++
                  compileK t)))
          simp only [List.length_append,
            List.length_map] at hsegRest
          have hhead : code[pc + (compile a).length +
                (compile b).length]? =
              some (.jumpIfLtFwd
                ((compileK e).length + 1)) := by
            have h := hsegRest.head
            have hpc : pc + (compile a).length +
                  (compile b).length =
                pc + ((compile a).length +
                  (compile b).length) := by omega
            rw [hpc]
            exact h
          by_cases hlt : sEval env a < sEval env b
          · simp only [kEval, if_pos hlt] at h
            have hstep : kStep
                ((compileFuncs funcs).map
                  (List.map CInstr.toK))
                (compileLams lams)
                ⟨code,
                  pc + (compile a).length +
                    (compile b).length, env,
                  sEval env b :: sEval env a :: stack,
                  frames⟩ =
                some ⟨code,
                  pc + (compile a).length +
                    (compile b).length + 1 +
                    ((compileK e).length + 1), env,
                  stack, frames⟩ := by
              simp [kStep, hhead, hlt]
            have hsegT := (hsegRest.tail.append_right
              ([.jumpFwd (compileK t).length] ++
                compileK t)).append_right
              (compileK t)
            simp only [List.length_singleton] at hsegT
            have h3 := ih env t v ht h code
              (pc + (compile a).length +
                (compile b).length + 1 +
                ((compileK e).length + 1)) stack
              frames (by
                have hpc : pc + (compile a).length +
                      (compile b).length + 1 +
                      ((compileK e).length + 1) =
                    pc + ((compile a).length +
                      (compile b).length) + 1 +
                      (compileK e).length + 1 := by
                  omega
                rw [hpc]
                exact hsegT)
            have hsteps := KSteps.trans h1
              (KSteps.trans h2
                (KSteps.trans (KSteps.one hstep) h3))
            have hpc : pc + (compile a).length +
                  (compile b).length + 1 +
                  ((compileK e).length + 1) +
                  (compileK t).length =
                pc + (compileK
                  (.ite a b t e)).length := by
              simp [compileK, List.length_append]
              omega
            rw [hpc] at hsteps
            exact hsteps
          · simp only [kEval, if_neg hlt] at h
            have hstep : kStep
                ((compileFuncs funcs).map
                  (List.map CInstr.toK))
                (compileLams lams)
                ⟨code,
                  pc + (compile a).length +
                    (compile b).length, env,
                  sEval env b :: sEval env a :: stack,
                  frames⟩ =
                some ⟨code,
                  pc + (compile a).length +
                    (compile b).length + 1, env,
                  stack, frames⟩ := by
              simp [kStep, hhead, hlt]
            have hsegE := hsegRest.tail.append_left
              (compileK e)
            have h3 := ih env e v he h code
              (pc + (compile a).length +
                (compile b).length + 1) stack frames
              (by
                have hpc : pc + (compile a).length +
                      (compile b).length + 1 =
                    pc + ((compile a).length +
                      (compile b).length) + 1 := by
                  omega
                rw [hpc]
                exact hsegE)
            have hsegJump := (hsegRest.tail.append_right
              ([.jumpFwd (compileK t).length] ++
                compileK t)).head
            have hjump : kStep
                ((compileFuncs funcs).map
                  (List.map CInstr.toK))
                (compileLams lams)
                ⟨code,
                  pc + (compile a).length +
                    (compile b).length + 1 +
                    (compileK e).length, env,
                  kSlots v ++ stack, frames⟩ =
                some ⟨code,
                  pc + (compile a).length +
                    (compile b).length + 1 +
                    (compileK e).length + 1 +
                    (compileK t).length, env,
                  kSlots v ++ stack, frames⟩ := by
              have hsegJump' :
                  code[pc + (compile a).length +
                      (compile b).length + 1 +
                      (compileK e).length]? =
                    some (.jumpFwd
                      (compileK t).length) := by
                have hpc : pc + (compile a).length +
                      (compile b).length + 1 +
                      (compileK e).length =
                    pc + ((compile a).length +
                      (compile b).length) + 1 +
                      (compileK e).length := by omega
                rw [hpc]
                exact hsegJump
              simp [kStep, hsegJump']
            have hsteps := KSteps.trans h1
              (KSteps.trans h2
                (KSteps.trans (KSteps.one hstep)
                  (KSteps.trans h3
                    (KSteps.one hjump))))
            have hpc : pc + (compile a).length +
                  (compile b).length + 1 +
                  (compileK e).length + 1 +
                  (compileK t).length =
                pc + (compileK
                  (.ite a b t e)).length := by
              simp [compileK, List.length_append]
              omega
            rw [hpc] at hsteps
            exact hsteps
      | letK a b =>
          obtain ⟨u, ha, hb⟩ :=
            KExpr.shapeOf_letK_inv hs
          cases haEval :
              kEval fuel funcs lams env a with
          | none => simp [kEval, haEval] at h
          | some w =>
              simp only [kEval, haEval] at h
              have hwshape : w.shape = u :=
                kEval_shapeOf hwf fuel env a u w ha
                  haEval
              have hwidth : a.widthOf = u.width := by
                simp [KExpr.widthOf, ha]
              have hlen : (kSlots w).length =
                  a.widthOf := by
                rw [kSlots_length, hwshape, hwidth]
              have hseg' : SegK code pc
                  (compileK a ++
                    ((List.replicate a.widthOf
                        (.base .bind)).map
                        CInstr.toK ++
                      (compileK b ++
                        (List.replicate a.widthOf
                          (.base .unbind)).map
                          CInstr.toK))) := hseg
              have h1 := ih env a w
                (by rw [ha, hwshape]) haEval code pc
                stack frames (hseg'.append_left _)
              have hsegRest := hseg'.append_right
                ((List.replicate a.widthOf
                    (.base .bind)).map CInstr.toK ++
                  (compileK b ++
                    (List.replicate a.widthOf
                      (.base .unbind)).map
                      CInstr.toK))
              have h2 := kSteps_binds
                (funcs := funcs)
                (lams := compileLams lams) a.widthOf
                (kSlots w) hlen code
                (pc + (compileK a).length) env stack
                frames (hsegRest.append_left _)
              have hsegB := (hsegRest.append_right
                (compileK b ++
                  (List.replicate a.widthOf
                    (.base .unbind)).map
                    CInstr.toK)).append_left _
              simp only [List.length_map,
                List.length_replicate] at hsegB
              have h3 := ih
                ((kSlots w).reverse ++ env) b v hb h
                code
                (pc + (compileK a).length + a.widthOf)
                stack frames hsegB
              have hsegUnbind := (hsegRest.append_right
                (compileK b ++
                  (List.replicate a.widthOf
                    (.base .unbind)).map
                    CInstr.toK)).append_right
                ((List.replicate a.widthOf
                    (.base .unbind)).map CInstr.toK)
              simp only [List.length_map,
                List.length_replicate] at hsegUnbind
              have h4 := kSteps_unbinds
                (funcs := funcs)
                (lams := compileLams lams) a.widthOf
                (kSlots w).reverse
                (by simp [hlen]) code
                (pc + (compileK a).length + a.widthOf +
                  (compileK b).length) env
                (kSlots v ++ stack) frames hsegUnbind
              have hsteps := KSteps.trans h1
                (KSteps.trans h2
                  (KSteps.trans h3 h4))
              have hpc : pc + (compileK a).length +
                    a.widthOf + (compileK b).length +
                    a.widthOf =
                  pc + (compileK (.letK a b)).length := by
                simp [compileK, List.length_append]
                omega
              rw [hpc] at hsteps
              exact hsteps
      | closVar i w =>
          simp only [kEval] at h
          injection h with h
          subst h
          have hseg' : SegK code pc
              ((loadSeq i w).map CInstr.toK ++
                [.base (.load (i + w))]) := hseg
          have h1 := kSteps_loadSeq_range
            (funcs := funcs)
            (lams := compileLams lams) w i code pc env
            stack frames (hseg'.append_left _)
          have hhead := (hseg'.append_right
            [.base (.load (i + w))]).head
          simp only [List.length_map, loadSeq_length]
            at hhead
          have hstep : kStep
              ((compileFuncs funcs).map
                (List.map CInstr.toK))
              (compileLams lams)
              ⟨code, pc + w, env,
                (envRange env i w).reverse ++ stack,
                frames⟩ =
              some ⟨code, pc + w + 1, env,
                env.getD (i + w) 0 ::
                  (envRange env i w).reverse ++ stack,
                frames⟩ := by
            simp [kStep, hhead, execInstr]
          have hsteps := KSteps.trans h1
            (KSteps.one hstep)
          have hpc : pc + w + 1 =
              pc + (compileK (.closVar i w)).length := by
            simp only [compileK, List.length_append,
              List.length_singleton, List.length_map,
              loadSeq_length]
            omega
          rw [hpc] at hsteps
          simpa [kSlots] using hsteps
      | addK x y =>
          obtain ⟨hx, hy, hvshape⟩ :=
            KExpr.shapeOf_addK_inv hs
          cases hxEval :
              kEval fuel funcs lams env x with
          | none => simp [kEval, hxEval] at h
          | some xv =>
              cases hyEval :
                  kEval fuel funcs lams env y with
              | none =>
                  simp [kEval, hxEval, hyEval] at h
              | some yv =>
                  have hxs := kEval_shapeOf hwf fuel
                    env x intKShape xv hx hxEval
                  have hys := kEval_shapeOf hwf fuel
                    env y intKShape yv hy hyEval
                  obtain ⟨m, rfl, hmslots⟩ :=
                    KVal.eq_int_of_shape hxs
                  obtain ⟨n, rfl, hnslots⟩ :=
                    KVal.eq_int_of_shape hys
                  simp only [kEval, hxEval, hyEval]
                    at h
                  injection h with h
                  subst h
                  have hseg' : SegK code pc
                      (compileK x ++
                        (compileK y ++
                          [.base .add])) := hseg
                  have h1 := ih env x
                    (.ofV (.ofD (.ofN (.int m)))) hx
                    hxEval code pc stack frames
                    (hseg'.append_left _)
                  have hsegRest := hseg'.append_right
                    (compileK y ++ [.base .add])
                  have h2 := ih env y
                    (.ofV (.ofD (.ofN (.int n)))) hy
                    hyEval code
                    (pc + (compileK x).length)
                    (kSlots
                      (.ofV (.ofD (.ofN (.int m)))) ++
                      stack) frames
                    (hsegRest.append_left _)
                  have hhead := (hsegRest.append_right
                    [.base .add]).head
                  have hstep : kStep
                      ((compileFuncs funcs).map
                        (List.map CInstr.toK))
                      (compileLams lams)
                      ⟨code,
                        pc + (compileK x).length +
                          (compileK y).length, env,
                        kSlots
                            (.ofV (.ofD
                              (.ofN (.int n)))) ++
                          kSlots
                            (.ofV (.ofD
                              (.ofN (.int m)))) ++
                            stack, frames⟩ =
                      some ⟨code,
                        pc + (compileK x).length +
                          (compileK y).length + 1, env,
                        kSlots
                            (.ofV (.ofD
                              (.ofN (.int (m + n))))) ++
                          stack, frames⟩ := by
                    simp [kStep, hhead, execInstr,
                      kSlots, vSlots, dSlots, nSlots]
                  have hsteps := KSteps.trans h1
                    (KSteps.trans h2
                      (KSteps.one hstep))
                  have hpc : pc + (compileK x).length +
                        (compileK y).length + 1 =
                      pc + (compileK
                        (.addK x y)).length := by
                    simp [compileK, List.length_append]
                    omega
                  rw [hpc] at hsteps
                  exact hsteps

/-- Whole-program form: the compiled well-shaped
    closure program steps to a halted state holding
    exactly the source value's slots. -/
theorem compileK_program_halts {fuel : Nat}
    {funcs : List CExpr} {lams : List KExpr}
    {env : List Int} {a : KExpr} {v : KVal}
    (hwf : LamWF lams)
    (hs : a.shapeOf = some v.shape)
    (h : kEval fuel funcs lams env a = some v) :
    KSteps ((compileFuncs funcs).map
        (List.map CInstr.toK)) (compileLams lams)
      ⟨compileK a, 0, env, [], []⟩
      ⟨compileK a, (compileK a).length, env,
        kSlots v, []⟩ ∧
    kStep ((compileFuncs funcs).map
        (List.map CInstr.toK)) (compileLams lams)
      ⟨compileK a, (compileK a).length, env,
        kSlots v, []⟩ = none := by
  constructor
  · have hsteps := compileK_preserves hwf fuel env
      a v hs h (compileK a) 0 [] [] (SegK.self _)
    simpa using hsteps
  · simp [kStep]

/-- Two lambda bodies over one capture: add the
    capture to the argument, or multiply. -/
def closLams : List KExpr :=
  [.ofV (.ofD (.ofN (.ofC
      (.base (.add (.var 0) (.var 1)))))),
   .ofV (.ofD (.ofN (.ofC
      (.base (.mul (.var 0) (.var 1))))))]

example : LamWF closLams := by
  intro body h
  simp only [closLams, List.mem_cons,
    List.not_mem_nil, or_false] at h
  cases h with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

-- Creation layout: tag on top, captures last-first.
example : kSlots (.clos 2 [10, 20]) = [2, 20, 10] :=
  rfl

-- Dynamic dispatch: the branch chooses between
-- the add-closure and the multiply-closure, both
-- capturing the let-bound 10; 10 < 20 picks add,
-- so applying to 5 is 15, source and machine.
example :
    kEval 100 [] closLams []
        (.letK
          (.ofV (.ofD (.ofN (.ofC
            (.base (.lit 10))))))
          (.app
            (.ite (.var 0) (.lit 20)
              (.lam 0 [.var 0]) (.lam 1 [.var 0]))
            (.lit 5))) =
      some (.ofV (.ofD (.ofN (.int 15)))) := by
  decide

example :
    KSteps ((compileFuncs []).map
        (List.map CInstr.toK)) (compileLams closLams)
      ⟨compileK
          (.letK
            (.ofV (.ofD (.ofN (.ofC
              (.base (.lit 10))))))
            (.app
              (.ite (.var 0) (.lit 20)
                (.lam 0 [.var 0]) (.lam 1 [.var 0]))
              (.lit 5))), 0, [], [], []⟩
      ⟨compileK
          (.letK
            (.ofV (.ofD (.ofN (.ofC
              (.base (.lit 10))))))
            (.app
              (.ite (.var 0) (.lit 20)
                (.lam 0 [.var 0]) (.lam 1 [.var 0]))
              (.lit 5))),
        (compileK
          (.letK
            (.ofV (.ofD (.ofN (.ofC
              (.base (.lit 10))))))
            (.app
              (.ite (.var 0) (.lit 20)
                (.lam 0 [.var 0]) (.lam 1 [.var 0]))
              (.lit 5)))).length, [], [15], []⟩ :=
  (compileK_program_halts (fuel := 100)
    (funcs := []) (lams := closLams) (env := [])
    (a := .letK
      (.ofV (.ofD (.ofN (.ofC (.base (.lit 10))))))
      (.app
        (.ite (.var 0) (.lit 20)
          (.lam 0 [.var 0]) (.lam 1 [.var 0]))
        (.lit 5)))
    (v := .ofV (.ofD (.ofN (.int 15))))
    (by
      intro body h
      simp only [closLams, List.mem_cons,
        List.not_mem_nil, or_false] at h
      cases h with
      | inl h => rw [h]; rfl
      | inr h => rw [h]; rfl)
    (by decide) (by decide)).1

-- Snapshot capture: the closure captures 3, a
-- later let binds 100 over it, and the let-bound
-- closure read back with `closVar` still adds the
-- captured 3, not 100: 4 + 3 = 7.
example :
    kEval 100 [] closLams []
        (.letK
          (.ofV (.ofD (.ofN (.ofC
            (.base (.lit 3))))))
          (.letK (.lam 0 [.var 0])
            (.letK
              (.ofV (.ofD (.ofN (.ofC
                (.base (.lit 100))))))
              (.app (.closVar 1 1) (.lit 4))))) =
      some (.ofV (.ofD (.ofN (.int 7)))) := by
  decide

/-- A recursive closure by re-creation: count down
    the argument, counting up the capture, by
    recreating tag 0 with the capture incremented. -/
def countLams : List KExpr :=
  [.ite (.var 0) (.lit 1)
    (.ofV (.ofD (.ofN (.ofC (.base (.var 1))))))
    (.app
      (.lam 0 [.add (.var 1) (.lit 1)])
      (.sub (.var 0) (.lit 1)))]

example : LamWF countLams := by
  intro body h
  simp only [countLams, List.mem_singleton] at h
  rw [h]; rfl

example :
    kEval 100 [] countLams []
        (.app (.lam 0 [.lit 0]) (.lit 5)) =
      some (.ofV (.ofD (.ofN (.int 5)))) := by
  decide

/- ── FFI: extern calls over a foreign table ──
   An extern call crosses to foreign code through a
   declared signature: `ForeignSig` gives each foreign
   id its declared arity, `ForeignTable` is the foreign
   side itself, a function from the marshalled argument
   slots to an optional result slot (`none` is foreign
   failure or an unknown id), and `ForeignWF` ties the
   two together -- the foreign side only ever answers
   at its declared arity, so an undeclared id always
   fails.  Source expressions are scalar: literals,
   arithmetic, and `extern id args` with any number of
   argument expressions, themselves possibly extern
   calls.  Compilation evaluates the arguments left to
   right, leaving one flat integer slot per argument on
   the stack, last argument on top, then one new
   instruction, `callExt id arity`, pops exactly the
   declared arity of slots, restores source order, hands
   them to the foreign table, and pushes the single
   result slot; the caller stack below the argument
   frame is untouched.  The marshalling width comes
   from the declared signature, as a prototype drives a
   real FFI call, so preservation is stated for
   well-formed expressions (`EExprWF`: every extern
   site supplies exactly its declared arity); an
   ill-formed site is outside the theorem and the
   machine would consume caller slots, shown by example
   below.  Proved for every signature, foreign table,
   well-formed expression, code continuation and caller
   stack: if the source evaluates within its fuel, the
   compiled segment runs to the continuation with
   exactly the result slot pushed
   (`compileE_preserves`); whole programs halt holding
   exactly that slot (`compileE_program_halts`); a
   foreign failure and a call to an undeclared id fail
   on both sides (`compileE_extern_failure`,
   `compileE_extern_undeclared`); and literal arguments
   reach the foreign side in source order
   (`eEval_extern_lits`).  Honest scope: scalar integer
   arguments and one scalar result only -- no strings,
   pointers, aggregates, floats, variadic calls or
   struct returns; the foreign side is an opaque pure
   function, so there are no callbacks or re-entry into
   XPhage, no foreign side effects or state, and no
   ownership transfer across the boundary; the real C
   ABI (registers, alignment, calling convention,
   symbol resolution) and the C++ emitter's extern
   lowering are outside, as is combining this layer
   with the heap/closure layers.  Sources: Matthews &
   Findler, "Operational Semantics for Multi-Language
   Programs", ACM TOPLAS 31(3), 2009 (the boundary as
   the place where control and values cross between
   languages); Patterson & Ahmed, "The Next 700
   Compiler Correctness Theorems", Proc. ACM Program.
   Lang. 3 (ICFP), 2019 (correctness in the presence of
   linking with foreign components); Leroy, "Formal
   Verification of a Realistic Compiler", CACM 52(7),
   2009 (simulation/preservation discipline).  The
   model and proofs are this project's own; no code
   copied.  Not a whole-language claim, limitations
   stays.  No `sorry`. -/

/-- FFI-layer expressions: scalar literals and
    arithmetic, plus an extern call to foreign id
    `id` with argument expressions in source order. -/
inductive EExpr where
  | lit (n : Int)
  | add (a b : EExpr)
  | sub (a b : EExpr)
  | mul (a b : EExpr)
  | neg (a : EExpr)
  | extern (id : Nat) (args : List EExpr)
  deriving Repr

/-- The foreign side: argument slots in source
    order to an optional result slot; `none` is
    foreign failure or an unknown id. -/
abbrev ForeignTable := Nat → List Int → Option Int
/-- Declared foreign signatures: the arity each
    foreign id is declared with, `none` undeclared. -/
abbrev ForeignSig := Nat → Option Nat

/-- A foreign table is well-formed for a signature
    when it only ever answers at the declared
    arity; in particular an undeclared id always
    fails. -/
def ForeignWF (sig : ForeignSig) (table : ForeignTable) : Prop :=
  ∀ id args r, table id args = some r → sig id = some args.length

/-- Well-formed FFI-layer expression: every extern
    site supplies exactly its declared arity, so
    the declared marshalling width matches the
    argument frame the compiled code builds. -/
inductive EExprWF (sig : ForeignSig) : EExpr → Prop where
  | lit (n : Int) : EExprWF sig (.lit n)
  | add {a b : EExpr} :
      EExprWF sig a → EExprWF sig b → EExprWF sig (.add a b)
  | sub {a b : EExpr} :
      EExprWF sig a → EExprWF sig b → EExprWF sig (.sub a b)
  | mul {a b : EExpr} :
      EExprWF sig a → EExprWF sig b → EExprWF sig (.mul a b)
  | neg {a : EExpr} : EExprWF sig a → EExprWF sig (.neg a)
  | extern {id : Nat} {args : List EExpr} :
      sig id = some args.length →
      (∀ a ∈ args, EExprWF sig a) →
      EExprWF sig (.extern id args)

/-- Source evaluation under fuel; an extern call
    evaluates its arguments left to right and hands
    the slots, in source order, to the foreign
    table. -/
def eEval : Nat → ForeignTable → EExpr → Option Int
  | 0, _, _ => none
  | _ + 1, _, .lit n => some n
  | fuel + 1, t, .add a b => do
      let x ← eEval fuel t a
      let y ← eEval fuel t b
      pure (x + y)
  | fuel + 1, t, .sub a b => do
      let x ← eEval fuel t a
      let y ← eEval fuel t b
      pure (x - y)
  | fuel + 1, t, .mul a b => do
      let x ← eEval fuel t a
      let y ← eEval fuel t b
      pure (x * y)
  | fuel + 1, t, .neg a => do
      let x ← eEval fuel t a
      pure (-x)
  | fuel + 1, t, .extern id args => do
      let vs ← args.mapM (eEval fuel t)
      t id vs

/-- FFI machine instructions: the scalar stack core
    plus one extern call.  The arity is static,
    from the declared signature at the call site. -/
inductive EInstr where
  | push (n : Int)
  | add
  | sub
  | mul
  | neg
  | callExt (id arity : Nat)
  deriving DecidableEq, Repr

/-- Run FFI machine code over a flat integer stack;
    `none` is stuck or foreign failure.  `callExt`
    pops the declared arity of argument slots
    (last argument on top), restores source order,
    and pushes the foreign result slot, leaving the
    caller stack below untouched. -/
def eRun (table : ForeignTable) :
    List EInstr → List Int → Option (List Int)
  | [], stack => some stack
  | .push n :: code, stack => eRun table code (n :: stack)
  | .add :: code, b :: a :: stack =>
      eRun table code ((a + b) :: stack)
  | .add :: _, _ => none
  | .sub :: code, b :: a :: stack =>
      eRun table code ((a - b) :: stack)
  | .sub :: _, _ => none
  | .mul :: code, b :: a :: stack =>
      eRun table code ((a * b) :: stack)
  | .mul :: _, _ => none
  | .neg :: code, a :: stack => eRun table code ((-a) :: stack)
  | .neg :: _, _ => none
  | .callExt id arity :: code, stack =>
      if arity ≤ stack.length then
        match table id (stack.take arity).reverse with
        | some r => eRun table code (r :: stack.drop arity)
        | none => none
      else none

/-- Compilation: arguments compile left to right,
    one flat slot each, then `callExt` at the
    declared arity.  An undeclared id falls back to
    the supplied argument count, so the machine
    still reaches the foreign table and fails there
    exactly as the source does. -/
def compileE (sig : ForeignSig) : EExpr → List EInstr
  | .lit n => [.push n]
  | .add a b => compileE sig a ++ compileE sig b ++ [.add]
  | .sub a b => compileE sig a ++ compileE sig b ++ [.sub]
  | .mul a b => compileE sig a ++ compileE sig b ++ [.mul]
  | .neg a => compileE sig a ++ [.neg]
  | .extern id args =>
      (args.flatMap (compileE sig)) ++
        [.callExt id ((sig id).getD args.length)]
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals
    first
      | omega
      | (rename_i x hx
         have h := List.sizeOf_lt_of_mem hx
         omega)

/-- Evaluating an argument list preserves its
    length: one slot per argument expression. -/
theorem mapM_length_eq {α β : Type} {f : α → Option β}
    {l : List α} {vs : List β}
    (h : l.mapM f = some vs) : vs.length = l.length := by
  induction l generalizing vs with
  | nil => simp at h; simp [h]
  | cons a l ih =>
      rw [List.mapM_cons] at h
      cases hf : f a with
      | none => simp [hf] at h
      | some x =>
          cases hl : l.mapM f with
          | none => simp [hf, hl] at h
          | some xs =>
              simp [hf, hl] at h
              rw [← h]
              simp [ih hl]

/-- Argument-frame construction: compiled argument
    expressions leave exactly their value slots on
    the stack, last argument on top, over whatever
    caller stack was below. -/
theorem compileE_args_preserves {sig : ForeignSig}
    {table : ForeignTable} {fuel : Nat}
    (ih : ∀ e v, EExprWF sig e →
      eEval fuel table e = some v →
      ∀ code stack,
        eRun table (compileE sig e ++ code) stack =
          eRun table code (v :: stack))
    {args : List EExpr} {vs : List Int}
    (hwf : ∀ a ∈ args, EExprWF sig a)
    (h : args.mapM (eEval fuel table) = some vs) :
    ∀ code stack,
      eRun table ((args.flatMap (compileE sig)) ++ code)
          stack =
        eRun table code (vs.reverse ++ stack) := by
  induction args generalizing vs with
  | nil =>
      simp at h
      intro code stack
      rw [h]
      simp
  | cons a args ihargs =>
      rw [List.mapM_cons] at h
      cases ha : eEval fuel table a with
      | none => simp [ha] at h
      | some x =>
          cases hrest : args.mapM (eEval fuel table) with
          | none => simp [ha, hrest] at h
          | some xs =>
              simp [ha, hrest] at h
              intro code stack
              have hwfa : EExprWF sig a :=
                hwf a (by simp)
              have hwfrest : ∀ b ∈ args, EExprWF sig b :=
                fun b hb => hwf b (by simp [hb])
              have step1 := ih a x hwfa ha
                ((args.flatMap (compileE sig)) ++ code) stack
              have step2 := ihargs hwfrest hrest code
                (x :: stack)
              rw [← h]
              simp only [List.flatMap_cons, List.append_assoc]
              rw [step1, step2]
              simp [List.reverse_cons, List.append_assoc]


/-- One extern call step: the argument frame is
    popped, source order restored for the foreign
    table, and the result slot pushed over the
    untouched caller stack. -/
theorem eRun_callExt {table : ForeignTable} {id : Nat}
    {vs stack : List Int} {code : List EInstr} {r : Int}
    (h : table id vs = some r) :
    eRun table (.callExt id vs.length :: code)
        (vs.reverse ++ stack) =
      eRun table code (r :: stack) := by
  have hle : vs.length ≤ (vs.reverse ++ stack).length := by
    simp [List.length_append, List.length_reverse]
  have htake : (vs.reverse ++ stack).take vs.length =
      vs.reverse := by simp
  have hdrop : (vs.reverse ++ stack).drop vs.length =
      stack := by simp
  simp only [eRun, hle, ↓reduceIte, htake, hdrop,
    List.reverse_reverse, h]

/-- One failing extern call step: foreign failure
    is machine failure, with no result slot. -/
theorem eRun_callExt_none {table : ForeignTable} {id : Nat}
    {vs stack : List Int} {code : List EInstr}
    (h : table id vs = none) :
    eRun table (.callExt id vs.length :: code)
        (vs.reverse ++ stack) = none := by
  have hle : vs.length ≤ (vs.reverse ++ stack).length := by
    simp [List.length_append, List.length_reverse]
  have htake : (vs.reverse ++ stack).take vs.length =
      vs.reverse := by simp
  simp only [eRun, hle, ↓reduceIte, htake,
    List.reverse_reverse, h]

/-- FFI preservation: a well-formed compiled
    expression runs to its continuation with exactly
    the source result slot pushed, for every
    signature, foreign table, continuation and
    caller stack, whenever the source evaluates
    within its fuel. -/
theorem compileE_preserves :
    ∀ (fuel : Nat) {sig : ForeignSig}
      {table : ForeignTable} {e : EExpr} {v : Int},
      EExprWF sig e → eEval fuel table e = some v →
      ∀ code stack,
        eRun table (compileE sig e ++ code) stack =
          eRun table code (v :: stack) := by
  intro fuel
  induction fuel with
  | zero =>
      intro sig table e v _ h
      cases e <;> simp [eEval] at h
  | succ fuel ih =>
      intro sig table e v hwf h code stack
      cases e with
      | lit n =>
          simp [eEval] at h
          rw [← h]
          simp [compileE, eRun]
      | add a b =>
          cases hwf with
          | add hwfa hwfb =>
              simp only [eEval] at h
              cases ha : eEval fuel table a with
              | none => simp [ha] at h
              | some x =>
                  cases hb : eEval fuel table b with
                  | none => simp [ha, hb] at h
                  | some y =>
                      simp [ha, hb] at h
                      rw [← h]
                      have step1 := ih hwfa ha
                        (compileE sig b ++ ([.add] ++ code))
                        stack
                      have step2 := ih hwfb hb
                        ([.add] ++ code) (x :: stack)
                      simp only [compileE, List.append_assoc]
                      rw [step1, step2]
                      simp [eRun]
      | sub a b =>
          cases hwf with
          | sub hwfa hwfb =>
              simp only [eEval] at h
              cases ha : eEval fuel table a with
              | none => simp [ha] at h
              | some x =>
                  cases hb : eEval fuel table b with
                  | none => simp [ha, hb] at h
                  | some y =>
                      simp [ha, hb] at h
                      rw [← h]
                      have step1 := ih hwfa ha
                        (compileE sig b ++ ([.sub] ++ code))
                        stack
                      have step2 := ih hwfb hb
                        ([.sub] ++ code) (x :: stack)
                      simp only [compileE, List.append_assoc]
                      rw [step1, step2]
                      simp [eRun]
      | mul a b =>
          cases hwf with
          | mul hwfa hwfb =>
              simp only [eEval] at h
              cases ha : eEval fuel table a with
              | none => simp [ha] at h
              | some x =>
                  cases hb : eEval fuel table b with
                  | none => simp [ha, hb] at h
                  | some y =>
                      simp [ha, hb] at h
                      rw [← h]
                      have step1 := ih hwfa ha
                        (compileE sig b ++ ([.mul] ++ code))
                        stack
                      have step2 := ih hwfb hb
                        ([.mul] ++ code) (x :: stack)
                      simp only [compileE, List.append_assoc]
                      rw [step1, step2]
                      simp [eRun]
      | neg a =>
          cases hwf with
          | neg hwfa =>
              simp only [eEval] at h
              cases ha : eEval fuel table a with
              | none => simp [ha] at h
              | some x =>
                  simp [ha] at h
                  rw [← h]
                  have step1 := ih hwfa ha
                    ([.neg] ++ code) stack
                  simp only [compileE, List.append_assoc]
                  rw [step1]
                  simp [eRun]
      | extern id args =>
          cases hwf with
          | extern hsig hwfargs =>
              simp only [eEval] at h
              cases hargs :
                  args.mapM (eEval fuel table) with
              | none => simp [hargs] at h
              | some vs =>
                  simp [hargs] at h
                  have hlen : vs.length = args.length :=
                    mapM_length_eq hargs
                  have step := compileE_args_preserves
                    (fun e v hwfe he =>
                      ih hwfe he)
                    hwfargs hargs
                    (.callExt id args.length :: code)
                    stack
                  have hcompile :
                      compileE sig (.extern id args) =
                        (args.flatMap (compileE sig)) ++
                          [.callExt id args.length] := by
                    simp [compileE, hsig]
                  rw [hcompile]
                  simp only [List.append_assoc,
                    List.singleton_append]
                  rw [step, ← hlen]
                  exact eRun_callExt h

/-- Whole-program form: the compiled well-formed
    FFI program halts holding exactly the source
    result slot. -/
theorem compileE_program_halts {fuel : Nat}
    {sig : ForeignSig} {table : ForeignTable}
    {e : EExpr} {v : Int}
    (hwf : EExprWF sig e)
    (h : eEval fuel table e = some v) :
    eRun table (compileE sig e) [] = some [v] := by
  have step := compileE_preserves fuel hwf h [] []
  simpa [eRun] using step

/-- Marshalling layout of a well-formed extern
    site: argument segments, then one `callExt` at
    the declared arity. -/
theorem compileE_extern_layout {sig : ForeignSig}
    {id : Nat} {args : List EExpr}
    (hsig : sig id = some args.length) :
    compileE sig (.extern id args) =
      (args.flatMap (compileE sig)) ++
        [.callExt id args.length] := by
  simp [compileE, hsig]

/-- Foreign failure agrees on both sides: if the
    arguments evaluate and the foreign table
    answers `none`, source and machine both fail. -/
theorem compileE_extern_failure {fuel : Nat}
    {sig : ForeignSig} {table : ForeignTable}
    {id : Nat} {args : List EExpr} {vs : List Int}
    (hsig : sig id = some args.length)
    (hwfargs : ∀ a ∈ args, EExprWF sig a)
    (hargs : args.mapM (eEval fuel table) = some vs)
    (hfail : table id vs = none) :
    eEval (fuel + 1) table (.extern id args) = none ∧
    ∀ code stack,
      eRun table (compileE sig (.extern id args) ++ code)
          stack = none := by
  constructor
  · simp [eEval, hargs, hfail]
  · intro code stack
    rw [compileE_extern_layout hsig]
    simp only [List.append_assoc, List.singleton_append]
    have hlen : vs.length = args.length :=
      mapM_length_eq hargs
    have step := compileE_args_preserves
      (fun e v hwfe he =>
        compileE_preserves fuel hwfe he)
      hwfargs hargs (.callExt id args.length :: code) stack
    rw [step, ← hlen]
    exact eRun_callExt_none hfail

/-- An extern call to an undeclared id fails on
    both sides, under a well-formed foreign table:
    the foreign side never answers an id its
    signature does not declare. -/
theorem compileE_extern_undeclared {fuel : Nat}
    {sig : ForeignSig} {table : ForeignTable}
    {id : Nat} {args : List EExpr} {vs : List Int}
    (hfwf : ForeignWF sig table)
    (hsig : sig id = none)
    (hwfargs : ∀ a ∈ args, EExprWF sig a)
    (hargs : args.mapM (eEval fuel table) = some vs) :
    eEval (fuel + 1) table (.extern id args) = none ∧
    ∀ code stack,
      eRun table (compileE sig (.extern id args) ++ code)
          stack = none := by
  have hfail : table id vs = none := by
    cases h : table id vs with
    | none => rfl
    | some r =>
        have := hfwf id vs r h
        rw [hsig] at this
        exact absurd this (by simp)
  constructor
  · simp [eEval, hargs, hfail]
  · intro code stack
    have hcompile :
        compileE sig (.extern id args) =
          (args.flatMap (compileE sig)) ++
            [.callExt id args.length] := by
      simp [compileE, hsig]
    rw [hcompile]
    simp only [List.append_assoc, List.singleton_append]
    have hlen : vs.length = args.length :=
      mapM_length_eq hargs
    have step := compileE_args_preserves
      (fun e v hwfe he =>
        compileE_preserves fuel hwfe he)
      hwfargs hargs (.callExt id args.length :: code) stack
    rw [step, ← hlen]
    exact eRun_callExt_none hfail

/-- Beta: literal arguments reach the foreign side
    as exactly those slots, in source order. -/
theorem eEval_extern_lits (fuel : Nat)
    (table : ForeignTable) (id : Nat) (ns : List Int) :
    eEval (fuel + 2) table
        (.extern id (ns.map EExpr.lit)) =
      table id ns := by
  have hmap :
      (ns.map EExpr.lit).mapM (eEval (fuel + 1) table) =
        some ns := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
        simp [List.mapM_cons, eEval, ih]
  simp [eEval, hmap]

/-- Example signatures: id 0 declared with three
    arguments, id 1 with two, everything else
    undeclared. -/
def ffiSig : ForeignSig
  | 0 => some 3
  | 1 => some 2
  | _ => none

/-- Example foreign table: id 0 packs its three
    slots decimally (so argument order is visible),
    id 1 subtracts, everything else fails. -/
def ffiTable : ForeignTable
  | 0, [a, b, c] => some (a * 100 + b * 10 + c)
  | 1, [a, b] => some (a - b)
  | _, _ => none

theorem ffiTable_wf : ForeignWF ffiSig ffiTable := by
  intro id args r h
  unfold ffiTable at h
  split at h <;> simp_all [ffiSig]

/-- A nested extern call: the inner result is the
    first marshalled slot of the outer call. -/
def ffiProg : EExpr :=
  .extern 1
    [.extern 0 [.lit 1, .lit 2, .lit 3], .lit 23]

theorem ffiProg_wf : EExprWF ffiSig ffiProg := by
  unfold ffiProg
  refine EExprWF.extern rfl ?_
  intro a ha
  simp at ha
  rcases ha with rfl | rfl
  · refine EExprWF.extern rfl ?_
    intro a ha
    simp at ha
    rcases ha with rfl | rfl | rfl <;> exact EExprWF.lit _
  · exact EExprWF.lit _

-- Marshalling order: arguments reach the foreign side
-- in source order, 1 then 2 then 3, not reversed.
example :
    eEval 10 ffiTable
        (.extern 0 [.lit 1, .lit 2, .lit 3]) =
      some 123 := by decide

-- Nested extern call: the inner result 123 is the
-- first marshalled slot of the outer call, 123-23.
example : eEval 10 ffiTable ffiProg = some 100 := by
  decide

example :
    eRun ffiTable (compileE ffiSig ffiProg) [] =
      some [100] :=
  compileE_program_halts (fuel := 10) ffiProg_wf (by decide)

-- Undeclared foreign id: both sides fail.
example :
    eEval 10 ffiTable (.extern 9 [.lit 1]) = none := by
  decide

example :
    eRun ffiTable (compileE ffiSig (.extern 9 [.lit 1]))
        [] = none := by
  have h := (compileE_extern_undeclared
    (fuel := 9) (id := 9) ffiTable_wf rfl
    (args := [.lit 1]) (vs := [1])
    (by
      intro a ha
      simp only [List.mem_singleton] at ha
      rw [ha]
      exact EExprWF.lit 1)
    (by decide)).2 [] []
  simpa using h

-- Ill-formed arity is outside the theorem: the
-- signature declares two slots for id 1, one argument
-- is supplied, so the machine consumes the caller
-- slot 99 as the second argument (99 - 7), while the
-- source call fails.  Well-formedness is what keeps
-- marshalling inside the argument frame.
example :
    eEval 10 ffiTable (.extern 1 [.lit 7]) = none := by
  decide

example :
    eRun ffiTable (compileE ffiSig (.extern 1 [.lit 7]))
        [99] = some [92] := by
  simp [compileE, ffiSig, eRun, ffiTable]

end BackendControl


end XPhageCore
