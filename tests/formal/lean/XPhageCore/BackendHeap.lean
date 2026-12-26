/- XPhage formal core — BackendHeap: heap-vector aggregates over the sum layer.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.BackendControl

namespace XPhageCore

namespace BackendControl

/- ── Heap vectors over the sum layer ──
   A vector value is one address slot; the heap is
   a list of cells, each cell the flattened slots
   of its elements, last element on top as
   construction leaves them.  The machine gains
   five heap instructions (alloc, push/get/set
   element, length) over the same relative-jump
   core; compiled sum-layer segments embed by
   mapping each instruction, and a simulation
   relation transfers their preservation.  The
   heap here is persistent: push/set allocate a
   fresh cell and leave the old one untouched,
   where the surface `Vec` mutates and grows in
   place — the value semantics agree, the space
   behaviour does not, and no claim is made about
   it.  Honest scope: vectors of sum/record
   elements with dynamic index (out-of-range get
   or set does not evaluate, where the surface
   panics), no closures, FFI, strings or nested
   heap values beyond vectors of flat elements,
   and the C++ emitter's `Vec` lowering is not
   linked here.  Sources: Leroy, "Formal
   Verification of a Realistic Compiler", CACM
   52(7), 2009 (simulation discipline); Appel,
   *Modern Compiler Implementation*, 1998 (heap
   cells as slot arrays); McCarthy, "Towards a
   Mathematical Theory of Computation", 1962
   (array read/write laws).  The model and proofs
   are this project's own. -/

/-- Heap machine instructions: the control-flow
    core plus five heap operations.  Element width
    `w` is static, from the element shape. -/
inductive HInstr where
  | base (i : Instr)
  | jumpFwd (n : Nat)
  | jumpBack (n : Nat)
  | jumpIfLtFwd (n : Nat)
  | drop
  | popEnv
  | call (f : Nat)
  | ret
  | alloc (n w : Nat)
  | pushElem (w : Nat)
  | getElem (w : Nat)
  | setElem (w : Nat)
  | vecLen (w : Nat)
  deriving DecidableEq, Repr

/-- Embedding of control-flow instructions. -/
def CInstr.toH : CInstr → HInstr
  | .base i => .base i
  | .jumpFwd n => .jumpFwd n
  | .jumpBack n => .jumpBack n
  | .jumpIfLtFwd n => .jumpIfLtFwd n
  | .drop => .drop
  | .popEnv => .popEnv
  | .call f => .call f
  | .ret => .ret

/-- A saved heap-machine call frame. -/
structure HFrame where
  code : List HInstr
  pc : Nat
  env : List Int
  deriving DecidableEq, Repr

/-- Heap machine state: core state plus the heap,
    a list of cells of flattened slots. -/
structure HState where
  code : List HInstr
  pc : Nat
  env : List Int
  stack : List Int
  frames : List HFrame
  heap : List (List Int)
  deriving DecidableEq, Repr

/-- The slots of element `i` in a cell, last
    element on top; `none` out of range. -/
def vecSlice (w : Nat) (cell : List Int) (i : Int) :
    Option (List Int) :=
  if i < 0 then none
  else if (i.toNat + 1) * w ≤ cell.length then
    some ((cell.drop
      (cell.length - (i.toNat + 1) * w)).take w)
  else none

/-- The cell with element `i` replaced by `xs`;
    `none` out of range. -/
def vecSplice (w : Nat) (cell : List Int) (i : Int)
    (xs : List Int) : Option (List Int) :=
  if i < 0 then none
  else if (i.toNat + 1) * w ≤ cell.length then
    some (cell.take
        (cell.length - (i.toNat + 1) * w) ++
      xs ++
      cell.drop (cell.length - i.toNat * w))
  else none

/-- One heap machine step; `none` is halted or
    stuck (bad address, out-of-range index, stack
    underflow).  Push/set allocate a fresh cell:
    the heap is persistent. -/
def hStep (funcs : List (List HInstr))
    (st : HState) : Option HState :=
  match st.code[st.pc]? with
  | none => none
  | some (.base i) =>
      let st' := execInstr ⟨st.env, st.stack⟩ i
      some ⟨st.code, st.pc + 1, st'.env, st'.stack,
        st.frames, st.heap⟩
  | some (.jumpFwd n) =>
      some ⟨st.code, st.pc + 1 + n, st.env, st.stack,
        st.frames, st.heap⟩
  | some (.jumpBack n) =>
      some ⟨st.code, st.pc - n, st.env, st.stack,
        st.frames, st.heap⟩
  | some (.jumpIfLtFwd n) =>
      match st.stack with
      | b :: a :: rest =>
          if a < b then
            some ⟨st.code, st.pc + 1 + n, st.env,
              rest, st.frames, st.heap⟩
          else
            some ⟨st.code, st.pc + 1, st.env, rest,
              st.frames, st.heap⟩
      | _ => none
  | some .drop =>
      match st.stack with
      | _ :: rest =>
          some ⟨st.code, st.pc + 1, st.env, rest,
            st.frames, st.heap⟩
      | [] => none
  | some .popEnv =>
      match st.env with
      | v :: env' =>
          some ⟨st.code, st.pc + 1, env',
            v :: st.stack, st.frames, st.heap⟩
      | [] => none
  | some (.call f) =>
      match funcs[f]?, st.stack with
      | some body, arg :: rest =>
          some ⟨body, 0, [arg], rest,
            ⟨st.code, st.pc + 1, st.env⟩ :: st.frames,
            st.heap⟩
      | _, _ => none
  | some .ret =>
      match st.frames with
      | fr :: frames =>
          some ⟨fr.code, fr.pc, fr.env, st.stack,
            frames, st.heap⟩
      | [] => none
  | some (.alloc n w) =>
      if n * w ≤ st.stack.length then
        some ⟨st.code, st.pc + 1, st.env,
          (st.heap.length : Int) ::
            st.stack.drop (n * w),
          st.frames,
          st.heap ++
            [(n : Int) :: st.stack.take (n * w)]⟩
      else none
  | some (.pushElem w) =>
      if w ≤ st.stack.length then
        match st.stack.drop w with
        | addr :: rest =>
            match st.heap[addr.toNat]? with
            | some (len :: slots) =>
                if 0 ≤ addr then
                  some ⟨st.code, st.pc + 1, st.env,
                    (st.heap.length : Int) :: rest,
                    st.frames,
                    st.heap ++
                      [(len + 1) ::
                        (st.stack.take w ++ slots)]⟩
                else none
            | _ => none
        | [] => none
      else none
  | some (.getElem w) =>
      match st.stack with
      | idx :: addr :: rest =>
          match st.heap[addr.toNat]? with
          | some (_ :: slots) =>
              match vecSlice w slots idx with
              | some xs =>
                  if 0 ≤ addr then
                    some ⟨st.code, st.pc + 1, st.env,
                      xs ++ rest, st.frames, st.heap⟩
                  else none
              | none => none
          | _ => none
      | _ => none
  | some (.setElem w) =>
      if w ≤ st.stack.length then
        match st.stack.drop w with
        | idx :: addr :: rest =>
            match st.heap[addr.toNat]? with
            | some (len :: slots) =>
                match vecSplice w slots idx
                    (st.stack.take w) with
                | some slots' =>
                    if 0 ≤ addr then
                      some ⟨st.code, st.pc + 1,
                        st.env,
                        (st.heap.length : Int) :: rest,
                        st.frames,
                        st.heap ++ [len :: slots']⟩
                    else none
                | none => none
            | _ => none
        | _ => none
      else none
  | some (.vecLen w) =>
      match st.stack with
      | addr :: rest =>
          match st.heap[addr.toNat]? with
          | some (len :: _) =>
              if 0 ≤ addr then
                some ⟨st.code, st.pc + 1, st.env,
                  len :: rest, st.frames, st.heap⟩
              else none
          | _ => none
      | _ => none

/-- Zero or more heap machine steps. -/
inductive HSteps (funcs : List (List HInstr)) :
    HState → HState → Prop where
  | refl (st : HState) : HSteps funcs st st
  | step {st st' st'' : HState} :
      hStep funcs st = some st' →
      HSteps funcs st' st'' → HSteps funcs st st''

theorem HSteps.one {funcs : List (List HInstr)}
    {st st' : HState} (h : hStep funcs st = some st') :
    HSteps funcs st st' :=
  HSteps.step h (HSteps.refl st')

theorem HSteps.trans {funcs : List (List HInstr)}
    {a b c : HState} (h₁ : HSteps funcs a b)
    (h₂ : HSteps funcs b c) : HSteps funcs a c := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact HSteps.step h (ih h₂)

/-- The segment `seg` occurs in `code` at `pc`. -/
def SegH (code : List HInstr) (pc : Nat)
    (seg : List HInstr) : Prop :=
  ∀ i, i < seg.length → code[pc + i]? = seg[i]?

theorem SegH.head {code : List HInstr} {pc : Nat}
    {i : HInstr} {seg : List HInstr}
    (h : SegH code pc (i :: seg)) :
    code[pc]? = some i := by
  have := h 0 (by simp)
  simpa using this

theorem SegH.tail {code : List HInstr} {pc : Nat}
    {i : HInstr} {seg : List HInstr}
    (h : SegH code pc (i :: seg)) :
    SegH code (pc + 1) seg := by
  intro j hj
  have := h (j + 1) (by simp; omega)
  have hpc : pc + (j + 1) = pc + 1 + j := by omega
  rw [hpc] at this
  simpa using this

theorem SegH.append_left {code : List HInstr}
    {pc : Nat} (xs : List HInstr) {ys : List HInstr}
    (h : SegH code pc (xs ++ ys)) :
    SegH code pc xs := by
  intro i hi
  have := h i (by simp; omega)
  rwa [List.getElem?_append_left hi] at this

theorem SegH.append_right {code : List HInstr}
    {pc : Nat} {xs : List HInstr} (ys : List HInstr)
    (h : SegH code pc (xs ++ ys)) :
    SegH code (pc + xs.length) ys := by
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

theorem SegH.self (seg : List HInstr) :
    SegH seg 0 seg := by
  intro i hi
  simp

/-- Every backward jump in a segment lands inside
    the segment: its offset does not exceed its
    position.  Compiled segments satisfy this, so
    embedding them at any code offset preserves
    jump targets. -/
def JumpBackOK (seg : List CInstr) : Prop :=
  ∀ i n, seg[i]? = some (CInstr.jumpBack n) → n ≤ i

theorem JumpBackOK.of_no_jumpBack
    {seg : List CInstr}
    (h : ∀ instr ∈ seg, ∀ n,
      instr ≠ .jumpBack n) :
    JumpBackOK seg := by
  unfold JumpBackOK
  intro i n hi
  have hmem : CInstr.jumpBack n ∈ seg :=
    List.mem_of_getElem? hi
  exact absurd rfl (h _ hmem n)

theorem JumpBackOK.append {xs ys : List CInstr}
    (hx : JumpBackOK xs) (hy : JumpBackOK ys) :
    JumpBackOK (xs ++ ys) := by
  unfold JumpBackOK
  intro i n hi
  by_cases hlt : i < xs.length
  · rw [List.getElem?_append_left hlt] at hi
    have := hx i n hi
    omega
  · rw [List.getElem?_append_right (by omega)] at hi
    have := hy (i - xs.length) n hi
    omega

theorem JumpBackOK.replicate {k : Nat}
    {instr : CInstr}
    (h : ∀ n, instr ≠ .jumpBack n) :
    JumpBackOK (List.replicate k instr) :=
  JumpBackOK.of_no_jumpBack (by
    intro x hx n
    rw [List.mem_replicate] at hx
    rw [hx.2]
    exact h n)

theorem JumpBackOK.map_base (instrs : List Instr) :
    JumpBackOK (instrs.map CInstr.base) :=
  JumpBackOK.of_no_jumpBack (by
    intro x hx n
    simp only [List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp)

theorem JumpBackOK.singleton {instr : CInstr}
    (h : ∀ n, instr ≠ .jumpBack n) :
    JumpBackOK [instr] :=
  JumpBackOK.of_no_jumpBack (by
    intro x hx n
    simp only [List.mem_singleton] at hx
    rw [hx]
    exact h n)

theorem JumpBackOK.pair {a b : CInstr}
    (ha : ∀ n, a ≠ .jumpBack n)
    (hb : ∀ n, b ≠ .jumpBack n) :
    JumpBackOK [a, b] :=
  JumpBackOK.append (JumpBackOK.singleton ha)
    (JumpBackOK.singleton hb)

theorem JumpBackOK.loadSeq (k m : Nat) :
    JumpBackOK (loadSeq k m) := by
  induction m generalizing k with
  | zero =>
      show JumpBackOK ([] : List CInstr)
      exact JumpBackOK.of_no_jumpBack (by simp)
  | succ m ih =>
      have hstep : BackendControl.loadSeq k (m + 1) =
          CInstr.base (Instr.load k) ::
            BackendControl.loadSeq (k + 1) m := rfl
      rw [hstep]
      show JumpBackOK
        ([CInstr.base (Instr.load k)] ++
          BackendControl.loadSeq (k + 1) m)
      exact JumpBackOK.append
        (JumpBackOK.singleton (by simp))
        (ih (k + 1))

/-- Appending one backward jump whose offset fits
    in the prefix keeps the segment sound. -/
theorem JumpBackOK.snoc_jumpBack {xs : List CInstr}
    {n : Nat} (hx : JumpBackOK xs)
    (hn : n ≤ xs.length) :
    JumpBackOK (xs ++ [CInstr.jumpBack n]) := by
  unfold JumpBackOK
  intro i m hi
  by_cases hlt : i < xs.length
  · rw [List.getElem?_append_left hlt] at hi
    have := hx i m hi
    omega
  · rw [List.getElem?_append_right (by omega)] at hi
    have hi' : i - xs.length = 0 := by
      cases hcase : i - xs.length with
      | zero => rfl
      | succ k =>
          rw [hcase] at hi
          simp at hi
    have : i = xs.length := by omega
    subst this
    simp at hi
    omega

/-- Compiled control-flow segments only jump back
    inside themselves: the loop back-edge offset is
    the loop segment length minus one. -/
theorem compileC_jumpBackOK :
    ∀ e : CExpr, JumpBackOK (compileC e)
  | .base e => JumpBackOK.map_base _
  | .ifLt a b t e => by
      simp only [compileC]
      repeat' apply JumpBackOK.append
      all_goals
        first
          | exact JumpBackOK.map_base _
          | exact JumpBackOK.singleton (by simp)
          | exact compileC_jumpBackOK _
  | .whileLt a b body => by
      have hpre : JumpBackOK
          ([CInstr.base Instr.bind] ++
            (compile a).map CInstr.base ++
            (compile b).map CInstr.base ++
            [CInstr.jumpIfLtFwd 1,
              CInstr.jumpFwd
                ((compileC body).length + 2)] ++
            compileC body ++ [CInstr.base Instr.unbind]) := by
        repeat' apply JumpBackOK.append
        all_goals
          first
            | exact JumpBackOK.map_base _
            | exact JumpBackOK.pair (by simp) (by simp)
            | exact JumpBackOK.singleton (by simp)
            | exact compileC_jumpBackOK _
      have hlen :
          ([CInstr.base Instr.bind] ++
            (compile a).map CInstr.base ++
            (compile b).map CInstr.base ++
            [CInstr.jumpIfLtFwd 1,
              CInstr.jumpFwd
                ((compileC body).length + 2)] ++
            compileC body ++
            [CInstr.base Instr.unbind]).length =
          (compile a).length + (compile b).length +
            (compileC body).length + 4 := by
        simp [List.length_append, List.length_map]
        omega
      have hseg : compileC (.whileLt a b body) =
          [CInstr.base (Instr.push 0)] ++
            (([CInstr.base Instr.bind] ++
              (compile a).map CInstr.base ++
              (compile b).map CInstr.base ++
              [CInstr.jumpIfLtFwd 1,
                CInstr.jumpFwd
                  ((compileC body).length + 2)] ++
              compileC body ++ [CInstr.base Instr.unbind]) ++
            [CInstr.jumpBack ((compile a).length +
              (compile b).length +
              (compileC body).length + 4)] ++
            [CInstr.popEnv]) := by
        simp [compileC, whileSegC, List.append_assoc]
      rw [hseg]
      exact JumpBackOK.append
        (JumpBackOK.singleton (by simp))
        (JumpBackOK.append
          (JumpBackOK.snoc_jumpBack hpre (by
            rw [hlen]
            omega))
          (JumpBackOK.singleton (by simp)))
  | .call f arg => by
      simp only [compileC]
      apply JumpBackOK.append
      · exact JumpBackOK.map_base _
      · exact JumpBackOK.singleton (by simp)
  | .addC x y => by
      simp only [compileC]
      repeat' apply JumpBackOK.append
      all_goals
        first
          | exact JumpBackOK.singleton (by simp)
          | exact compileC_jumpBackOK _
  | .mulC x y => by
      simp only [compileC]
      repeat' apply JumpBackOK.append
      all_goals
        first
          | exact JumpBackOK.singleton (by simp)
          | exact compileC_jumpBackOK _

theorem compileFuncs_jumpBackOK {funcs : List CExpr}
    {body : List CInstr}
    (h : body ∈ compileFuncs funcs) :
    JumpBackOK body := by
  simp only [compileFuncs, List.mem_map] at h
  obtain ⟨e, -, rfl⟩ := h
  exact JumpBackOK.append (compileC_jumpBackOK e)
    (JumpBackOK.singleton (by simp))

theorem compileN_jumpBackOK :
    ∀ a : NExpr, JumpBackOK (compileN a)
  | .ofC e => compileC_jumpBackOK e
  | .mkPair a b => by
      simp only [compileN]
      apply JumpBackOK.append
      · exact compileN_jumpBackOK a
      · exact compileN_jumpBackOK b
  | .fst a => by
      simp only [compileN]
      apply JumpBackOK.append
      · exact compileN_jumpBackOK a
      · exact JumpBackOK.replicate (by simp)
  | .snd a => by
      simp only [compileN]
      repeat' apply JumpBackOK.append
      all_goals
        first
          | exact JumpBackOK.replicate (by simp)
          | exact compileN_jumpBackOK _
  | .swap a => by
      simp only [compileN]
      repeat' apply JumpBackOK.append
      all_goals
        first
          | exact JumpBackOK.replicate (by simp)
          | exact JumpBackOK.loadSeq _ _
          | exact compileN_jumpBackOK _

mutual
theorem compileD_jumpBackOK :
    ∀ a : DExpr, JumpBackOK (compileD a)
  | .ofN a => compileN_jumpBackOK a
  | .mkRecord fs => compileDFields_jumpBackOK fs
  | .field a _ => by
      simp only [compileD]
      repeat' apply JumpBackOK.append
      all_goals
        first
          | exact JumpBackOK.replicate (by simp)
          | exact compileD_jumpBackOK _
theorem compileDFields_jumpBackOK :
    ∀ fs : DExprFields,
      JumpBackOK (compileDFields fs)
  | .nil => by
      show JumpBackOK ([] : List CInstr)
      exact JumpBackOK.of_no_jumpBack (by simp)
  | .cons _ a rest => by
      simp only [compileDFields]
      apply JumpBackOK.append
      · exact compileD_jumpBackOK a
      · exact compileDFields_jumpBackOK rest
end

theorem caseSeg_jumpBackOK (pad w : Nat)
    {branch : List CInstr}
    (h : JumpBackOK branch) :
    JumpBackOK (caseSeg pad w branch) := by
  unfold caseSeg
  repeat' apply JumpBackOK.append
  all_goals
    first
      | exact JumpBackOK.replicate (by simp)
      | exact h

theorem compileV_jumpBackOK :
    ∀ a : VExpr, JumpBackOK (compileV a)
  | .ofD a => compileD_jumpBackOK a
  | .inl _ a => by
      simp only [compileV]
      repeat' apply JumpBackOK.append
      all_goals
        first
          | exact JumpBackOK.replicate (by simp)
          | exact JumpBackOK.singleton (by simp)
          | exact compileV_jumpBackOK _
  | .inr _ a => by
      simp only [compileV]
      repeat' apply JumpBackOK.append
      all_goals
        first
          | exact JumpBackOK.replicate (by simp)
          | exact JumpBackOK.singleton (by simp)
          | exact compileV_jumpBackOK _
  | .case a l r => by
      simp only [compileV]
      repeat' apply JumpBackOK.append
      all_goals
        first
          | exact JumpBackOK.singleton (by simp)
          | exact JumpBackOK.pair (by simp) (by simp)
          | exact JumpBackOK.replicate (by simp)
          | exact caseSeg_jumpBackOK _ _ _
              (compileV_jumpBackOK _)
          | exact compileV_jumpBackOK _

/-- A segment with no `ret`: compiled expression
    segments never return; only function bodies
    end in `ret`. -/
def NoRet (seg : List CInstr) : Prop :=
  ∀ instr ∈ seg, instr ≠ .ret

theorem NoRet.append {xs ys : List CInstr}
    (hx : NoRet xs) (hy : NoRet ys) :
    NoRet (xs ++ ys) := by
  intro instr hmem
  rw [List.mem_append] at hmem
  cases hmem with
  | inl h => exact hx instr h
  | inr h => exact hy instr h

theorem NoRet.replicate {k : Nat} {instr : CInstr}
    (h : instr ≠ .ret) :
    NoRet (List.replicate k instr) := by
  intro x hx
  rw [List.mem_replicate] at hx
  rw [hx.2]
  exact h

theorem NoRet.map_base (instrs : List Instr) :
    NoRet (instrs.map CInstr.base) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  simp

theorem NoRet.singleton {instr : CInstr}
    (h : instr ≠ .ret) : NoRet [instr] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  rw [hx]
  exact h

theorem NoRet.pair {a b : CInstr}
    (ha : a ≠ .ret) (hb : b ≠ .ret) :
    NoRet [a, b] :=
  NoRet.append (NoRet.singleton ha)
    (NoRet.singleton hb)

theorem NoRet.loadSeq (k m : Nat) :
    NoRet (BackendControl.loadSeq k m) := by
  induction m generalizing k with
  | zero =>
      show NoRet ([] : List CInstr)
      intro x hx
      simp at hx
  | succ m ih =>
      have hstep : BackendControl.loadSeq k (m + 1) =
          CInstr.base (Instr.load k) ::
            BackendControl.loadSeq (k + 1) m := rfl
      rw [hstep]
      show NoRet
        ([CInstr.base (Instr.load k)] ++
          BackendControl.loadSeq (k + 1) m)
      exact NoRet.append
        (NoRet.singleton (by simp))
        (ih (k + 1))

theorem compileC_noRet :
    ∀ e : CExpr, NoRet (compileC e)
  | .base e => NoRet.map_base _
  | .ifLt a b t e => by
      simp only [compileC]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.map_base _
          | exact NoRet.singleton (by simp)
          | exact compileC_noRet _
  | .whileLt a b body => by
      simp only [compileC, whileSegC]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.map_base _
          | exact NoRet.pair (by simp) (by simp)
          | exact NoRet.append
              (NoRet.singleton (by simp))
              (NoRet.pair (by simp) (by simp))
          | exact NoRet.singleton (by simp)
          | exact compileC_noRet _
  | .call f arg => by
      simp only [compileC]
      apply NoRet.append
      · exact NoRet.map_base _
      · exact NoRet.singleton (by simp)
  | .addC x y => by
      simp only [compileC]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.singleton (by simp)
          | exact compileC_noRet _
  | .mulC x y => by
      simp only [compileC]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.singleton (by simp)
          | exact compileC_noRet _

theorem compileN_noRet :
    ∀ a : NExpr, NoRet (compileN a)
  | .ofC e => compileC_noRet e
  | .mkPair a b => by
      simp only [compileN]
      apply NoRet.append
      · exact compileN_noRet a
      · exact compileN_noRet b
  | .fst a => by
      simp only [compileN]
      apply NoRet.append
      · exact compileN_noRet a
      · exact NoRet.replicate (by simp)
  | .snd a => by
      simp only [compileN]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.replicate (by simp)
          | exact compileN_noRet _
  | .swap a => by
      simp only [compileN]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.replicate (by simp)
          | exact NoRet.loadSeq _ _
          | exact compileN_noRet _

mutual
theorem compileD_noRet :
    ∀ a : DExpr, NoRet (compileD a)
  | .ofN a => compileN_noRet a
  | .mkRecord fs => compileDFields_noRet fs
  | .field a _ => by
      simp only [compileD]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.replicate (by simp)
          | exact compileD_noRet _
theorem compileDFields_noRet :
    ∀ fs : DExprFields, NoRet (compileDFields fs)
  | .nil => by
      show NoRet ([] : List CInstr)
      intro x hx
      simp at hx
  | .cons _ a rest => by
      simp only [compileDFields]
      apply NoRet.append
      · exact compileD_noRet a
      · exact compileDFields_noRet rest
end

theorem caseSeg_noRet (pad w : Nat)
    {branch : List CInstr} (h : NoRet branch) :
    NoRet (caseSeg pad w branch) := by
  unfold caseSeg
  repeat' apply NoRet.append
  all_goals
    first
      | exact NoRet.replicate (by simp)
      | exact h

theorem compileV_noRet :
    ∀ a : VExpr, NoRet (compileV a)
  | .ofD a => compileD_noRet a
  | .inl _ a => by
      simp only [compileV]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.replicate (by simp)
          | exact NoRet.singleton (by simp)
          | exact compileV_noRet _
  | .inr _ a => by
      simp only [compileV]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.replicate (by simp)
          | exact NoRet.singleton (by simp)
          | exact compileV_noRet _
  | .case a l r => by
      simp only [compileV]
      repeat' apply NoRet.append
      all_goals
        first
          | exact NoRet.singleton (by simp)
          | exact NoRet.pair (by simp) (by simp)
          | exact NoRet.replicate (by simp)
          | exact caseSeg_noRet _ _ _
              (compileV_noRet _)
          | exact compileV_noRet _

/- A pushed function-body frame during embedded
    segment execution: returning into the mapped
    body at the same pc. -/
/-- Pointwise relation between two lists. -/
inductive HForall2 {α β : Type}
    (R : α → β → Prop) : List α → List β → Prop where
  | nil : HForall2 R [] []
  | cons {a : α} {b : β} {as : List α}
      {bs : List β} :
      R a b → HForall2 R as bs →
      HForall2 R (a :: as) (b :: bs)

def BodyFrameRel (funcsC : List (List CInstr))
    (fr : Frame) (hfr : HFrame) : Prop :=
  ∃ body ∈ funcsC, fr.code = body ∧
    hfr.code = body.map CInstr.toH ∧
    hfr.pc = fr.pc ∧ hfr.env = fr.env

/-- Simulation invariant for an embedded segment:
    either executing the segment in the big code
    with no pushed frames, or executing a function
    body (mapped exactly) over body frames on a
    segment frame, over the initial frame stacks. -/
def StateRel (code₀ : List HInstr) (pc₀ : Nat)
    (segment : List CInstr)
    (funcsC : List (List CInstr))
    (frames₀C : List Frame)
    (frames₀ : List HFrame)
    (cst : CState) (hst : HState) : Prop :=
  hst.env = cst.env ∧ hst.stack = cst.stack ∧
  ∃ pushedC pushedH,
    cst.frames = pushedC ++ frames₀C ∧
    hst.frames = pushedH ++ frames₀ ∧
    ((cst.code = segment ∧ hst.code = code₀ ∧
        hst.pc = cst.pc + pc₀ ∧ pushedC = [] ∧
        pushedH = []) ∨
     (∃ body ∈ funcsC, cst.code = body ∧
        hst.code = body.map CInstr.toH ∧
        hst.pc = cst.pc ∧
        ∃ bodyFrames bodyFramesH segFr segFrH,
          pushedC = bodyFrames ++ [segFr] ∧
          pushedH = bodyFramesH ++ [segFrH] ∧
          HForall2 (BodyFrameRel funcsC)
            bodyFrames bodyFramesH ∧
          (∀ fr ∈ bodyFrames, fr.code ∈ funcsC) ∧
          segFr.code = segment ∧
          segFrH.code = code₀ ∧
          segFrH.pc = segFr.pc + pc₀ ∧
          segFrH.env = segFr.env))

/-- One simulation step: an embedded segment step
    in the control-flow machine is a heap-machine
    step with the heap untouched. -/
theorem hStep_of_cStep {code₀ : List HInstr}
    {pc₀ : Nat} {segment : List CInstr}
    {funcsC : List (List CInstr)}
    {frames₀C : List Frame} {frames₀ : List HFrame}
    (hseg : SegH code₀ pc₀
      (segment.map CInstr.toH))
    (hokSeg : JumpBackOK segment)
    (hokFuncs : ∀ body ∈ funcsC, JumpBackOK body)
    (hnoRet : NoRet segment)
    {cst cst' : CState} {hst : HState}
    (hstep : cStep funcsC cst = some cst')
    (hrel : StateRel code₀ pc₀ segment funcsC
      frames₀C frames₀ cst hst) :
    ∃ hst', hStep (funcsC.map (List.map CInstr.toH))
        hst = some hst' ∧
      StateRel code₀ pc₀ segment funcsC frames₀C
        frames₀ cst' hst' ∧
      hst'.heap = hst.heap := by
  obtain ⟨henv, hstack, pushedC, pushedH, hframesC,
    hframesH, hcode⟩ := hrel
  cases hcodeInstr : cst.code[cst.pc]? with
  | none => simp [cStep, hcodeInstr] at hstep
  | some instr =>
      have hlt : cst.pc < cst.code.length := by
        obtain ⟨hlt, -⟩ :=
          List.getElem?_eq_some_iff.mp hcodeInstr
        exact hlt
      have hhead : hst.code[hst.pc]? =
          some instr.toH := by
        cases hcode with
        | inl hsegCase =>
            obtain ⟨hcodeEq, hcodeH, hpcH, -, -⟩ :=
              hsegCase
            have h1 := hseg cst.pc (by
              simp only [List.length_map]
              rw [← hcodeEq]
              exact hlt)
            rw [List.getElem?_map, ← hcodeEq,
              hcodeInstr] at h1
            simp only [Option.map_some] at h1
            rw [hcodeH, hpcH, Nat.add_comm]
            exact h1
        | inr hbodyCase =>
            obtain ⟨body, -, hcodeEq, hcodeH, hpcH,
              -⟩ := hbodyCase
            rw [hcodeH, hpcH, List.getElem?_map,
              ← hcodeEq, hcodeInstr]
            rfl
      -- Rebuild the invariant after an instruction
      -- that changes neither code nor frames.
      have hkeep : ∀ (envC' envH' stackC' stackH' :
            List Int) (pcC' pcH' : Nat),
          envH' = envC' → stackH' = stackC' →
          (hst.pc = cst.pc + pc₀ →
            pcH' = pcC' + pc₀) →
          (hst.pc = cst.pc → pcH' = pcC') →
          StateRel code₀ pc₀ segment funcsC frames₀C
            frames₀
            ⟨cst.code, pcC', envC', stackC',
              cst.frames⟩
            ⟨hst.code, pcH', envH', stackH',
              hst.frames, hst.heap⟩ := by
        intro envC' envH' stackC' stackH' pcC' pcH'
          henv' hstack' hpcSeg hpcBody
        refine ⟨henv', hstack', pushedC, pushedH,
          hframesC, hframesH, ?_⟩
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
          refine ⟨⟨hst.code, hst.pc + 1,
            (execInstr ⟨hst.env, hst.stack⟩ i).env,
            (execInstr ⟨hst.env, hst.stack⟩ i).stack,
            hst.frames, hst.heap⟩, ?_, ?_, rfl⟩
          · simp [hStep, hhead, CInstr.toH]
          · exact hkeep _ _ _ _ _ _
              (by simp [henv, hstack])
              (by simp [henv, hstack])
              (by intro h; omega)
              (by intro h; omega)
      | jumpFwd n =>
          simp only [cStep, hcodeInstr] at hstep
          injection hstep with hstep
          subst hstep
          refine ⟨⟨hst.code, hst.pc + 1 + n, hst.env,
            hst.stack, hst.frames, hst.heap⟩, ?_, ?_,
            rfl⟩
          · simp [hStep, hhead, CInstr.toH]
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
          refine ⟨⟨hst.code, hst.pc - n, hst.env,
            hst.stack, hst.frames, hst.heap⟩, ?_, ?_,
            rfl⟩
          · simp [hStep, hhead, CInstr.toH]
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
                  have hstackH : hst.stack =
                      b :: a :: rest := by
                    rw [hstack, hstackC]
                  by_cases hlt2 : a < b
                  · simp only [cStep, hcodeInstr,
                      hstackC, if_pos hlt2] at hstep
                    injection hstep with hstep
                    subst hstep
                    refine ⟨⟨hst.code, hst.pc + 1 + n,
                      hst.env, rest, hst.frames,
                      hst.heap⟩, ?_, ?_, rfl⟩
                    · simp [hStep, hhead, CInstr.toH,
                        hstackH, hlt2]
                    · exact hkeep _ _ _ _ _ _ henv rfl
                        (by intro h; omega)
                        (by intro h; omega)
                  · simp only [cStep, hcodeInstr,
                      hstackC, if_neg hlt2] at hstep
                    injection hstep with hstep
                    subst hstep
                    refine ⟨⟨hst.code, hst.pc + 1,
                      hst.env, rest, hst.frames,
                      hst.heap⟩, ?_, ?_, rfl⟩
                    · simp [hStep, hhead, CInstr.toH,
                        hstackH, hlt2]
                    · exact hkeep _ _ _ _ _ _ henv rfl
                        (by intro h; omega)
                        (by intro h; omega)
      | drop =>
          cases hstackC : cst.stack with
          | nil =>
              simp [cStep, hcodeInstr, hstackC] at hstep
          | cons x rest =>
              have hstackH : hst.stack = x :: rest := by
                rw [hstack, hstackC]
              simp only [cStep, hcodeInstr, hstackC]
                at hstep
              injection hstep with hstep
              subst hstep
              refine ⟨⟨hst.code, hst.pc + 1, hst.env,
                rest, hst.frames, hst.heap⟩, ?_, ?_,
                rfl⟩
              · simp [hStep, hhead, CInstr.toH,
                  hstackH]
              · exact hkeep _ _ _ _ _ _ henv rfl
                  (by intro h; omega)
                  (by intro h; omega)
      | popEnv =>
          cases henvC : cst.env with
          | nil =>
              simp [cStep, hcodeInstr, henvC] at hstep
          | cons x env' =>
              have henvH : hst.env = x :: env' := by
                rw [henv, henvC]
              simp only [cStep, hcodeInstr, henvC]
                at hstep
              injection hstep with hstep
              subst hstep
              refine ⟨⟨hst.code, hst.pc + 1, env',
                x :: hst.stack, hst.frames,
                hst.heap⟩, ?_, ?_, rfl⟩
              · simp [hStep, hhead, CInstr.toH, henvH]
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
                  have hstackH : hst.stack =
                      arg :: rest := by
                    rw [hstack, hstackC]
                  have hbodyMem : body ∈ funcsC :=
                    List.mem_of_getElem? hfunc
                  simp only [cStep, hcodeInstr, hfunc,
                    hstackC] at hstep
                  injection hstep with hstep
                  subst hstep
                  refine ⟨⟨body.map CInstr.toH, 0,
                    [arg], rest,
                    ⟨hst.code, hst.pc + 1, hst.env⟩ ::
                      hst.frames, hst.heap⟩, ?_, ?_,
                    rfl⟩
                  · have hfuncH :
                        (funcsC.map
                          (List.map CInstr.toH))[f]? =
                        some (body.map CInstr.toH) := by
                      rw [List.getElem?_map, hfunc]
                      rfl
                    simp [hStep, hhead, CInstr.toH,
                      hfuncH, hstackH]
                  · refine ⟨rfl, rfl,
                      ⟨cst.code, cst.pc + 1, cst.env⟩ ::
                        pushedC,
                      ⟨hst.code, hst.pc + 1, hst.env⟩ ::
                        pushedH,
                      by simp [hframesC],
                      by simp [hframesH],
                      Or.inr ⟨body, hbodyMem, rfl, rfl,
                        rfl, ?_⟩⟩
                    cases hcode with
                    | inl h =>
                        obtain ⟨h1, h2, h3, h4, h5⟩ := h
                        refine ⟨[], [],
                          ⟨cst.code, cst.pc + 1,
                            cst.env⟩,
                          ⟨hst.code, hst.pc + 1,
                            hst.env⟩,
                          by simp [h4], by simp [h5],
                          HForall2.nil, by simp,
                          h1, h2, by show hst.pc + 1 = cst.pc + 1 + pc₀; omega, henv⟩
                    | inr h =>
                        obtain ⟨body₀, hbody₀, h1, h2, h3,
                          bodyFrames, bodyFramesH, segFr,
                          segFrH, hpushC, hpushH,
                          hforall, hbodyFrames, hsegFr,
                          hsegFrHcode, hsegFrHpc,
                          hsegFrHenv⟩ := h
                        refine ⟨⟨cst.code, cst.pc + 1,
                            cst.env⟩ :: bodyFrames,
                          ⟨hst.code, hst.pc + 1,
                            hst.env⟩ :: bodyFramesH,
                          segFr, segFrH,
                          by simp [hpushC],
                          by simp [hpushH],
                          HForall2.cons
                            ⟨body₀, hbody₀, h1, h2,
                              by simp [h3], henv⟩
                            hforall,
                          ?_, hsegFr, hsegFrHcode,
                          hsegFrHpc, hsegFrHenv⟩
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
              obtain ⟨body, hbody, hcodeEq, hcodeH,
                hpcH, bodyFrames, bodyFramesH, segFr,
                segFrH, hpushC, hpushH, hforall,
                hbodyFrames, hsegFr, hsegFrHcode,
                hsegFrHpc, hsegFrHenv⟩ := h
              cases bodyFrames with
              | nil =>
                  have hbodyFramesH : bodyFramesH = [] := by
                    cases hforall with
                    | nil => rfl
                  have hframesEqC : cst.frames =
                      segFr :: frames₀C := by
                    rw [hframesC, hpushC]
                    rfl
                  have hframesEqH : hst.frames =
                      segFrH :: frames₀ := by
                    rw [hframesH, hpushH, hbodyFramesH]
                    rfl
                  simp only [cStep, hcodeInstr,
                    hframesEqC] at hstep
                  injection hstep with hstep
                  subst hstep
                  refine ⟨⟨segFrH.code, segFrH.pc,
                    segFrH.env, hst.stack, frames₀,
                    hst.heap⟩, ?_, ?_, rfl⟩
                  · simp [hStep, hhead, CInstr.toH,
                      hframesEqH]
                  · refine ⟨by rw [hsegFrHenv],
                      hstack, [], [], rfl, rfl,
                      Or.inl ⟨hsegFr, hsegFrHcode,
                        hsegFrHpc, rfl, rfl⟩⟩
              | cons fr bodyFrames =>
                  obtain ⟨hfrH, bodyFramesH', hrelFr,
                    hforall', hbodyFramesH⟩ :
                      ∃ hfrH bodyFramesH',
                        BodyFrameRel funcsC fr hfrH ∧
                        HForall2
                          (BodyFrameRel funcsC)
                          bodyFrames bodyFramesH' ∧
                        bodyFramesH =
                          hfrH :: bodyFramesH' := by
                    cases hforall with
                    | cons h1 h2 => exact ⟨_, _, h1, h2,
                        rfl⟩
                  obtain ⟨body₀, hbody₀, hfrCode,
                    hfrHcode, hfrHpc, hfrHenv⟩ :=
                    hrelFr
                  have hframesEqC : cst.frames =
                      fr :: ((bodyFrames ++ [segFr]) ++
                        frames₀C) := by
                    rw [hframesC, hpushC]
                    simp [List.append_assoc]
                  have hframesEqH : hst.frames =
                      hfrH :: ((bodyFramesH' ++
                        [segFrH]) ++ frames₀) := by
                    rw [hframesH, hpushH, hbodyFramesH]
                    simp [List.append_assoc]
                  simp only [cStep, hcodeInstr,
                    hframesEqC] at hstep
                  injection hstep with hstep
                  subst hstep
                  refine ⟨⟨hfrH.code, hfrH.pc, hfrH.env,
                    hst.stack,
                    (bodyFramesH' ++ [segFrH]) ++
                      frames₀, hst.heap⟩, ?_, ?_,
                    rfl⟩
                  · simp [hStep, hhead, CInstr.toH,
                      hframesEqH]
                  · refine ⟨by rw [hfrHenv], hstack,
                      bodyFrames ++ [segFr],
                      bodyFramesH' ++ [segFrH],
                      rfl, rfl,
                      Or.inr ⟨body₀, hbody₀, hfrCode,
                        hfrHcode, hfrHpc,
                        bodyFrames, bodyFramesH',
                        segFr, segFrH, rfl, rfl,
                        hforall', ?_, hsegFr,
                        hsegFrHcode, hsegFrHpc,
                        hsegFrHenv⟩⟩
                    intro fr' hfr'
                    exact hbodyFrames fr'
                      (List.mem_cons_of_mem fr hfr')

/-- Simulation transfer: a whole embedded segment
    execution in the control-flow machine is a
    heap-machine execution with the heap untouched,
    ending in the related state. -/
theorem hSteps_of_cSteps {code₀ : List HInstr}
    {pc₀ : Nat} {segment : List CInstr}
    {funcsC : List (List CInstr)}
    {frames₀C : List Frame} {frames₀ : List HFrame}
    (hseg : SegH code₀ pc₀
      (segment.map CInstr.toH))
    (hokSeg : JumpBackOK segment)
    (hokFuncs : ∀ body ∈ funcsC, JumpBackOK body)
    (hnoRet : NoRet segment)
    {cst cst' : CState}
    (h : CSteps funcsC cst cst') :
    ∀ {hst : HState},
      StateRel code₀ pc₀ segment funcsC frames₀C
        frames₀ cst hst →
      ∃ hst',
        HSteps (funcsC.map (List.map CInstr.toH))
          hst hst' ∧
        StateRel code₀ pc₀ segment funcsC frames₀C
          frames₀ cst' hst' ∧
        hst'.heap = hst.heap := by
  induction h with
  | refl =>
      intro hst hrel
      exact ⟨hst, HSteps.refl _, hrel, rfl⟩
  | step hstep _ ih =>
      intro hst hrel
      obtain ⟨hst₁, hh1, hrel₁, hheap₁⟩ :=
        hStep_of_cStep hseg hokSeg hokFuncs hnoRet
          hstep hrel
      obtain ⟨hst₂, hh2, hrel₂, hheap₂⟩ := ih hrel₁
      exact ⟨hst₂,
        HSteps.trans (HSteps.one hh1) hh2, hrel₂,
        by rw [hheap₂, hheap₁]⟩

/-- Embedded sum-layer segment execution in the
    heap machine: exact code, pc, frames and heap
    restoration, by simulation. -/
theorem hSteps_compileV_segment {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {a : VExpr} {v : VVal}
    (hs : a.shapeOf = some v.shape)
    (h : vEval fuel funcs env a = some v)
    (code : List HInstr) (pc : Nat)
    (stack : List Int) (frames : List HFrame)
    (heap : List (List Int))
    (hseg : SegH code pc
      ((compileV a).map CInstr.toH)) :
    HSteps
      ((compileFuncs funcs).map (List.map CInstr.toH))
      ⟨code, pc, env, stack, frames, heap⟩
      ⟨code, pc + (compileV a).length, env,
        vSlots v ++ stack, frames, heap⟩ := by
  have hcsteps := compileV_preserves env a v hs h
    (compileV a) 0 stack [] (Seg.self _)
  have hrel : StateRel code pc (compileV a)
      (compileFuncs funcs) [] frames
      ⟨compileV a, 0, env, stack, []⟩
      ⟨code, pc, env, stack, frames, heap⟩ :=
    ⟨rfl, rfl, [], [], rfl, rfl,
      Or.inl ⟨rfl, rfl, by simp, rfl, rfl⟩⟩
  obtain ⟨hst', hhsteps, hrel', hheap⟩ :=
    hSteps_of_cSteps hseg (compileV_jumpBackOK a)
      (fun body hbody =>
        compileFuncs_jumpBackOK hbody)
      (compileV_noRet a) hcsteps hrel
  obtain ⟨henv, hstack, pushedC, pushedH, hframesC,
    hframesH, hcode⟩ := hrel'
  cases hcode with
  | inl hsegCase =>
      obtain ⟨-, hcodeH, hpcH, -, hpushedH⟩ :=
        hsegCase
      have hframesEq : hst'.frames = frames := by
        rw [hframesH, hpushedH]
        rfl
      have hstate : hst' =
          ⟨code, pc + (compileV a).length, env,
            vSlots v ++ stack, frames, heap⟩ := by
        cases hst' with
        | mk code' pc' env' stack' frames' heap' =>
            dsimp only at hcodeH hpcH henv hstack
            simp only [HState.mk.injEq]
            exact ⟨hcodeH, by omega, henv, hstack,
              hframesEq, hheap⟩
      rw [hstate] at hhsteps
      exact hhsteps
  | inr hbodyCase =>
      obtain ⟨body, -, -, -, -, bodyFrames, -,
        segFr, -, hpushC, -⟩ := hbodyCase
      have hpushed : pushedC = [] := by
        simpa using hframesC.symm
      rw [hpushC] at hpushed
      cases bodyFrames <;> simp at hpushed

/-- Static shape of a heap-layer value: a sum-layer
    value, or a vector of sum-layer elements. -/
inductive HShape where
  | ofV (s : VShape)
  | vec (elem : VShape)
  deriving DecidableEq, Repr

/-- Stack slots a heap-layer value occupies: a
    vector is one address slot. -/
def HShape.width : HShape → Nat
  | .ofV s => s.width
  | .vec _ => 1

/-- Heap-layer values. -/
inductive HVal where
  | ofV (v : VVal)
  | vec (elem : VShape) (addr : Nat)
  deriving DecidableEq, Repr

/-- The shape of a heap-layer value. -/
def HVal.shape : HVal → HShape
  | .ofV v => .ofV v.shape
  | .vec elem _ => .vec elem

/-- Flattened stack layout of a heap-layer value. -/
def hSlots : HVal → List Int
  | .ofV v => vSlots v
  | .vec _ addr => [(addr : Int)]

/-- The slot count of a heap-layer value is its
    shape's width. -/
theorem hSlots_length (v : HVal) :
    (hSlots v).length = v.shape.width := by
  cases v with
  | ofV v =>
      simp [hSlots, HVal.shape, HShape.width,
        vSlots_length]
  | vec elem addr =>
      simp [hSlots, HVal.shape, HShape.width]

/- Heap-layer expressions: a sum-layer value,
    vector literal, push, dynamic get/set and
    length.  The element list is its own inductive
    so the recursion stays structural. -/
mutual
inductive HExpr where
  | ofV (a : VExpr)
  | vecLit (elem : VShape) (elems : HExprList)
  | vecPush (a e : HExpr)
  | vecGet (a i : HExpr)
  | vecSet (a i e : HExpr)
  | vecLen (a : HExpr)
  deriving DecidableEq, Repr
inductive HExprList where
  | nil
  | cons (e : HExpr) (rest : HExprList)
  deriving DecidableEq, Repr
end

/-- Element count of a literal list. -/
def HExprList.count : HExprList → Nat
  | .nil => 0
  | .cons _ rest => rest.count + 1

/-- The machine cell for a list of element values:
    last element's slots on top, as construction
    leaves them. -/
def cellOf (vals : List HVal) : List Int :=
  (vals.map hSlots).reverse.flatten

theorem cellOf_cons (v : HVal) (vals : List HVal) :
    cellOf (v :: vals) = cellOf vals ++ hSlots v := by
  simp [cellOf, List.map_cons, List.reverse_cons,
    List.flatten_append]

theorem cellOf_length {elem : VShape}
    {vals : List HVal}
    (h : ∀ v ∈ vals, v.shape = .ofV elem) :
    (cellOf vals).length = vals.length * elem.width := by
  induction vals with
  | nil => simp [cellOf]
  | cons v vals ih =>
      have hv := h v (by simp)
      have hrest : ∀ x ∈ vals, x.shape = .ofV elem :=
        fun x hx => h x (List.mem_cons_of_mem v hx)
      rw [cellOf_cons, List.length_append, ih hrest]
      have hlen : (hSlots v).length = elem.width := by
        rw [hSlots_length, hv]
        rfl
      rw [hlen]
      simp only [List.length_cons]
      rw [Nat.add_mul]
      simp

/-- Source heap relation: each source cell of
    values corresponds to the machine cell of its
    flattened slots. -/
def HeapRel (heap : List (VShape × List HVal))
    (machineHeap : List (List Int)) : Prop :=
  HForall2 (fun p cell =>
      cell = (p.2.length : Int) :: cellOf p.2)
    heap machineHeap

/-- Heap well-formedness: every cell's elements
    have the cell's element shape. -/
def HeapWF (heap : List (VShape × List HVal)) :
    Prop :=
  ∀ p ∈ heap, ∀ v ∈ p.2, v.shape = .ofV p.1

theorem HeapRel.length {heap : List (VShape × List HVal)}
    {machineHeap : List (List Int)}
    (h : HeapRel heap machineHeap) :
    machineHeap.length = heap.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem HeapRel.getElem? {heap : List (VShape × List HVal)}
    {machineHeap : List (List Int)}
    (h : HeapRel heap machineHeap) {addr : Nat}
    {p : VShape × List HVal}
    (haddr : heap[addr]? = some p) :
    machineHeap[addr]? =
      some ((p.2.length : Int) :: cellOf p.2) := by
  induction h generalizing addr with
  | nil => simp at haddr
  | cons hcell _ ih =>
      cases addr with
      | zero =>
          simp only [List.getElem?_cons_zero] at haddr ⊢
          injection haddr with haddr
          rw [hcell, ← haddr]
      | succ addr =>
          simp only [List.getElem?_cons_succ] at haddr ⊢
          exact ih haddr

theorem HeapRel.append {heap : List (VShape × List HVal)}
    {machineHeap : List (List Int)}
    (h : HeapRel heap machineHeap)
    (elem : VShape) (vals : List HVal) :
    HeapRel (heap ++ [(elem, vals)])
      (machineHeap ++
        [(vals.length : Int) :: cellOf vals]) := by
  induction h with
  | nil =>
      exact HForall2.cons rfl HForall2.nil
  | cons hcell _ ih =>
      exact HForall2.cons hcell ih

/- Source evaluation with heap threading; the
    source heap holds element values, the machine
    heap their flattened slots (`HeapRel`).  `none`
    on fuel exhaustion, a non-vector, a bad address
    or an out-of-range index.  Push/set allocate a
    fresh cell, as the machine does. -/
mutual
def hEval (fuel : Nat) (funcs : List CExpr)
    (env : List Int) (heap : List (VShape × List HVal)) :
    HExpr → Option (HVal × List (VShape × List HVal))
  | .ofV a =>
      (vEval fuel funcs env a).map
        (fun v => (.ofV v, heap))
  | .vecLit elem elems =>
      match hEvalList fuel funcs env heap elems with
      | some (vals, heap') =>
          some (.vec elem heap'.length,
            heap' ++ [(elem, vals)])
      | none => none
  | .vecPush a e =>
      match hEval fuel funcs env heap a with
      | some (.vec elem addr, heap₁) =>
          match hEval fuel funcs env heap₁ e with
          | some (.ofV v, heap₂) =>
              match heap₂[addr]? with
              | some (elem₀, vals) =>
                  if elem₀ = elem then
                    some (.vec elem heap₂.length,
                      heap₂ ++
                        [(elem, vals ++ [.ofV v])])
                  else none
              | none => none
          | _ => none
      | _ => none
  | .vecGet a i =>
      match hEval fuel funcs env heap a with
      | some (.vec elem addr, heap₁) =>
          match hEval fuel funcs env heap₁ i with
          | some (.ofV (.ofD (.ofN (.int idx))),
              heap₂) =>
              if 0 ≤ idx then
                match heap₂[addr]? with
                | some (elem₀, vals) =>
                    if elem₀ = elem then
                      match vals[idx.toNat]? with
                      | some v => some (v, heap₂)
                      | none => none
                    else none
                | none => none
              else none
          | _ => none
      | _ => none
  | .vecSet a i e =>
      match hEval fuel funcs env heap a with
      | some (.vec elem addr, heap₁) =>
          match hEval fuel funcs env heap₁ i with
          | some (.ofV (.ofD (.ofN (.int idx))),
              heap₂) =>
              match hEval fuel funcs env heap₂ e with
              | some (.ofV v, heap₃) =>
                  if 0 ≤ idx then
                    match heap₃[addr]? with
                    | some (elem₀, vals) =>
                        if elem₀ = elem ∧
                            idx.toNat < vals.length then
                          some (.vec elem heap₃.length,
                            heap₃ ++
                              [(elem,
                                vals.set idx.toNat
                                  (.ofV v))])
                        else none
                    | none => none
                  else none
              | _ => none
          | _ => none
      | _ => none
  | .vecLen a =>
      match hEval fuel funcs env heap a with
      | some (.vec _ addr, heap₁) =>
          match heap₁[addr]? with
          | some (_, vals) =>
              some (.ofV (.ofD (.ofN
                (.int (vals.length : Int)))), heap₁)
          | none => none
      | _ => none
def hEvalList (fuel : Nat) (funcs : List CExpr)
    (env : List Int) (heap : List (VShape × List HVal)) :
    HExprList →
      Option (List HVal × List (VShape × List HVal))
  | .nil => some ([], heap)
  | .cons e rest =>
      match hEval fuel funcs env heap e with
      | some (v, heap₁) =>
          match hEvalList fuel funcs env heap₁ rest with
          | some (vals, heap₂) =>
              some (v :: vals, heap₂)
          | none => none
      | none => none
end

/- The static shape of a heap-layer expression;
    `none` when an operation is applied to a
    non-vector or element/index shapes disagree. -/
mutual
def HExpr.shapeOf : HExpr → Option HShape
  | .ofV a => a.shapeOf.map .ofV
  | .vecLit elem elems =>
      if elems.allShapeOf elem then
        some (.vec elem)
      else none
  | .vecPush a e =>
      match a.shapeOf, e.shapeOf with
      | some (.vec elem), some (.ofV s) =>
          if s = elem then some (.vec elem)
          else none
      | _, _ => none
  | .vecGet a i =>
      match a.shapeOf, i.shapeOf with
      | some (.vec elem),
          some (.ofV (.ofD (.ofN .int))) =>
          some (.ofV elem)
      | _, _ => none
  | .vecSet a i e =>
      match a.shapeOf, i.shapeOf, e.shapeOf with
      | some (.vec elem),
          some (.ofV (.ofD (.ofN .int))),
          some (.ofV s) =>
          if s = elem then some (.vec elem)
          else none
      | _, _, _ => none
  | .vecLen a =>
      match a.shapeOf with
      | some (.vec _) =>
          some (.ofV (.ofD (.ofN .int)))
      | _ => none
def HExprList.allShapeOf (elem : VShape) :
    HExprList → Bool
  | .nil => true
  | .cons e rest =>
      (e.shapeOf == some (.ofV elem)) &&
        rest.allShapeOf elem
end

/-- The element width a vector operation shuffles,
    from the scrutinee's static shape. -/
def HExpr.elemWidthOf (a : HExpr) : Nat :=
  match a.shapeOf with
  | some (.vec elem) => elem.width
  | _ => 0

/- Compilation: sum-layer segments embed by
    instruction mapping; vector operations are the
    five heap instructions with static element
    width. -/
mutual
def compileH : HExpr → List HInstr
  | .ofV a => (compileV a).map CInstr.toH
  | .vecLit elem elems =>
      compileHList elems ++
        [HInstr.alloc elems.count elem.width]
  | .vecPush a e =>
      compileH a ++
        (compileH e ++ [HInstr.pushElem a.elemWidthOf])
  | .vecGet a i =>
      compileH a ++
        (compileH i ++ [HInstr.getElem a.elemWidthOf])
  | .vecSet a i e =>
      compileH a ++
        (compileH i ++
          (compileH e ++
            [HInstr.setElem a.elemWidthOf]))
  | .vecLen a =>
      compileH a ++ [HInstr.vecLen a.elemWidthOf]
def compileHList : HExprList → List HInstr
  | .nil => []
  | .cons e rest => compileH e ++ compileHList rest
end

theorem mem_set_or_mem {α : Type} {x y : α}
    {vals : List α} {i : Nat}
    (h : x ∈ vals.set i y) : x = y ∨ x ∈ vals := by
  induction vals generalizing i with
  | nil => simp at h
  | cons z vals ih =>
      cases i with
      | zero =>
          simp only [List.set, List.mem_cons] at h
          cases h with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (List.mem_cons_of_mem z h)
      | succ i =>
          simp only [List.set, List.mem_cons] at h
          cases h with
          | inl h =>
              exact Or.inr (by rw [h]; simp)
          | inr h =>
              cases ih h with
              | inl h => exact Or.inl h
              | inr h =>
                  exact Or.inr (List.mem_cons_of_mem z h)

theorem HeapWF.append {heap : List (VShape × List HVal)}
    {elem : VShape} {vals : List HVal}
    (h : HeapWF heap)
    (hvals : ∀ v ∈ vals, v.shape = .ofV elem) :
    HeapWF (heap ++ [(elem, vals)]) := by
  intro p hp v hv
  rw [List.mem_append] at hp
  cases hp with
  | inl hp => exact h p hp v hv
  | inr hp =>
      simp only [List.mem_singleton] at hp
      rw [hp] at hv
      rw [hp]
      exact hvals v hv

/- Shape soundness and heap well-formedness
    preservation: a well-shaped expression over a
    well-formed heap evaluates to a value of that
    shape and a well-formed heap. -/
mutual
theorem hEval_shapeOf {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (VShape × List HVal))
      (a : HExpr) (s : HShape) (v : HVal)
      (heap' : List (VShape × List HVal)),
      HeapWF heap → a.shapeOf = some s →
      hEval fuel funcs env heap a = some (v, heap') →
      v.shape = s ∧ HeapWF heap'
  | env, heap, .ofV a, s, v, heap', hwf, hs, h => by
      cases hv : vEval fuel funcs env a with
      | none => simp [hEval, hv] at h
      | some w =>
          simp only [hEval, hv, Option.map_some] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          cases hsa : a.shapeOf with
          | none => simp [HExpr.shapeOf, hsa] at hs
          | some t =>
              have hw := vEval_shapeOf env a t w hsa hv
              simp only [HExpr.shapeOf, hsa,
                Option.map_some] at hs
              injection hs with hs
              exact ⟨by rw [HVal.shape, hw, ← hs], hwf⟩
  | env, heap, .vecLit elem elems, s, v, heap',
      hwf, hs, h => by
      cases hl : hEvalList fuel funcs env heap elems with
      | none => simp [hEval, hl] at h
      | some p =>
          obtain ⟨vals, heap''⟩ := p
          simp only [hEval, hl] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          by_cases hall : elems.allShapeOf elem
          · simp [HExpr.shapeOf, hall] at hs
            obtain ⟨hvals, -, hwf'⟩ :=
              hEvalList_shapeOf env heap elems elem
                vals heap'' hwf hall hl
            exact ⟨hs, hwf'.append hvals⟩
          · have hfalse : elems.allShapeOf elem =
                false := Bool.not_eq_true _ |>.mp hall
            simp [HExpr.shapeOf, hfalse] at hs
  | env, heap, .vecPush a e, s, v, heap', hwf, hs,
      h => by
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases he : hEval fuel funcs env heap₁ e with
              | none => simp [hEval, ha, he] at h
              | some q =>
                  obtain ⟨ve, heap₂⟩ := q
                  cases ve with
                  | vec _ _ => simp [hEval, ha, he] at h
                  | ofV w =>
                      cases hcell : heap₂[addr]? with
                      | none =>
                          simp [hEval, ha, he, hcell] at h
                      | some cell =>
                          obtain ⟨elem₀, vals⟩ := cell
                          by_cases helem : elem₀ = elem
                          · simp only [hEval, ha, he,
                              hcell, if_pos helem] at h
                            injection h with h
                            injection h with h1 h2
                            subst h1
                            subst h2
                            obtain rfl : elem = elem₀ := helem.symm
                            cases hsa : a.shapeOf with
                            | none =>
                                simp [HExpr.shapeOf, hsa]
                                  at hs
                            | some sa =>
                                cases sa with
                                | ofV t =>
                                    simp [HExpr.shapeOf,
                                      hsa] at hs
                                | vec elem₁ =>
                                    obtain ⟨haShape,
                                      hwf₁⟩ :=
                                      hEval_shapeOf env
                                        heap a
                                        (.vec elem₁)
                                        (.vec elem addr)
                                        heap₁ hwf hsa ha
                                    simp only [HVal.shape,
                                      HShape.vec.injEq]
                                      at haShape
                                    subst haShape
                                    cases hse :
                                        e.shapeOf with
                                    | none =>
                                        simp [HExpr.shapeOf,
                                          hsa, hse] at hs
                                    | some se =>
                                        cases se with
                                        | vec _ =>
                                            simp
                                              [HExpr.shapeOf,
                                                hsa, hse]
                                              at hs
                                        | ofV t =>
                                            by_cases ht :
                                                t = elem
                                            · subst t
                                              simp
                                                [HExpr.shapeOf,
                                                  hsa, hse]
                                                at hs
                                              obtain
                                                ⟨heShape,
                                                  hwf₂⟩ :=
                                                hEval_shapeOf
                                                  env heap₁ e
                                                  (.ofV elem)
                                                  (.ofV w)
                                                  heap₂ hwf₁
                                                  hse he
                                              have hvals :
                                                  ∀ x ∈ vals,
                                                    x.shape =
                                                      .ofV
                                                        elem := by
                                                intro x hx
                                                exact hwf₂
                                                  (elem, vals)
                                                  (List.mem_of_getElem?
                                                    hcell)
                                                  x hx
                                              refine
                                                ⟨hs,
                                                  hwf₂.append
                                                    ?_⟩
                                              intro x hx
                                              rw [List.mem_append]
                                                at hx
                                              cases hx with
                                              | inl hx =>
                                                  exact hvals
                                                    x hx
                                              | inr hx =>
                                                  simp only
                                                    [List.mem_singleton]
                                                    at hx
                                                  rw [hx]
                                                  exact heShape
                                            · simp
                                                [HExpr.shapeOf,
                                                  hsa, hse, ht]
                                                at hs
                          · simp [hEval, ha, he, hcell,
                              helem] at h
  | env, heap, .vecGet a i, s, v, heap', hwf, hs,
      h => by
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases hi : hEval fuel funcs env heap₁ i with
              | none => simp [hEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [hEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [hEval, ha, hi] at h
                      | inr _ _ =>
                          simp [hEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [hEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [hEval, ha, hi]
                                    at h
                              | int idx =>
                                  by_cases hidx :
                                      0 ≤ idx
                                  · cases hcell :
                                        heap₂[addr]? with
                                    | none =>
                                        simp [hEval, ha, hi,
                                          hidx, hcell] at h
                                    | some cell =>
                                        obtain ⟨elem₀,
                                          vals⟩ := cell
                                        by_cases helem :
                                            elem₀ = elem
                                        · cases hget :
                                              vals[idx.toNat]?
                                              with
                                          | none =>
                                              simp [hEval, ha,
                                                hi, hidx,
                                                hcell, helem,
                                                hget] at h
                                          | some v₀ =>
                                              simp only
                                                [hEval, ha, hi,
                                                  if_pos hidx,
                                                  hcell,
                                                  if_pos helem,
                                                  hget] at h
                                              injection h
                                                with h
                                              injection h
                                                with h1 h2
                                              subst h1
                                              subst h2
                                              obtain rfl : elem = elem₀ := helem.symm
                                              cases hsa :
                                                  a.shapeOf with
                                              | none =>
                                                  simp
                                                    [HExpr.shapeOf,
                                                      hsa] at hs
                                              | some sa =>
                                                  cases sa with
                                                  | ofV t =>
                                                      simp
                                                        [HExpr.shapeOf,
                                                          hsa]
                                                        at hs
                                                  | vec elem₁ =>
                                                      obtain
                                                        ⟨haShape,
                                                          hwf₁⟩ :=
                                                        hEval_shapeOf
                                                          env heap
                                                          a
                                                          (.vec
                                                            elem₁)
                                                          (.vec
                                                            elem
                                                            addr)
                                                          heap₁
                                                          hwf hsa
                                                          ha
                                                      simp only
                                                        [HVal.shape,
                                                          HShape.vec.injEq]
                                                        at haShape
                                                      subst
                                                        haShape
                                                      cases hsi :
                                                          i.shapeOf
                                                          with
                                                      | none =>
                                                          simp
                                                            [HExpr.shapeOf,
                                                              hsa,
                                                              hsi]
                                                            at hs
                                                      | some si =>
                                                          obtain
                                                            ⟨hiShape,
                                                              hwf₂⟩ :=
                                                            hEval_shapeOf
                                                              env
                                                              heap₁
                                                              i si
                                                              (.ofV
                                                                (.ofD
                                                                  (.ofN
                                                                    (.int
                                                                      idx))))
                                                              heap₂
                                                              hwf₁
                                                              hsi hi
                                                          simp only
                                                            [HVal.shape,
                                                              VVal.shape,
                                                              DVal.shape,
                                                              NVal.shape]
                                                            at hiShape
                                                          simp
                                                            [HExpr.shapeOf,
                                                              hsa, hsi,
                                                              ← hiShape]
                                                            at hs
                                                          refine
                                                            ⟨?_,
                                                              hwf₂⟩
                                                          rw [← hs]
                                                          exact
                                                            hwf₂
                                                              (elem,
                                                                vals)
                                                              (List.mem_of_getElem?
                                                                hcell)
                                                              v₀
                                                              (List.mem_of_getElem?
                                                                hget)
                                        · simp [hEval, ha,
                                            hi, hidx, hcell,
                                            helem] at h
                                  · simp [hEval, ha, hi,
                                      hidx] at h
  | env, heap, .vecSet a i e, s, v, heap', hwf, hs,
      h => by
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases hi : hEval fuel funcs env heap₁ i with
              | none => simp [hEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [hEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [hEval, ha, hi] at h
                      | inr _ _ =>
                          simp [hEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [hEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [hEval, ha, hi]
                                    at h
                              | int idx =>
                                  cases he :
                                      hEval fuel funcs
                                        env heap₂ e with
                                  | none =>
                                      simp [hEval, ha, hi,
                                        he] at h
                                  | some r =>
                                      obtain ⟨ve, heap₃⟩ :=
                                        r
                                      cases ve with
                                      | vec _ _ =>
                                          simp [hEval, ha,
                                            hi, he] at h
                                      | ofV w =>
                                          by_cases hidx :
                                              0 ≤ idx
                                          · cases hcell :
                                                heap₃[addr]?
                                                with
                                            | none =>
                                                simp [hEval,
                                                  ha, hi, he,
                                                  hidx, hcell]
                                                  at h
                                            | some cell =>
                                                obtain ⟨elem₀,
                                                  vals⟩ :=
                                                  cell
                                                by_cases hcond :
                                                    elem₀ =
                                                      elem ∧
                                                    idx.toNat <
                                                      vals.length
                                                · simp only
                                                    [hEval, ha,
                                                      hi, he,
                                                      if_pos
                                                        hidx,
                                                      hcell,
                                                      if_pos
                                                        hcond]
                                                    at h
                                                  injection h
                                                    with h
                                                  injection h
                                                    with h1 h2
                                                  subst h1
                                                  subst h2
                                                  obtain
                                                    ⟨helem,
                                                      hlt⟩ :=
                                                    hcond
                                                  obtain rfl : elem = elem₀ := helem.symm
                                                  cases hsa :
                                                      a.shapeOf
                                                      with
                                                  | none =>
                                                      simp
                                                        [HExpr.shapeOf,
                                                          hsa]
                                                        at hs
                                                  | some sa =>
                                                      cases sa
                                                        with
                                                      | ofV t =>
                                                          simp
                                                            [HExpr.shapeOf,
                                                              hsa]
                                                            at hs
                                                      | vec
                                                          elem₁ =>
                                                          obtain
                                                            ⟨haShape,
                                                              hwf₁⟩ :=
                                                            hEval_shapeOf
                                                              env
                                                              heap a
                                                              (.vec
                                                                elem₁)
                                                              (.vec
                                                                elem
                                                                addr)
                                                              heap₁
                                                              hwf
                                                              hsa ha
                                                          simp only
                                                            [HVal.shape,
                                                              HShape.vec.injEq]
                                                            at haShape
                                                          subst
                                                            haShape
                                                          cases hsi :
                                                              i.shapeOf
                                                              with
                                                          | none =>
                                                              simp
                                                                [HExpr.shapeOf,
                                                                  hsa,
                                                                  hsi]
                                                                at hs
                                                          | some
                                                              si =>
                                                              obtain
                                                                ⟨hiShape,
                                                                  hwf₂⟩ :=
                                                                hEval_shapeOf
                                                                  env
                                                                  heap₁
                                                                  i si
                                                                  (.ofV
                                                                    (.ofD
                                                                      (.ofN
                                                                        (.int
                                                                          idx))))
                                                                  heap₂
                                                                  hwf₁
                                                                  hsi
                                                                  hi
                                                              cases
                                                                hse :
                                                                e.shapeOf
                                                                with
                                                              | none =>
                                                                  simp
                                                                    [HExpr.shapeOf,
                                                                      hsa,
                                                                      hsi,
                                                                      hse]
                                                                    at hs
                                                              | some
                                                                  se =>
                                                                  cases
                                                                    se
                                                                    with
                                                                  | vec
                                                                      _ =>
                                                                      simp
                                                                        [HExpr.shapeOf,
                                                                          hsa,
                                                                          hsi,
                                                                          hse]
                                                                        at hs
                                                                  | ofV
                                                                      t =>
                                                                      by_cases
                                                                        ht :
                                                                        t =
                                                                          elem
                                                                      · rw [ht]
                                                                          at hse
                                                                        simp only
                                                                          [HVal.shape,
                                                                            VVal.shape,
                                                                            DVal.shape,
                                                                            NVal.shape]
                                                                          at hiShape
                                                                        simp
                                                                          [HExpr.shapeOf,
                                                                            hsa,
                                                                            hsi,
                                                                            hse,
                                                                            ← hiShape]
                                                                          at hs
                                                                        obtain
                                                                          ⟨heShape,
                                                                            hwf₃⟩ :=
                                                                          hEval_shapeOf
                                                                            env
                                                                            heap₂
                                                                            e
                                                                            (.ofV
                                                                              elem)
                                                                            (.ofV
                                                                              w)
                                                                            heap₃
                                                                            hwf₂
                                                                            hse
                                                                            he
                                                                        have
                                                                          hvals :
                                                                          ∀ x ∈
                                                                            vals.set
                                                                              idx.toNat
                                                                              (.ofV
                                                                                w),
                                                                            x.shape =
                                                                              .ofV
                                                                                elem := by
                                                                          intro
                                                                            x
                                                                            hx
                                                                          cases
                                                                            mem_set_or_mem
                                                                              hx
                                                                            with
                                                                          | inl
                                                                              hx =>
                                                                              rw
                                                                                [hx]
                                                                              exact
                                                                                heShape
                                                                          | inr
                                                                              hx =>
                                                                              exact
                                                                                hwf₃
                                                                                  (elem,
                                                                                    vals)
                                                                                  (List.mem_of_getElem?
                                                                                    hcell)
                                                                                  x
                                                                                  hx
                                                                        exact
                                                                          ⟨hs,
                                                                            hwf₃.append
                                                                              hvals⟩
                                                                      · simp only
                                                                          [HVal.shape,
                                                                            VVal.shape,
                                                                            DVal.shape,
                                                                            NVal.shape]
                                                                          at hiShape
                                                                        simp
                                                                          [HExpr.shapeOf,
                                                                            hsa,
                                                                            hsi,
                                                                            hse,
                                                                            ht,
                                                                            ← hiShape]
                                                                          at hs
                                                · simp [hEval,
                                                    ha, hi, he,
                                                    if_pos hidx,
                                                    hcell,
                                                    if_neg hcond]
                                                    at h
                                          · simp [hEval, ha,
                                              hi, he, hidx]
                                              at h
  | env, heap, .vecLen a, s, v, heap', hwf, hs, h => by
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases hcell : heap₁[addr]? with
              | none => simp [hEval, ha, hcell] at h
              | some cell =>
                  obtain ⟨elem₀, vals⟩ := cell
                  simp only [hEval, ha, hcell] at h
                  injection h with h
                  injection h with h1 h2
                  subst h1
                  subst h2
                  cases hsa : a.shapeOf with
                  | none =>
                      simp [HExpr.shapeOf, hsa] at hs
                  | some sa =>
                      cases sa with
                      | ofV t =>
                          simp [HExpr.shapeOf, hsa] at hs
                      | vec elem₁ =>
                          obtain ⟨-, hwf₁⟩ :=
                            hEval_shapeOf env heap a
                              (.vec elem₁)
                              (.vec elem addr) heap₁ hwf
                              hsa ha
                          simp [HExpr.shapeOf, hsa] at hs
                          exact ⟨hs, hwf₁⟩
theorem hEvalList_shapeOf {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (VShape × List HVal))
      (elems : HExprList) (elem : VShape)
      (vals : List HVal)
      (heap' : List (VShape × List HVal)),
      HeapWF heap → elems.allShapeOf elem = true →
      hEvalList fuel funcs env heap elems =
        some (vals, heap') →
      (∀ v ∈ vals, v.shape = .ofV elem) ∧
        vals.length = elems.count ∧ HeapWF heap'
  | env, heap, .nil, elem, vals, heap', hwf, _,
      h => by
      simp only [hEvalList] at h
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      exact ⟨by simp, rfl, hwf⟩
  | env, heap, .cons e rest, elem, vals, heap', hwf,
      hall, h => by
      simp only [HExprList.allShapeOf,
        Bool.and_eq_true, beq_iff_eq] at hall
      obtain ⟨heShapeOf, hrestShapeOf⟩ := hall
      cases he : hEval fuel funcs env heap e with
      | none => simp [hEvalList, he] at h
      | some p =>
          obtain ⟨v, heap₁⟩ := p
          cases hr :
              hEvalList fuel funcs env heap₁ rest with
          | none => simp [hEvalList, he, hr] at h
          | some q =>
              obtain ⟨vals', heap₂⟩ := q
              simp only [hEvalList, he, hr] at h
              injection h with h
              injection h with h1 h2
              subst h1
              subst h2
              obtain ⟨hvShape, hwf₁⟩ :=
                hEval_shapeOf env heap e (.ofV elem) v
                  heap₁ hwf heShapeOf he
              obtain ⟨hvals, hlen, hwf₂⟩ :=
                hEvalList_shapeOf env heap₁ rest elem
                  vals' heap₂ hwf₁ hrestShapeOf hr
              refine ⟨?_, by simp [HExprList.count, hlen],
                hwf₂⟩
              intro x hx
              simp only [List.mem_cons] at hx
              cases hx with
              | inl hx => rw [hx]; exact hvShape
              | inr hx => exact hvals x hx
end

theorem take_append_of_le {xs ys : List Int}
    {n : Nat} (h : n ≤ xs.length) :
    (xs ++ ys).take n = xs.take n := by
  induction xs generalizing n with
  | nil =>
      have : n = 0 := by simpa using h
      simp [this]
  | cons x xs ih =>
      cases n with
      | zero => rfl
      | succ n =>
          simp only [List.cons_append, List.take_succ_cons]
          rw [ih (by simpa using h)]

theorem drop_append_of_le {xs ys : List Int}
    {n : Nat} (h : n ≤ xs.length) :
    (xs ++ ys).drop n = xs.drop n ++ ys := by
  induction xs generalizing n with
  | nil =>
      have : n = 0 := by simpa using h
      simp [this]
  | cons x xs ih =>
      cases n with
      | zero => rfl
      | succ n =>
          simp only [List.cons_append, List.drop_succ_cons]
          rw [ih (by simpa using h)]

theorem take_append_length (xs ys : List Int) :
    (xs ++ ys).take xs.length = xs := by
  rw [take_append_of_le (Nat.le_refl _)]
  exact List.take_of_length_le (Nat.le_refl _)

theorem drop_append_length (xs ys : List Int) :
    (xs ++ ys).drop xs.length = ys := by
  rw [drop_append_of_le (Nat.le_refl _)]
  simp

theorem cellOf_append_singleton (vals : List HVal)
    (v : HVal) :
    cellOf (vals ++ [v]) = hSlots v ++ cellOf vals := by
  induction vals with
  | nil => simp [cellOf]
  | cons x vals ih =>
      have hstep : cellOf ((x :: vals) ++ [v]) =
          cellOf (vals ++ [v]) ++ hSlots x := by
        simp only [List.cons_append]
        rw [cellOf_cons]
      rw [hstep, ih, cellOf_cons, List.append_assoc]

/-- Dynamic index into a flattened cell reads
    exactly the indexed element's slots. -/
theorem vecSlice_cellOf {elem : VShape}
    {vals : List HVal}
    (hvals : ∀ v ∈ vals, v.shape = .ofV elem) :
    ∀ i : Nat, i < vals.length →
      ∃ v, vals[i]? = some v ∧
        vecSlice elem.width (cellOf vals) (i : Int) =
          some (hSlots v) := by
  induction vals with
  | nil =>
      intro i hi
      simp at hi
  | cons x vals ih =>
      intro i hi
      have hx : x.shape = .ofV elem :=
        hvals x (by simp)
      have hrest : ∀ v ∈ vals, v.shape = .ofV elem :=
        fun v hv => hvals v (List.mem_cons_of_mem x hv)
      have hxlen : (hSlots x).length = elem.width := by
        rw [hSlots_length, hx]
        rfl
      have hcellLen : (cellOf (x :: vals)).length =
          (vals.length + 1) * elem.width := by
        rw [cellOf_length hvals]
        simp
      cases i with
      | zero =>
          refine ⟨x, rfl, ?_⟩
          unfold vecSlice
          simp only [Int.toNat_natCast]
          rw [if_neg (by omega), if_pos (by
            rw [hcellLen]
            exact Nat.mul_le_mul_right _
              (by omega))]
          · have hdrop :
                (cellOf (x :: vals)).drop
                    ((cellOf (x :: vals)).length -
                      (0 + 1) * elem.width) =
                  hSlots x := by
              rw [hcellLen, cellOf_cons]
              have harith :
                  (vals.length + 1) * elem.width -
                      (0 + 1) * elem.width =
                    (cellOf vals).length := by
                rw [cellOf_length hrest, Nat.add_mul]
                simp
              rw [harith, drop_append_length]
            rw [hdrop]
            simp [List.take_of_length_le, hxlen]
      | succ i =>
          have hi' : i < vals.length := by
            simpa using hi
          obtain ⟨v, hv, hslice⟩ := ih hrest i hi'
          refine ⟨v, by simp [hv], ?_⟩
          have hcond :
              (i + 1) * elem.width ≤
                (cellOf vals).length := by
            rw [cellOf_length hrest]
            exact Nat.mul_le_mul_right _
              (by omega)
          have hslice' :
              ((cellOf vals).drop
                  ((cellOf vals).length -
                    (i + 1) * elem.width)).take
                    elem.width = hSlots v := by
            unfold vecSlice at hslice
            simp only [Int.toNat_natCast] at hslice
            rw [if_neg (by omega), if_pos hcond]
              at hslice
            injection hslice with hslice
          unfold vecSlice
          simp only [Int.toNat_natCast]
          rw [if_neg (by omega), if_pos (by
            rw [hcellLen]
            exact Nat.mul_le_mul_right _
              (by omega))]
          have harith :
              (cellOf (x :: vals)).length -
                  (i + 1 + 1) * elem.width =
                (cellOf vals).length -
                  (i + 1) * elem.width := by
            rw [hcellLen, cellOf_length hrest,
              Nat.add_mul, Nat.add_mul]
            simp
            omega
          have hdropTake :
              ((cellOf (x :: vals)).drop
                  ((cellOf (x :: vals)).length -
                    (i + 1 + 1) * elem.width)).take
                  elem.width =
                ((cellOf vals).drop
                  ((cellOf vals).length -
                    (i + 1) * elem.width)).take
                  elem.width := by
            rw [harith, cellOf_cons,
              drop_append_of_le (by omega),
              take_append_of_le]
            rw [List.length_drop, cellOf_length hrest]
            have hcond' : (i + 1) * elem.width ≤
                vals.length * elem.width := by
              have := hcond
              rwa [cellOf_length hrest] at this
            have : (i + 1) * elem.width =
                i * elem.width + elem.width := by
              rw [Nat.add_mul]
              simp
            omega
          rw [hdropTake, hslice']

/-- Dynamic index update of a flattened cell is
    exactly the updated element list's cell. -/
theorem vecSplice_cellOf {elem : VShape}
    {vals : List HVal}
    (hvals : ∀ v ∈ vals, v.shape = .ofV elem) :
    ∀ (i : Nat) (v : HVal), i < vals.length →
      v.shape = .ofV elem →
      vecSplice elem.width (cellOf vals) (i : Int)
          (hSlots v) =
        some (cellOf (vals.set i v)) := by
  induction vals with
  | nil =>
      intro i v hi _
      simp at hi
  | cons x vals ih =>
      intro i v hi hv
      have hx : x.shape = .ofV elem :=
        hvals x (by simp)
      have hrest : ∀ u ∈ vals, u.shape = .ofV elem :=
        fun u hu => hvals u (List.mem_cons_of_mem x hu)
      have hxlen : (hSlots x).length = elem.width := by
        rw [hSlots_length, hx]
        rfl
      have hcellLen : (cellOf (x :: vals)).length =
          (vals.length + 1) * elem.width := by
        rw [cellOf_length hvals]
        simp
      cases i with
      | zero =>
          unfold vecSplice
          simp only [Int.toNat_natCast]
          rw [if_neg (by omega), if_pos (by
            rw [hcellLen]
            exact Nat.mul_le_mul_right _
              (by omega))]
          · have htake :
                (cellOf (x :: vals)).take
                    ((cellOf (x :: vals)).length -
                      (0 + 1) * elem.width) =
                  cellOf vals := by
              rw [hcellLen, cellOf_cons]
              have harith :
                  (vals.length + 1) * elem.width -
                      (0 + 1) * elem.width =
                    (cellOf vals).length := by
                rw [cellOf_length hrest, Nat.add_mul]
                simp
              rw [harith, take_append_length]
            have hdrop :
                (cellOf (x :: vals)).drop
                    ((cellOf (x :: vals)).length -
                      0 * elem.width) = [] := by
              simp [List.drop_of_length_le]
            rw [htake, hdrop]
            simp [List.set, cellOf_cons]
      | succ i =>
          have hi' : i < vals.length := by
            simpa using hi
          have hsplice := ih hrest i v hi' hv
          have hcond :
              (i + 1) * elem.width ≤
                (cellOf vals).length := by
            rw [cellOf_length hrest]
            exact Nat.mul_le_mul_right _
              (by omega)
          have hsplice' :
              (cellOf vals).take
                    ((cellOf vals).length -
                      (i + 1) * elem.width) ++
                  hSlots v ++
                  (cellOf vals).drop
                    ((cellOf vals).length -
                      i * elem.width) =
                cellOf (vals.set i v) := by
            unfold vecSplice at hsplice
            simp only [Int.toNat_natCast] at hsplice
            rw [if_neg (by omega), if_pos hcond]
              at hsplice
            injection hsplice with hsplice
          unfold vecSplice
          simp only [Int.toNat_natCast]
          rw [if_neg (by omega), if_pos (by
            rw [hcellLen]
            exact Nat.mul_le_mul_right _
              (by omega))]
          have harith1 :
              (cellOf (x :: vals)).length -
                  (i + 1 + 1) * elem.width =
                (cellOf vals).length -
                  (i + 1) * elem.width := by
            rw [hcellLen, cellOf_length hrest,
              Nat.add_mul, Nat.add_mul]
            simp
            omega
          have harith2 :
              (cellOf (x :: vals)).length -
                  (i + 1) * elem.width =
                (cellOf vals).length -
                  i * elem.width := by
            rw [hcellLen, cellOf_length hrest,
              Nat.add_mul, Nat.add_mul]
            simp
            omega
          have htake :
              (cellOf (x :: vals)).take
                  ((cellOf (x :: vals)).length -
                    (i + 1 + 1) * elem.width) =
                (cellOf vals).take
                  ((cellOf vals).length -
                    (i + 1) * elem.width) := by
            rw [harith1, cellOf_cons,
              take_append_of_le (by omega)]
          have hdrop :
              (cellOf (x :: vals)).drop
                  ((cellOf (x :: vals)).length -
                    (i + 1) * elem.width) =
                (cellOf vals).drop
                    ((cellOf vals).length -
                      i * elem.width) ++
                  hSlots x := by
            rw [harith2, cellOf_cons,
              drop_append_of_le (by omega)]
          rw [htake, hdrop, ← List.append_assoc,
            hsplice']
          simp [List.set, cellOf_cons]

/- Evaluation only appends to the heap. -/
mutual
theorem hEval_extends {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (VShape × List HVal))
      (a : HExpr) (v : HVal)
      (heap' : List (VShape × List HVal)),
      hEval fuel funcs env heap a = some (v, heap') →
      ∃ extra, heap' = heap ++ extra
  | env, heap, .ofV a, v, heap', h => by
      cases hv : vEval fuel funcs env a with
      | none => simp [hEval, hv] at h
      | some w =>
          simp only [hEval, hv, Option.map_some] at h
          injection h with h
          injection h with _ h2
          exact ⟨[], by rw [← h2]; simp⟩
  | env, heap, .vecLit elem elems, v, heap', h => by
      cases hl : hEvalList fuel funcs env heap elems with
      | none => simp [hEval, hl] at h
      | some p =>
          obtain ⟨vals, heap''⟩ := p
          simp only [hEval, hl] at h
          injection h with h
          injection h with _ h2
          obtain ⟨extra, hextra⟩ :=
            hEvalList_extends env heap elems vals
              heap'' hl
          exact ⟨extra ++ [(elem, vals)], by
            rw [← h2, hextra, List.append_assoc]⟩
  | env, heap, .vecPush a e, v, heap', h => by
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases he : hEval fuel funcs env heap₁ e with
              | none => simp [hEval, ha, he] at h
              | some q =>
                  obtain ⟨ve, heap₂⟩ := q
                  cases ve with
                  | vec _ _ => simp [hEval, ha, he] at h
                  | ofV w =>
                      cases hcell : heap₂[addr]? with
                      | none =>
                          simp [hEval, ha, he, hcell] at h
                      | some cell =>
                          obtain ⟨elem₀, vals⟩ := cell
                          by_cases helem : elem₀ = elem
                          · simp only [hEval, ha, he,
                              hcell, if_pos helem] at h
                            injection h with h
                            injection h with _ h2
                            obtain ⟨extra₁, hextra₁⟩ :=
                              hEval_extends env heap a
                                (.vec elem addr) heap₁ ha
                            obtain ⟨extra₂, hextra₂⟩ :=
                              hEval_extends env heap₁ e
                                (.ofV w) heap₂ he
                            exact ⟨extra₁ ++ extra₂ ++
                              [(elem, vals ++ [.ofV w])],
                              by simp [← h2, hextra₂,
                                hextra₁,
                                List.append_assoc]⟩
                          · simp [hEval, ha, he, hcell,
                              helem] at h
  | env, heap, .vecGet a i, v, heap', h => by
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases hi : hEval fuel funcs env heap₁ i with
              | none => simp [hEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [hEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [hEval, ha, hi] at h
                      | inr _ _ =>
                          simp [hEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [hEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [hEval, ha, hi]
                                    at h
                              | int idx =>
                                  by_cases hidx :
                                      0 ≤ idx
                                  · cases hcell :
                                        heap₂[addr]? with
                                    | none =>
                                        simp [hEval, ha, hi,
                                          hidx, hcell] at h
                                    | some cell =>
                                        obtain ⟨elem₀,
                                          vals⟩ := cell
                                        by_cases helem :
                                            elem₀ = elem
                                        · cases hget :
                                              vals[idx.toNat]?
                                              with
                                          | none =>
                                              simp [hEval, ha,
                                                hi, hidx,
                                                hcell, helem,
                                                hget] at h
                                          | some v₀ =>
                                              simp only
                                                [hEval, ha, hi,
                                                  if_pos hidx,
                                                  hcell,
                                                  if_pos helem,
                                                  hget] at h
                                              injection h
                                                with h
                                              injection h
                                                with _ h2
                                              obtain
                                                ⟨extra₁,
                                                  hextra₁⟩ :=
                                                hEval_extends
                                                  env heap a
                                                  (.vec elem
                                                    addr)
                                                  heap₁ ha
                                              obtain
                                                ⟨extra₂,
                                                  hextra₂⟩ :=
                                                hEval_extends
                                                  env heap₁ i
                                                  (.ofV
                                                    (.ofD
                                                      (.ofN
                                                        (.int
                                                          idx))))
                                                  heap₂ hi
                                              exact
                                                ⟨extra₁ ++
                                                  extra₂, by
                                                  rw [← h2,
                                                    hextra₂,
                                                    hextra₁,
                                                    List.append_assoc]⟩
                                        · simp [hEval, ha,
                                            hi, hidx, hcell,
                                            helem] at h
                                  · simp [hEval, ha, hi,
                                      hidx] at h
  | env, heap, .vecSet a i e, v, heap', h => by
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases hi : hEval fuel funcs env heap₁ i with
              | none => simp [hEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [hEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [hEval, ha, hi] at h
                      | inr _ _ =>
                          simp [hEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [hEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [hEval, ha, hi]
                                    at h
                              | int idx =>
                                  cases he :
                                      hEval fuel funcs
                                        env heap₂ e with
                                  | none =>
                                      simp [hEval, ha, hi,
                                        he] at h
                                  | some r =>
                                      obtain ⟨ve, heap₃⟩ :=
                                        r
                                      cases ve with
                                      | vec _ _ =>
                                          simp [hEval, ha,
                                            hi, he] at h
                                      | ofV w =>
                                          by_cases hidx :
                                              0 ≤ idx
                                          · cases hcell :
                                                heap₃[addr]?
                                                with
                                            | none =>
                                                simp [hEval,
                                                  ha, hi, he,
                                                  hidx, hcell]
                                                  at h
                                            | some cell =>
                                                obtain ⟨elem₀,
                                                  vals⟩ :=
                                                  cell
                                                by_cases hcond :
                                                    elem₀ =
                                                      elem ∧
                                                    idx.toNat <
                                                      vals.length
                                                · simp only
                                                    [hEval, ha,
                                                      hi, he,
                                                      if_pos
                                                        hidx,
                                                      hcell,
                                                      if_pos
                                                        hcond]
                                                    at h
                                                  injection h
                                                    with h
                                                  injection h
                                                    with _ h2
                                                  obtain
                                                    ⟨extra₁,
                                                      hextra₁⟩ :=
                                                    hEval_extends
                                                      env heap
                                                      a
                                                      (.vec
                                                        elem
                                                        addr)
                                                      heap₁ ha
                                                  obtain
                                                    ⟨extra₂,
                                                      hextra₂⟩ :=
                                                    hEval_extends
                                                      env heap₁
                                                      i
                                                      (.ofV
                                                        (.ofD
                                                          (.ofN
                                                            (.int
                                                              idx))))
                                                      heap₂ hi
                                                  obtain
                                                    ⟨extra₃,
                                                      hextra₃⟩ :=
                                                    hEval_extends
                                                      env heap₂
                                                      e
                                                      (.ofV w)
                                                      heap₃ he
                                                  exact
                                                    ⟨extra₁ ++
                                                      extra₂ ++
                                                      extra₃ ++
                                                      [(elem,
                                                        vals.set
                                                          idx.toNat
                                                          (.ofV
                                                            w))],
                                                      by
                                                      rw [← h2,
                                                        hextra₃,
                                                        hextra₂,
                                                        hextra₁]
                                                      simp
                                                        [List.append_assoc]⟩
                                                · simp [hEval,
                                                    ha, hi, he,
                                                    if_pos hidx,
                                                    hcell,
                                                    if_neg hcond]
                                                    at h
                                          · simp [hEval, ha,
                                              hi, he, hidx]
                                              at h
  | env, heap, .vecLen a, v, heap', h => by
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases hcell : heap₁[addr]? with
              | none => simp [hEval, ha, hcell] at h
              | some cell =>
                  obtain ⟨elem₀, vals⟩ := cell
                  simp only [hEval, ha, hcell] at h
                  injection h with h
                  injection h with _ h2
                  obtain ⟨extra, hextra⟩ :=
                    hEval_extends env heap a
                      (.vec elem addr) heap₁ ha
                  exact ⟨extra, by rw [← h2, hextra]⟩
theorem hEvalList_extends {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (VShape × List HVal))
      (elems : HExprList) (vals : List HVal)
      (heap' : List (VShape × List HVal)),
      hEvalList fuel funcs env heap elems =
        some (vals, heap') →
      ∃ extra, heap' = heap ++ extra
  | env, heap, .nil, vals, heap', h => by
      simp only [hEvalList] at h
      injection h with h
      injection h with _ h2
      exact ⟨[], by rw [← h2]; simp⟩
  | env, heap, .cons e rest, vals, heap', h => by
      cases he : hEval fuel funcs env heap e with
      | none => simp [hEvalList, he] at h
      | some p =>
          obtain ⟨v, heap₁⟩ := p
          cases hr :
              hEvalList fuel funcs env heap₁ rest with
          | none => simp [hEvalList, he, hr] at h
          | some q =>
              obtain ⟨vals', heap₂⟩ := q
              simp only [hEvalList, he, hr] at h
              injection h with h
              injection h with _ h2
              obtain ⟨extra₁, hextra₁⟩ :=
                hEval_extends env heap e v heap₁ he
              obtain ⟨extra₂, hextra₂⟩ :=
                hEvalList_extends env heap₁ rest vals'
                  heap₂ hr
              exact ⟨extra₁ ++ extra₂, by
                rw [← h2, hextra₂, hextra₁,
                  List.append_assoc]⟩
end

/- Heap preservation: a well-shaped compiled
    heap-layer expression, placed anywhere over a
    well-formed related heap, steps to just past
    itself with exactly the source value's slots
    pushed, frames restored, and a related
    well-formed heap. -/
mutual
theorem compileH_preserves {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (VShape × List HVal))
      (machineHeap : List (List Int)) (a : HExpr)
      (v : HVal) (heap' : List (VShape × List HVal)),
      HeapWF heap → HeapRel heap machineHeap →
      a.shapeOf = some v.shape →
      hEval fuel funcs env heap a = some (v, heap') →
      ∀ (code : List HInstr) (pc : Nat)
        (stack : List Int) (frames : List HFrame),
        SegH code pc (compileH a) →
        ∃ machineHeap',
          HSteps
            ((compileFuncs funcs).map
              (List.map CInstr.toH))
            ⟨code, pc, env, stack, frames,
              machineHeap⟩
            ⟨code, pc + (compileH a).length, env,
              hSlots v ++ stack, frames,
              machineHeap'⟩ ∧
          HeapRel heap' machineHeap' ∧ HeapWF heap'
  | env, heap, machineHeap, .ofV a, v, heap', hwf,
      hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := hEval_shapeOf env heap
        (.ofV a) v.shape v heap' hwf hs h
      cases hv : vEval fuel funcs env a with
      | none => simp [hEval, hv] at h
      | some w =>
          simp only [hEval, hv, Option.map_some] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          have hsa : a.shapeOf = some w.shape := by
            cases h' : a.shapeOf with
            | none => simp [HExpr.shapeOf, h'] at hs
            | some t =>
                simp only [HExpr.shapeOf, h',
                  Option.map_some, HVal.shape,
                  Option.some.injEq,
                  HShape.ofV.injEq] at hs
                rw [hs]
          refine ⟨machineHeap, ?_, hrel, hwf'⟩
          have hsteps := hSteps_compileV_segment hsa
            hv code pc stack frames machineHeap hseg
          simpa [compileH, hSlots] using hsteps
  | env, heap, machineHeap, .vecLit elem elems, v,
      heap', hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := hEval_shapeOf env heap
        (.vecLit elem elems) v.shape v heap' hwf hs h
      cases hl : hEvalList fuel funcs env heap elems with
      | none => simp [hEval, hl] at h
      | some p =>
          obtain ⟨vals, heap''⟩ := p
          simp only [hEval, hl] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          by_cases hall : elems.allShapeOf elem
          · have hsegList := SegH.append_left _ hseg
            have hsegAlloc := SegH.append_right _ hseg
            obtain ⟨machineHeap'', hsteps, hrel'',
              -, hvals, hlen⟩ :=
              compileHList_preserves env heap
                machineHeap elems elem vals heap'' hwf
                hrel hall hl code pc stack frames
                hsegList
            have hcellLen : (cellOf vals).length =
                elems.count * elem.width := by
              rw [cellOf_length hvals, hlen]
            have halloc : hStep
                ((compileFuncs funcs).map
                  (List.map CInstr.toH))
                ⟨code, pc + (compileHList elems).length,
                  env, cellOf vals ++ stack, frames,
                  machineHeap''⟩ =
                some ⟨code,
                  pc + (compileHList elems).length + 1,
                  env, (heap''.length : Int) :: stack,
                  frames,
                  machineHeap'' ++
                    [(vals.length : Int) ::
                      cellOf vals]⟩ := by
              have hlenEq : machineHeap''.length =
                  heap''.length := hrel''.length
              simp [hStep, hsegAlloc.head, hcellLen,
                hlenEq, hlen, take_append_length,
                drop_append_length]
            refine ⟨machineHeap'' ++
              [(vals.length : Int) :: cellOf vals],
              ?_, hrel''.append elem vals, hwf'⟩
            have hsteps' := HSteps.trans hsteps
              (HSteps.one halloc)
            have hpc : pc + (compileHList elems).length
                  + 1 =
                pc + (compileH
                  (.vecLit elem elems)).length := by
              simp [compileH, List.length_append]
              omega
            rw [hpc] at hsteps'
            simpa [hSlots] using hsteps'
          · have hfalse : elems.allShapeOf elem =
                false := Bool.not_eq_true _ |>.mp hall
            simp [HExpr.shapeOf, hfalse] at hs
  | env, heap, machineHeap, .vecPush a e, v, heap',
      hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := hEval_shapeOf env heap
        (.vecPush a e) v.shape v heap' hwf hs h
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases he : hEval fuel funcs env heap₁ e with
              | none => simp [hEval, ha, he] at h
              | some q =>
                  obtain ⟨ve, heap₂⟩ := q
                  cases ve with
                  | vec _ _ => simp [hEval, ha, he] at h
                  | ofV w =>
                      cases hcell : heap₂[addr]? with
                      | none =>
                          simp [hEval, ha, he, hcell] at h
                      | some cell =>
                          obtain ⟨elem₀, vals⟩ := cell
                          by_cases helem : elem₀ = elem
                          · simp only [hEval, ha, he,
                              hcell, if_pos helem] at h
                            injection h with h
                            injection h with h1 h2
                            subst h1
                            subst h2
                            obtain rfl : elem = elem₀ :=
                              helem.symm
                            cases hsa : a.shapeOf with
                            | none =>
                                simp [HExpr.shapeOf, hsa]
                                  at hs
                            | some sa =>
                                cases sa with
                                | ofV t =>
                                    simp [HExpr.shapeOf,
                                      hsa] at hs
                                | vec elem₁ =>
                                    obtain ⟨haShape,
                                      hwf₁⟩ :=
                                      hEval_shapeOf env
                                        heap a
                                        (.vec elem₁)
                                        (.vec elem addr)
                                        heap₁ hwf hsa ha
                                    simp only [HVal.shape,
                                      HShape.vec.injEq]
                                      at haShape
                                    subst haShape
                                    cases hse :
                                        e.shapeOf with
                                    | none =>
                                        simp [HExpr.shapeOf,
                                          hsa, hse] at hs
                                    | some se =>
                                        cases se with
                                        | vec _ =>
                                            simp
                                              [HExpr.shapeOf,
                                                hsa, hse]
                                              at hs
                                        | ofV t =>
                                            by_cases ht :
                                                t = elem
                                            · subst t
                                              obtain
                                                ⟨heShape,
                                                  hwf₂⟩ :=
                                                hEval_shapeOf
                                                  env heap₁ e
                                                  (.ofV elem)
                                                  (.ofV w)
                                                  heap₂ hwf₁
                                                  hse he
                                              have hwlen :
                                                  (vSlots
                                                    w).length =
                                                    elem.width := by
                                                have :=
                                                  vSlots_length
                                                    w
                                                rw [HShape.ofV.inj
                                                  heShape]
                                                  at this
                                                exact this
                                              have hwidth :
                                                  a.elemWidthOf =
                                                    elem.width := by
                                                simp
                                                  [HExpr.elemWidthOf,
                                                    hsa]
                                              have hsegA :=
                                                SegH.append_left
                                                  _ hseg
                                              have hsegRest :=
                                                SegH.append_right
                                                  _ hseg
                                              have hsegE :=
                                                SegH.append_left
                                                  _ hsegRest
                                              have hsegPush :=
                                                SegH.append_right
                                                  _ hsegRest
                                              simp only
                                                [List.length_cons,
                                                  List.length_nil,
                                                  hwidth]
                                                at hsegPush
                                              obtain
                                                ⟨machineHeap₁,
                                                  hstepsA,
                                                  hrel₁, -⟩ :=
                                                compileH_preserves
                                                  env heap
                                                  machineHeap
                                                  a
                                                  (.vec elem
                                                    addr)
                                                  heap₁ hwf
                                                  hrel hsa ha
                                                  code pc
                                                  stack frames
                                                  hsegA
                                              obtain
                                                ⟨machineHeap₂,
                                                  hstepsE,
                                                  hrel₂, -⟩ :=
                                                compileH_preserves
                                                  env heap₁
                                                  machineHeap₁
                                                  e (.ofV w)
                                                  heap₂ hwf₁
                                                  hrel₁
                                                  (by rw [hse,
                                                    ← heShape])
                                                  he
                                                  code
                                                  (pc +
                                                    (compileH
                                                      a).length)
                                                  ((addr :
                                                    Int) ::
                                                    stack)
                                                  frames
                                                  hsegE
                                              have hcellM :
                                                  machineHeap₂[addr]? =
                                                    some
                                                      ((vals.length :
                                                        Int) ::
                                                        cellOf
                                                          vals) :=
                                                hrel₂.getElem?
                                                  hcell
                                              have hpush :
                                                  hStep
                                                    ((compileFuncs
                                                      funcs).map
                                                      (List.map
                                                        CInstr.toH))
                                                    ⟨code,
                                                      pc +
                                                        (compileH
                                                          a).length +
                                                        (compileH
                                                          e).length,
                                                      env,
                                                      vSlots w ++
                                                        (addr :
                                                          Int) ::
                                                          stack,
                                                      frames,
                                                      machineHeap₂⟩ =
                                                    some ⟨code,
                                                      pc +
                                                        (compileH
                                                          a).length +
                                                        (compileH
                                                          e).length +
                                                        1,
                                                      env,
                                                      (heap₂.length :
                                                        Int) ::
                                                        stack,
                                                      frames,
                                                      machineHeap₂ ++
                                                        [((vals ++
                                                          [HVal.ofV
                                                            w]).length :
                                                          Int) ::
                                                          cellOf
                                                            (vals ++
                                                              [HVal.ofV
                                                                w])]⟩ := by
                                                have hlenEq :
                                                    machineHeap₂.length =
                                                      heap₂.length :=
                                                  hrel₂.length
                                                simp [hStep,
                                                  hsegPush.head,
                                                  hwlen, hcellM,
                                                  hlenEq,
                                                  take_append_length,
                                                  drop_append_length,
                                                  cellOf_append_singleton,
                                                  hSlots]
                                              refine
                                                ⟨machineHeap₂ ++
                                                  [((vals ++
                                                    [HVal.ofV
                                                      w]).length :
                                                    Int) ::
                                                    cellOf
                                                      (vals ++
                                                        [HVal.ofV
                                                          w])],
                                                  ?_,
                                                  hrel₂.append
                                                    elem
                                                    (vals ++
                                                      [HVal.ofV
                                                        w]),
                                                  hwf'⟩
                                              have hsteps :=
                                                HSteps.trans
                                                  hstepsA
                                                  (HSteps.trans
                                                    hstepsE
                                                    (HSteps.one
                                                      hpush))
                                              have hpc :
                                                  pc +
                                                      (compileH
                                                        a).length +
                                                      (compileH
                                                        e).length +
                                                      1 =
                                                    pc +
                                                      (compileH
                                                        (.vecPush
                                                          a
                                                          e)).length := by
                                                simp [compileH,
                                                  List.length_append]
                                                omega
                                              rw [hpc] at hsteps
                                              simpa [hSlots]
                                                using hsteps
                                            · simp
                                                [HExpr.shapeOf,
                                                  hsa, hse, ht]
                                                at hs
                          · simp [hEval, ha, he, hcell,
                              helem] at h
  | env, heap, machineHeap, .vecGet a i, v, heap',
      hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := hEval_shapeOf env heap
        (.vecGet a i) v.shape v heap' hwf hs h
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases hi : hEval fuel funcs env heap₁ i with
              | none => simp [hEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [hEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [hEval, ha, hi] at h
                      | inr _ _ =>
                          simp [hEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [hEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [hEval, ha, hi]
                                    at h
                              | int idx =>
                                  by_cases hidx :
                                      0 ≤ idx
                                  · cases hcell :
                                        heap₂[addr]? with
                                    | none =>
                                        simp [hEval, ha, hi,
                                          hidx, hcell] at h
                                    | some cell =>
                                        obtain ⟨elem₀,
                                          vals⟩ := cell
                                        by_cases helem :
                                            elem₀ = elem
                                        · cases hget :
                                              vals[idx.toNat]?
                                              with
                                          | none =>
                                              simp [hEval, ha,
                                                hi, hidx,
                                                hcell, helem,
                                                hget] at h
                                          | some v₀ =>
                                              simp only
                                                [hEval, ha, hi,
                                                  if_pos hidx,
                                                  hcell,
                                                  if_pos helem,
                                                  hget] at h
                                              injection h
                                                with h
                                              injection h
                                                with h1 h2
                                              subst h1
                                              subst h2
                                              obtain rfl :
                                                  elem = elem₀ :=
                                                helem.symm
                                              cases hsa :
                                                  a.shapeOf with
                                              | none =>
                                                  simp
                                                    [HExpr.shapeOf,
                                                      hsa] at hs
                                              | some sa =>
                                                  cases sa with
                                                  | ofV t =>
                                                      simp
                                                        [HExpr.shapeOf,
                                                          hsa]
                                                        at hs
                                                  | vec elem₁ =>
                                                      obtain
                                                        ⟨haShape,
                                                          hwf₁⟩ :=
                                                        hEval_shapeOf
                                                          env heap
                                                          a
                                                          (.vec
                                                            elem₁)
                                                          (.vec
                                                            elem
                                                            addr)
                                                          heap₁
                                                          hwf hsa
                                                          ha
                                                      simp only
                                                        [HVal.shape,
                                                          HShape.vec.injEq]
                                                        at haShape
                                                      subst
                                                        haShape
                                                      cases hsi :
                                                          i.shapeOf
                                                          with
                                                      | none =>
                                                          simp
                                                            [HExpr.shapeOf,
                                                              hsa,
                                                              hsi]
                                                            at hs
                                                      | some si =>
                                                          obtain
                                                            ⟨hiShape,
                                                              hwf₂⟩ :=
                                                            hEval_shapeOf
                                                              env
                                                              heap₁
                                                              i si
                                                              (.ofV
                                                                (.ofD
                                                                  (.ofN
                                                                    (.int
                                                                      idx))))
                                                              heap₂
                                                              hwf₁
                                                              hsi hi
                                                          have
                                                            hwidth :
                                                            a.elemWidthOf =
                                                              elem.width := by
                                                            simp
                                                              [HExpr.elemWidthOf,
                                                                hsa]
                                                          have
                                                            hsegA :=
                                                            SegH.append_left
                                                              _ hseg
                                                          have
                                                            hsegRest :=
                                                            SegH.append_right
                                                              _ hseg
                                                          have
                                                            hsegI :=
                                                            SegH.append_left
                                                              _ hsegRest
                                                          have
                                                            hsegGet :=
                                                            SegH.append_right
                                                              _ hsegRest
                                                          simp only
                                                            [List.length_cons,
                                                              List.length_nil,
                                                              hwidth]
                                                            at hsegGet
                                                          obtain
                                                            ⟨machineHeap₁,
                                                              hstepsA,
                                                              hrel₁,
                                                              -⟩ :=
                                                            compileH_preserves
                                                              env heap
                                                              machineHeap
                                                              a
                                                              (.vec
                                                                elem
                                                                addr)
                                                              heap₁
                                                              hwf hrel
                                                              hsa ha
                                                              code pc
                                                              stack
                                                              frames
                                                              hsegA
                                                          obtain
                                                            ⟨machineHeap₂,
                                                              hstepsI,
                                                              hrel₂,
                                                              -⟩ :=
                                                            compileH_preserves
                                                              env heap₁
                                                              machineHeap₁
                                                              i
                                                              (.ofV
                                                                (.ofD
                                                                  (.ofN
                                                                    (.int
                                                                      idx))))
                                                              heap₂
                                                              hwf₁
                                                              hrel₁
                                                              (by rw
                                                                [hsi,
                                                                  ← hiShape])
                                                              hi
                                                              code
                                                              (pc +
                                                                (compileH
                                                                  a).length)
                                                              ((addr :
                                                                Int) ::
                                                                stack)
                                                              frames
                                                              hsegI
                                                          have
                                                            hcellM :
                                                            machineHeap₂[addr]? =
                                                              some
                                                                ((vals.length :
                                                                  Int) ::
                                                                  cellOf
                                                                    vals) :=
                                                            hrel₂.getElem?
                                                              hcell
                                                          have
                                                            hvals :
                                                            ∀ x ∈
                                                              vals,
                                                              x.shape =
                                                                .ofV
                                                                  elem :=
                                                            fun x hx =>
                                                              hwf₂
                                                                (elem,
                                                                  vals)
                                                                (List.mem_of_getElem?
                                                                  hcell)
                                                                x hx
                                                          have
                                                            hlt :
                                                            idx.toNat <
                                                              vals.length := by
                                                            obtain
                                                              ⟨hlt,
                                                                -⟩ :=
                                                              List.getElem?_eq_some_iff.mp
                                                                hget
                                                            exact hlt
                                                          obtain
                                                            ⟨v₁, hv₁,
                                                              hslice⟩ :=
                                                            vecSlice_cellOf
                                                              hvals
                                                              idx.toNat
                                                              hlt
                                                          rw [hget]
                                                            at hv₁
                                                          injection
                                                            hv₁ with
                                                            hv₁
                                                          subst hv₁
                                                          rw
                                                            [Int.toNat_of_nonneg
                                                              hidx]
                                                            at hslice
                                                          have hgetStep :
                                                              hStep
                                                                ((compileFuncs
                                                                  funcs).map
                                                                  (List.map
                                                                    CInstr.toH))
                                                                ⟨code,
                                                                  pc +
                                                                    (compileH
                                                                      a).length +
                                                                    (compileH
                                                                      i).length,
                                                                  env,
                                                                  idx ::
                                                                    (addr :
                                                                      Int) ::
                                                                    stack,
                                                                  frames,
                                                                  machineHeap₂⟩ =
                                                                some
                                                                  ⟨code,
                                                                    pc +
                                                                      (compileH
                                                                        a).length +
                                                                      (compileH
                                                                        i).length +
                                                                      1,
                                                                    env,
                                                                    hSlots
                                                                      v₀ ++
                                                                      stack,
                                                                    frames,
                                                                    machineHeap₂⟩ := by
                                                            simp [hStep,
                                                              hsegGet.head,
                                                              hcellM,
                                                              hslice,
                                                              hidx]
                                                          refine
                                                            ⟨machineHeap₂,
                                                              ?_,
                                                              hrel₂,
                                                              hwf'⟩
                                                          have
                                                            hsteps :=
                                                            HSteps.trans
                                                              hstepsA
                                                              (HSteps.trans
                                                                hstepsI
                                                                (HSteps.one
                                                                  hgetStep))
                                                          have hpc :
                                                              pc +
                                                                  (compileH
                                                                    a).length +
                                                                  (compileH
                                                                    i).length +
                                                                  1 =
                                                                pc +
                                                                  (compileH
                                                                    (.vecGet
                                                                      a
                                                                      i)).length := by
                                                            simp
                                                              [compileH,
                                                                List.length_append]
                                                            omega
                                                          rw [hpc]
                                                            at hsteps
                                                          simpa
                                                            [hSlots,
                                                              vSlots,
                                                              dSlots,
                                                              nSlots]
                                                            using
                                                            hsteps
                                        · simp [hEval, ha,
                                            hi, hidx, hcell,
                                            helem] at h
                                  · simp [hEval, ha, hi,
                                      hidx] at h
  | env, heap, machineHeap, .vecSet a i e, v, heap',
      hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := hEval_shapeOf env heap
        (.vecSet a i e) v.shape v heap' hwf hs h
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases hi : hEval fuel funcs env heap₁ i with
              | none => simp [hEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [hEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [hEval, ha, hi] at h
                      | inr _ _ =>
                          simp [hEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [hEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [hEval, ha, hi]
                                    at h
                              | int idx =>
                                  cases he :
                                      hEval fuel funcs
                                        env heap₂ e with
                                  | none =>
                                      simp [hEval, ha, hi,
                                        he] at h
                                  | some r =>
                                      obtain ⟨ve, heap₃⟩ :=
                                        r
                                      cases ve with
                                      | vec _ _ =>
                                          simp [hEval, ha,
                                            hi, he] at h
                                      | ofV w =>
                                          by_cases hidx :
                                              0 ≤ idx
                                          · cases hcell :
                                                heap₃[addr]?
                                                with
                                            | none =>
                                                simp [hEval,
                                                  ha, hi, he,
                                                  hidx, hcell]
                                                  at h
                                            | some cell =>
                                                obtain ⟨elem₀,
                                                  vals⟩ :=
                                                  cell
                                                by_cases hcond :
                                                    elem₀ =
                                                      elem ∧
                                                    idx.toNat <
                                                      vals.length
                                                · simp only
                                                    [hEval, ha,
                                                      hi, he,
                                                      if_pos
                                                        hidx,
                                                      hcell,
                                                      if_pos
                                                        hcond]
                                                    at h
                                                  injection h
                                                    with h
                                                  injection h
                                                    with h1 h2
                                                  subst h1
                                                  subst h2
                                                  obtain
                                                    ⟨helem,
                                                      hlt⟩ :=
                                                    hcond
                                                  obtain rfl :
                                                      elem =
                                                        elem₀ :=
                                                    helem.symm
                                                  cases hsa :
                                                      a.shapeOf
                                                      with
                                                  | none =>
                                                      simp
                                                        [HExpr.shapeOf,
                                                          hsa]
                                                        at hs
                                                  | some sa =>
                                                      cases sa
                                                        with
                                                      | ofV t =>
                                                          simp
                                                            [HExpr.shapeOf,
                                                              hsa]
                                                            at hs
                                                      | vec
                                                          elem₁ =>
                                                          obtain
                                                            ⟨haShape,
                                                              hwf₁⟩ :=
                                                            hEval_shapeOf
                                                              env
                                                              heap a
                                                              (.vec
                                                                elem₁)
                                                              (.vec
                                                                elem
                                                                addr)
                                                              heap₁
                                                              hwf
                                                              hsa ha
                                                          simp only
                                                            [HVal.shape,
                                                              HShape.vec.injEq]
                                                            at haShape
                                                          subst
                                                            haShape
                                                          cases hsi :
                                                              i.shapeOf
                                                              with
                                                          | none =>
                                                              simp
                                                                [HExpr.shapeOf,
                                                                  hsa,
                                                                  hsi]
                                                                at hs
                                                          | some
                                                              si =>
                                                              obtain
                                                                ⟨hiShape,
                                                                  hwf₂⟩ :=
                                                                hEval_shapeOf
                                                                  env
                                                                  heap₁
                                                                  i si
                                                                  (.ofV
                                                                    (.ofD
                                                                      (.ofN
                                                                        (.int
                                                                          idx))))
                                                                  heap₂
                                                                  hwf₁
                                                                  hsi
                                                                  hi
                                                              cases
                                                                hse :
                                                                e.shapeOf
                                                                with
                                                              | none =>
                                                                  simp
                                                                    [HExpr.shapeOf,
                                                                      hsa,
                                                                      hsi,
                                                                      hse]
                                                                    at hs
                                                              | some
                                                                  se =>
                                                                  cases
                                                                    se
                                                                    with
                                                                  | vec
                                                                      _ =>
                                                                      simp
                                                                        [HExpr.shapeOf,
                                                                          hsa,
                                                                          hsi,
                                                                          hse]
                                                                        at hs
                                                                  | ofV
                                                                      t =>
                                                                      by_cases
                                                                        ht :
                                                                        t =
                                                                          elem
                                                                      · rw
                                                                          [ht]
                                                                          at hse
                                                                        obtain
                                                                          ⟨heShape,
                                                                            hwf₃⟩ :=
                                                                          hEval_shapeOf
                                                                            env
                                                                            heap₂
                                                                            e
                                                                            (.ofV
                                                                              elem)
                                                                            (.ofV
                                                                              w)
                                                                            heap₃
                                                                            hwf₂
                                                                            hse
                                                                            he
                                                                        have
                                                                          hwlen :
                                                                          (vSlots
                                                                            w).length =
                                                                            elem.width := by
                                                                          have :=
                                                                            vSlots_length
                                                                              w
                                                                          rw
                                                                            [HShape.ofV.inj
                                                                              heShape]
                                                                            at this
                                                                          exact
                                                                            this
                                                                        have
                                                                          hwidth :
                                                                          a.elemWidthOf =
                                                                            elem.width := by
                                                                          simp
                                                                            [HExpr.elemWidthOf,
                                                                              hsa]
                                                                        have
                                                                          hsegA :=
                                                                          SegH.append_left
                                                                            _ hseg
                                                                        have
                                                                          hsegRest :=
                                                                          SegH.append_right
                                                                            _ hseg
                                                                        have
                                                                          hsegI :=
                                                                          SegH.append_left
                                                                            _ hsegRest
                                                                        have
                                                                          hsegRest2 :=
                                                                          SegH.append_right
                                                                            _ hsegRest
                                                                        have
                                                                          hsegE :=
                                                                          SegH.append_left
                                                                            _ hsegRest2
                                                                        have
                                                                          hsegSet :=
                                                                          SegH.append_right
                                                                            _ hsegRest2
                                                                        simp only
                                                                          [List.length_cons,
                                                                            List.length_nil,
                                                                            hwidth]
                                                                          at hsegSet
                                                                        obtain
                                                                          ⟨machineHeap₁,
                                                                            hstepsA,
                                                                            hrel₁,
                                                                            -⟩ :=
                                                                          compileH_preserves
                                                                            env
                                                                            heap
                                                                            machineHeap
                                                                            a
                                                                            (.vec
                                                                              elem
                                                                              addr)
                                                                            heap₁
                                                                            hwf
                                                                            hrel
                                                                            hsa
                                                                            ha
                                                                            code
                                                                            pc
                                                                            stack
                                                                            frames
                                                                            hsegA
                                                                        obtain
                                                                          ⟨machineHeap₂,
                                                                            hstepsI,
                                                                            hrel₂,
                                                                            -⟩ :=
                                                                          compileH_preserves
                                                                            env
                                                                            heap₁
                                                                            machineHeap₁
                                                                            i
                                                                            (.ofV
                                                                              (.ofD
                                                                                (.ofN
                                                                                  (.int
                                                                                    idx))))
                                                                            heap₂
                                                                            hwf₁
                                                                            hrel₁
                                                                            (by rw
                                                                              [hsi,
                                                                                ← hiShape])
                                                                            hi
                                                                            code
                                                                            (pc +
                                                                              (compileH
                                                                                a).length)
                                                                            ((addr :
                                                                              Int) ::
                                                                              stack)
                                                                            frames
                                                                            hsegI
                                                                        obtain
                                                                          ⟨machineHeap₃,
                                                                            hstepsE,
                                                                            hrel₃,
                                                                            -⟩ :=
                                                                          compileH_preserves
                                                                            env
                                                                            heap₂
                                                                            machineHeap₂
                                                                            e
                                                                            (.ofV
                                                                              w)
                                                                            heap₃
                                                                            hwf₂
                                                                            hrel₂
                                                                            (by rw
                                                                              [hse,
                                                                                ← heShape])
                                                                            he
                                                                            code
                                                                            (pc +
                                                                              (compileH
                                                                                a).length +
                                                                              (compileH
                                                                                i).length)
                                                                            (idx ::
                                                                              (addr :
                                                                                Int) ::
                                                                              stack)
                                                                            frames
                                                                            hsegE
                                                                        have
                                                                          hcellM :
                                                                          machineHeap₃[addr]? =
                                                                            some
                                                                              ((vals.length :
                                                                                Int) ::
                                                                                cellOf
                                                                                  vals) :=
                                                                          hrel₃.getElem?
                                                                            hcell
                                                                        have
                                                                          hvals :
                                                                          ∀ x ∈
                                                                            vals,
                                                                            x.shape =
                                                                              .ofV
                                                                                elem :=
                                                                          fun
                                                                            x
                                                                            hx =>
                                                                            hwf₃
                                                                              (elem,
                                                                                vals)
                                                                              (List.mem_of_getElem?
                                                                                hcell)
                                                                              x
                                                                              hx
                                                                        have
                                                                          hsplice :=
                                                                          vecSplice_cellOf
                                                                            hvals
                                                                            idx.toNat
                                                                            (.ofV
                                                                              w)
                                                                            hlt
                                                                            heShape
                                                                        rw
                                                                          [Int.toNat_of_nonneg
                                                                            hidx]
                                                                          at hsplice
                                                                        have
                                                                          hsplice' :
                                                                          vecSplice
                                                                              elem.width
                                                                              (cellOf
                                                                                vals)
                                                                              idx
                                                                              (vSlots
                                                                                w) =
                                                                            some
                                                                              (cellOf
                                                                                (vals.set
                                                                                  idx.toNat
                                                                                  (HVal.ofV
                                                                                    w))) :=
                                                                          hsplice
                                                                        have
                                                                          hsetStep :
                                                                          hStep
                                                                            ((compileFuncs
                                                                              funcs).map
                                                                              (List.map
                                                                                CInstr.toH))
                                                                            ⟨code,
                                                                              pc +
                                                                                (compileH
                                                                                  a).length +
                                                                                (compileH
                                                                                  i).length +
                                                                                (compileH
                                                                                  e).length,
                                                                              env,
                                                                              vSlots
                                                                                w ++
                                                                                idx ::
                                                                                (addr :
                                                                                  Int) ::
                                                                                stack,
                                                                              frames,
                                                                              machineHeap₃⟩ =
                                                                            some
                                                                              ⟨code,
                                                                                pc +
                                                                                  (compileH
                                                                                    a).length +
                                                                                  (compileH
                                                                                    i).length +
                                                                                  (compileH
                                                                                    e).length +
                                                                                  1,
                                                                                env,
                                                                                (heap₃.length :
                                                                                  Int) ::
                                                                                  stack,
                                                                                frames,
                                                                                machineHeap₃ ++
                                                                                  [((vals.set
                                                                                    idx.toNat
                                                                                    (HVal.ofV
                                                                                      w)).length :
                                                                                    Int) ::
                                                                                    cellOf
                                                                                      (vals.set
                                                                                        idx.toNat
                                                                                        (HVal.ofV
                                                                                          w))]⟩ := by
                                                                          have
                                                                            hlenEq :
                                                                            machineHeap₃.length =
                                                                              heap₃.length :=
                                                                            hrel₃.length
                                                                          simp
                                                                            [hStep,
                                                                              hsegSet.head,
                                                                              hwlen,
                                                                              hcellM,
                                                                              hlenEq,
                                                                              take_append_length,
                                                                              drop_append_length,
                                                                              hsplice',
                                                                              hSlots,
                                                                              List.length_set]
                                                                        refine
                                                                          ⟨machineHeap₃ ++
                                                                            [((vals.set
                                                                              idx.toNat
                                                                              (HVal.ofV
                                                                                w)).length :
                                                                              Int) ::
                                                                              cellOf
                                                                                (vals.set
                                                                                  idx.toNat
                                                                                  (HVal.ofV
                                                                                    w))],
                                                                            ?_,
                                                                            hrel₃.append
                                                                              elem
                                                                              (vals.set
                                                                                idx.toNat
                                                                                (HVal.ofV
                                                                                  w)),
                                                                            hwf'⟩
                                                                        have
                                                                          hsteps :=
                                                                          HSteps.trans
                                                                            hstepsA
                                                                            (HSteps.trans
                                                                              hstepsI
                                                                              (HSteps.trans
                                                                                hstepsE
                                                                                (HSteps.one
                                                                                  hsetStep)))
                                                                        have
                                                                          hpc :
                                                                          pc +
                                                                              (compileH
                                                                                a).length +
                                                                              (compileH
                                                                                i).length +
                                                                              (compileH
                                                                                e).length +
                                                                              1 =
                                                                            pc +
                                                                              (compileH
                                                                                (.vecSet
                                                                                  a
                                                                                  i
                                                                                  e)).length := by
                                                                          simp
                                                                            [compileH,
                                                                              List.length_append]
                                                                          omega
                                                                        rw
                                                                          [hpc]
                                                                          at hsteps
                                                                        simpa
                                                                          [hSlots,
                                                                            vSlots,
                                                                            dSlots,
                                                                            nSlots]
                                                                          using
                                                                          hsteps
                                                                      · simp only
                                                                          [HVal.shape,
                                                                            VVal.shape,
                                                                            DVal.shape,
                                                                            NVal.shape]
                                                                          at hiShape
                                                                        simp
                                                                          [HExpr.shapeOf,
                                                                            hsa,
                                                                            hsi,
                                                                            hse,
                                                                            ht,
                                                                            ← hiShape]
                                                                          at hs
                                                · simp [hEval,
                                                    ha, hi, he,
                                                    if_pos hidx,
                                                    hcell,
                                                    if_neg hcond]
                                                    at h
                                          · simp [hEval, ha,
                                              hi, he, hidx]
                                              at h
  | env, heap, machineHeap, .vecLen a, v, heap',
      hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := hEval_shapeOf env heap
        (.vecLen a) v.shape v heap' hwf hs h
      cases ha : hEval fuel funcs env heap a with
      | none => simp [hEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [hEval, ha] at h
          | vec elem addr =>
              cases hcell : heap₁[addr]? with
              | none => simp [hEval, ha, hcell] at h
              | some cell =>
                  obtain ⟨elem₀, vals⟩ := cell
                  simp only [hEval, ha, hcell] at h
                  injection h with h
                  injection h with h1 h2
                  subst h1
                  subst h2
                  cases hsa : a.shapeOf with
                  | none =>
                      simp [HExpr.shapeOf, hsa] at hs
                  | some sa =>
                      cases sa with
                      | ofV t =>
                          simp [HExpr.shapeOf, hsa] at hs
                      | vec elem₁ =>
                          obtain ⟨haShape, hwf₁⟩ :=
                            hEval_shapeOf env heap a
                              (.vec elem₁)
                              (.vec elem addr) heap₁ hwf
                              hsa ha
                          simp only [HVal.shape,
                            HShape.vec.injEq] at haShape
                          subst haShape
                          have hwidth :
                              a.elemWidthOf =
                                elem.width := by
                            simp [HExpr.elemWidthOf, hsa]
                          have hsegA :=
                            SegH.append_left _ hseg
                          have hsegLen :=
                            SegH.append_right _ hseg
                          simp only [List.length_cons,
                            List.length_nil, hwidth]
                            at hsegLen
                          obtain ⟨machineHeap₁, hstepsA,
                            hrel₁, -⟩ :=
                            compileH_preserves env heap
                              machineHeap a
                              (.vec elem addr) heap₁ hwf
                              hrel hsa ha code pc stack
                              frames hsegA
                          have hcellM :
                              machineHeap₁[addr]? =
                                some ((vals.length :
                                  Int) :: cellOf vals) :=
                            hrel₁.getElem? hcell
                          have hlenStep : hStep
                              ((compileFuncs funcs).map
                                (List.map CInstr.toH))
                              ⟨code,
                                pc + (compileH a).length,
                                env, (addr : Int) :: stack,
                                frames, machineHeap₁⟩ =
                              some ⟨code,
                                pc + (compileH a).length +
                                  1,
                                env,
                                (vals.length : Int) ::
                                  stack,
                                frames, machineHeap₁⟩ := by
                            simp [hStep, hsegLen.head,
                              hcellM]
                          refine ⟨machineHeap₁, ?_, hrel₁,
                            hwf'⟩
                          have hsteps := HSteps.trans
                            hstepsA (HSteps.one hlenStep)
                          have hpc :
                              pc + (compileH a).length +
                                  1 =
                                pc + (compileH
                                  (.vecLen a)).length := by
                            simp [compileH,
                              List.length_append]
                            omega
                          rw [hpc] at hsteps
                          simpa [hSlots, vSlots, dSlots,
                            nSlots] using hsteps
theorem compileHList_preserves {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (VShape × List HVal))
      (machineHeap : List (List Int))
      (elems : HExprList) (elem : VShape)
      (vals : List HVal)
      (heap' : List (VShape × List HVal)),
      HeapWF heap → HeapRel heap machineHeap →
      elems.allShapeOf elem = true →
      hEvalList fuel funcs env heap elems =
        some (vals, heap') →
      ∀ (code : List HInstr) (pc : Nat)
        (stack : List Int) (frames : List HFrame),
        SegH code pc (compileHList elems) →
        ∃ machineHeap',
          HSteps
            ((compileFuncs funcs).map
              (List.map CInstr.toH))
            ⟨code, pc, env, stack, frames,
              machineHeap⟩
            ⟨code, pc + (compileHList elems).length,
              env, cellOf vals ++ stack, frames,
              machineHeap'⟩ ∧
          HeapRel heap' machineHeap' ∧ HeapWF heap' ∧
          (∀ v ∈ vals, v.shape = .ofV elem) ∧
          vals.length = elems.count
  | env, heap, machineHeap, .nil, elem, vals, heap',
      hwf, hrel, _, h => by
      intro code pc stack frames _
      simp only [hEvalList] at h
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      exact ⟨machineHeap, by
        simpa [compileHList, cellOf] using
          HSteps.refl
            (⟨code, pc, env, stack, frames,
              machineHeap⟩ : HState),
        hrel, hwf, by simp, rfl⟩
  | env, heap, machineHeap, .cons e rest, elem, vals,
      heap', hwf, hrel, hall, h => by
      intro code pc stack frames hseg
      simp only [HExprList.allShapeOf,
        Bool.and_eq_true, beq_iff_eq] at hall
      obtain ⟨heShapeOf, hrestShapeOf⟩ := hall
      cases he : hEval fuel funcs env heap e with
      | none => simp [hEvalList, he] at h
      | some p =>
          obtain ⟨v, heap₁⟩ := p
          cases hr :
              hEvalList fuel funcs env heap₁ rest with
          | none => simp [hEvalList, he, hr] at h
          | some q =>
              obtain ⟨vals', heap₂⟩ := q
              simp only [hEvalList, he, hr] at h
              injection h with h
              injection h with h1 h2
              subst h1
              subst h2
              obtain ⟨hvShape, hwf₁⟩ :=
                hEval_shapeOf env heap e (.ofV elem) v
                  heap₁ hwf heShapeOf he
              have hsegE := SegH.append_left _ hseg
              have hsegRest := SegH.append_right _ hseg
              obtain ⟨machineHeap₁, hstepsE, hrel₁, -⟩ :=
                compileH_preserves env heap machineHeap
                  e v heap₁ hwf hrel
                  (by rw [heShapeOf, hvShape]) he code
                  pc stack frames hsegE
              obtain ⟨machineHeap₂, hstepsRest, hrel₂,
                hwf₂, hvals, hlen⟩ :=
                compileHList_preserves env heap₁
                  machineHeap₁ rest elem vals' heap₂
                  hwf₁ hrel₁ hrestShapeOf hr code
                  (pc + (compileH e).length)
                  (hSlots v ++ stack) frames hsegRest
              refine ⟨machineHeap₂, ?_, hrel₂, hwf₂,
                ?_, by simp [HExprList.count, hlen]⟩
              · have hsteps := HSteps.trans hstepsE
                  hstepsRest
                have hpc : pc + (compileH e).length +
                      (compileHList rest).length =
                    pc + (compileHList
                      (.cons e rest)).length := by
                  simp [compileHList, List.length_append]
                  omega
                rw [hpc] at hsteps
                simpa [cellOf_cons, List.append_assoc]
                  using hsteps
              · intro x hx
                simp only [List.mem_cons] at hx
                cases hx with
                | inl hx => rw [hx]; exact hvShape
                | inr hx => exact hvals x hx
end

/-- Whole-program form: the compiled well-shaped
    heap program steps to a halted state holding
    exactly the source value's slots, over a
    related well-formed heap. -/
theorem compileH_program_halts {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {heap : List (VShape × List HVal)}
    {machineHeap : List (List Int)}
    {a : HExpr} {v : HVal}
    {heap' : List (VShape × List HVal)}
    (hwf : HeapWF heap)
    (hrel : HeapRel heap machineHeap)
    (hs : a.shapeOf = some v.shape)
    (h : hEval fuel funcs env heap a = some (v, heap')) :
    ∃ machineHeap',
      HSteps
        ((compileFuncs funcs).map (List.map CInstr.toH))
        ⟨compileH a, 0, env, [], [], machineHeap⟩
        ⟨compileH a, (compileH a).length, env,
          hSlots v, [], machineHeap'⟩ ∧
      hStep ((compileFuncs funcs).map
          (List.map CInstr.toH))
        ⟨compileH a, (compileH a).length, env,
          hSlots v, [], machineHeap'⟩ = none ∧
      HeapRel heap' machineHeap' ∧ HeapWF heap' := by
  obtain ⟨machineHeap', hsteps, hrel', hwf'⟩ :=
    compileH_preserves env heap machineHeap a v heap'
      hwf hrel hs h (compileH a) 0 [] []
      (SegH.self _)
  refine ⟨machineHeap', by simpa using hsteps, ?_,
    hrel', hwf'⟩
  simp [hStep]

-- A vector literal pushed and read back:
-- `[10, 20, 30]` push 40, get index 3 is 40, and
-- length after push is 4.
example :
    hEval 100 factFuncs [] []
        (.vecGet
          (.vecPush
            (.vecLit (.ofD (.ofN .int))
              (.cons
                (.ofV (.ofD (.ofN (.ofC
                  (.base (.lit 10))))))
                (.cons
                  (.ofV (.ofD (.ofN (.ofC
                    (.base (.lit 20))))))
                  (.cons
                    (.ofV (.ofD (.ofN (.ofC
                      (.base (.lit 30))))))
                    .nil))))
            (.ofV (.ofD (.ofN (.ofC
              (.base (.lit 40)))))))
          (.ofV (.ofD (.ofN (.ofC
            (.base (.lit 3))))))) =
      some (.ofV (.ofD (.ofN (.int 40))),
        [(VShape.ofD (.ofN .int),
          [.ofV (.ofD (.ofN (.int 10))),
            .ofV (.ofD (.ofN (.int 20))),
            .ofV (.ofD (.ofN (.int 30)))]),
          (VShape.ofD (.ofN .int),
            [.ofV (.ofD (.ofN (.int 10))),
              .ofV (.ofD (.ofN (.int 20))),
              .ofV (.ofD (.ofN (.int 30))),
              .ofV (.ofD (.ofN (.int 40)))])]) := by
  decide



end BackendControl

end XPhageCore
