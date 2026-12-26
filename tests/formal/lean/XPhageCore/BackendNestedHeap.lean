/- XPhage formal core — BackendNestedHeap: nested
   heap values over the heap-vector layer. -/

import XPhageCore.BackendHeap

namespace XPhageCore

namespace BackendControl

/- ── Nested heap values ──
   The heap layer (`BackendHeap`) mechanizes vectors
   of flat sum/record elements only: its element
   shape is a `VShape`, so `Vec<Vec<T>>` is outside
   it.  This layer removes exactly that restriction.
   The element shape is now recursive (`NHShape`): a
   value is a flat sum-layer value or a vector whose
   elements are themselves nested-heap values, to
   any depth.  A vector is still one address slot,
   so an inner vector occupies one slot of its
   outer cell, and the *same* heap machine
   (`HInstr`/`hStep`, five heap instructions with a
   static element width) runs the compiled code
   unchanged — nesting costs no new instruction,
   only the width arithmetic `NHShape.width`
   (vector = 1).  Literal, push, dynamic-index
   get/set and length are proved shape-sound,
   heap-well-formedness preserving, append-only,
   and compilation-preserving for every well-shaped
   expression, function table, environment, stack,
   frame stack, code placement and related heap
   whenever the source evaluates within its fuel
   (`compileNH_preserves`; whole programs halt
   holding exactly the value's slots,
   `compileNH_program_halts`).  Honest scope: the
   modelled heap is persistent, as in the flat
   layer — push/set allocate a fresh cell where
   surface `Vec` mutates and grows in place, so
   value semantics agree and space behaviour does
   not, and no claim is made about it.  An inner
   address may be shared by several outer cells
   (aliasing by address); persistence means no
   write through one alias is observable through
   another, and no acyclicity or reachability
   claim is made.  Out-of-range get/set does not
   evaluate, where the surface panics.  No strings,
   closures or FFI as elements, and the C++
   emitter's `Vec` lowering is not linked here.
   Not a whole-language claim.  Sources: Reynolds,
   "Separation Logic: A Logic for Shared Mutable
   Data Structures", LICS 2002 (heap cells and
   aliasing discipline); Leroy, "Formal Verification
   of a Realistic Compiler", CACM 52(7), 2009
   (simulation discipline); Pierce, *Types and
   Programming Languages*, 2002, ch. 20 (recursive
   shapes).  The model and proofs are this
   project's own. -/

inductive NHShape where
  | ofV (s : VShape)
  | vec (elem : NHShape)
  deriving DecidableEq, Repr

/-- Stack slots a heap-layer value occupies: a
    vector is one address slot. -/
def NHShape.width : NHShape → Nat
  | .ofV s => s.width
  | .vec _ => 1

/-- Heap-layer values. -/
inductive NHVal where
  | ofV (v : VVal)
  | vec (elem : NHShape) (addr : Nat)
  deriving DecidableEq, Repr

/-- The shape of a heap-layer value. -/
def NHVal.shape : NHVal → NHShape
  | .ofV v => .ofV v.shape
  | .vec elem _ => .vec elem

/-- Flattened stack layout of a heap-layer value. -/
def nhSlots : NHVal → List Int
  | .ofV v => vSlots v
  | .vec _ addr => [(addr : Int)]

/-- The slot count of a heap-layer value is its
    shape's width. -/
theorem nhSlots_length (v : NHVal) :
    (nhSlots v).length = v.shape.width := by
  cases v with
  | ofV v =>
      simp [nhSlots, NHVal.shape, NHShape.width,
        vSlots_length]
  | vec elem addr =>
      simp [nhSlots, NHVal.shape, NHShape.width]

/- Heap-layer expressions: a sum-layer value,
    vector literal, push, dynamic get/set and
    length.  The element list is its own inductive
    so the recursion stays structural. -/
mutual
inductive NHExpr where
  | ofV (a : VExpr)
  | vecLit (elem : NHShape) (elems : NHExprList)
  | vecPush (a e : NHExpr)
  | vecGet (a i : NHExpr)
  | vecSet (a i e : NHExpr)
  | vecLen (a : NHExpr)
  deriving DecidableEq, Repr
inductive NHExprList where
  | nil
  | cons (e : NHExpr) (rest : NHExprList)
  deriving DecidableEq, Repr
end

/-- Element count of a literal list. -/
def NHExprList.count : NHExprList → Nat
  | .nil => 0
  | .cons _ rest => rest.count + 1

/-- The machine cell for a list of element values:
    last element's slots on top, as construction
    leaves them. -/
def nhCellOf (vals : List NHVal) : List Int :=
  (vals.map nhSlots).reverse.flatten

theorem nhCellOf_cons (v : NHVal) (vals : List NHVal) :
    nhCellOf (v :: vals) = nhCellOf vals ++ nhSlots v := by
  simp [nhCellOf, List.map_cons, List.reverse_cons,
    List.flatten_append]

theorem nhCellOf_length {elem : NHShape}
    {vals : List NHVal}
    (h : ∀ v ∈ vals, v.shape = elem) :
    (nhCellOf vals).length = vals.length * elem.width := by
  induction vals with
  | nil => simp [nhCellOf]
  | cons v vals ih =>
      have hv := h v (by simp)
      have hrest : ∀ x ∈ vals, x.shape = elem :=
        fun x hx => h x (List.mem_cons_of_mem v hx)
      rw [nhCellOf_cons, List.length_append, ih hrest]
      have hlen : (nhSlots v).length = elem.width := by
        rw [nhSlots_length, hv]
      rw [hlen]
      simp only [List.length_cons]
      rw [Nat.add_mul]
      simp

/-- Source heap relation: each source cell of
    values corresponds to the machine cell of its
    flattened slots. -/
def NHHeapRel (heap : List (NHShape × List NHVal))
    (machineHeap : List (List Int)) : Prop :=
  HForall2 (fun p cell =>
      cell = (p.2.length : Int) :: nhCellOf p.2)
    heap machineHeap

/-- Heap well-formedness: every cell's elements
    have the cell's element shape. -/
def NHHeapWF (heap : List (NHShape × List NHVal)) :
    Prop :=
  ∀ p ∈ heap, ∀ v ∈ p.2, v.shape = p.1

theorem NHHeapRel.length {heap : List (NHShape × List NHVal)}
    {machineHeap : List (List Int)}
    (h : NHHeapRel heap machineHeap) :
    machineHeap.length = heap.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem NHHeapRel.getElem? {heap : List (NHShape × List NHVal)}
    {machineHeap : List (List Int)}
    (h : NHHeapRel heap machineHeap) {addr : Nat}
    {p : NHShape × List NHVal}
    (haddr : heap[addr]? = some p) :
    machineHeap[addr]? =
      some ((p.2.length : Int) :: nhCellOf p.2) := by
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

theorem NHHeapRel.append {heap : List (NHShape × List NHVal)}
    {machineHeap : List (List Int)}
    (h : NHHeapRel heap machineHeap)
    (elem : NHShape) (vals : List NHVal) :
    NHHeapRel (heap ++ [(elem, vals)])
      (machineHeap ++
        [(vals.length : Int) :: nhCellOf vals]) := by
  induction h with
  | nil =>
      exact HForall2.cons rfl HForall2.nil
  | cons hcell _ ih =>
      exact HForall2.cons hcell ih

/- Source evaluation with heap threading; the
    source heap holds element values, the machine
    heap their flattened slots (`NHHeapRel`).  `none`
    on fuel exhaustion, a non-vector, a bad address
    or an out-of-range index.  Push/set allocate a
    fresh cell, as the machine does. -/
mutual
def nhEval (fuel : Nat) (funcs : List CExpr)
    (env : List Int) (heap : List (NHShape × List NHVal)) :
    NHExpr → Option (NHVal × List (NHShape × List NHVal))
  | .ofV a =>
      (vEval fuel funcs env a).map
        (fun v => (.ofV v, heap))
  | .vecLit elem elems =>
      match nhEvalList fuel funcs env heap elems with
      | some (vals, heap') =>
          some (.vec elem heap'.length,
            heap' ++ [(elem, vals)])
      | none => none
  | .vecPush a e =>
      match nhEval fuel funcs env heap a with
      | some (.vec elem addr, heap₁) =>
          match nhEval fuel funcs env heap₁ e with
          | some (v, heap₂) =>
              match heap₂[addr]? with
              | some (elem₀, vals) =>
                  if elem₀ = elem then
                    some (.vec elem heap₂.length,
                      heap₂ ++
                        [(elem, vals ++ [v])])
                  else none
              | none => none
          | _ => none
      | _ => none
  | .vecGet a i =>
      match nhEval fuel funcs env heap a with
      | some (.vec elem addr, heap₁) =>
          match nhEval fuel funcs env heap₁ i with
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
      match nhEval fuel funcs env heap a with
      | some (.vec elem addr, heap₁) =>
          match nhEval fuel funcs env heap₁ i with
          | some (.ofV (.ofD (.ofN (.int idx))),
              heap₂) =>
              match nhEval fuel funcs env heap₂ e with
              | some (v, heap₃) =>
                  if 0 ≤ idx then
                    match heap₃[addr]? with
                    | some (elem₀, vals) =>
                        if elem₀ = elem ∧
                            idx.toNat < vals.length then
                          some (.vec elem heap₃.length,
                            heap₃ ++
                              [(elem,
                                vals.set idx.toNat
                                  (v))])
                        else none
                    | none => none
                  else none
              | _ => none
          | _ => none
      | _ => none
  | .vecLen a =>
      match nhEval fuel funcs env heap a with
      | some (.vec _ addr, heap₁) =>
          match heap₁[addr]? with
          | some (_, vals) =>
              some (.ofV (.ofD (.ofN
                (.int (vals.length : Int)))), heap₁)
          | none => none
      | _ => none
def nhEvalList (fuel : Nat) (funcs : List CExpr)
    (env : List Int) (heap : List (NHShape × List NHVal)) :
    NHExprList →
      Option (List NHVal × List (NHShape × List NHVal))
  | .nil => some ([], heap)
  | .cons e rest =>
      match nhEval fuel funcs env heap e with
      | some (v, heap₁) =>
          match nhEvalList fuel funcs env heap₁ rest with
          | some (vals, heap₂) =>
              some (v :: vals, heap₂)
          | none => none
      | none => none
end

/- The static shape of a heap-layer expression;
    `none` when an operation is applied to a
    non-vector or element/index shapes disagree. -/
mutual
def NHExpr.shapeOf : NHExpr → Option NHShape
  | .ofV a => a.shapeOf.map .ofV
  | .vecLit elem elems =>
      if elems.allShapeOf elem then
        some (.vec elem)
      else none
  | .vecPush a e =>
      match a.shapeOf, e.shapeOf with
      | some (.vec elem), some s =>
          if s = elem then some (.vec elem)
          else none
      | _, _ => none
  | .vecGet a i =>
      match a.shapeOf, i.shapeOf with
      | some (.vec elem),
          some (.ofV (.ofD (.ofN .int))) =>
          some (elem)
      | _, _ => none
  | .vecSet a i e =>
      match a.shapeOf, i.shapeOf, e.shapeOf with
      | some (.vec elem),
          some (.ofV (.ofD (.ofN .int))),
          some s =>
          if s = elem then some (.vec elem)
          else none
      | _, _, _ => none
  | .vecLen a =>
      match a.shapeOf with
      | some (.vec _) =>
          some (.ofV (.ofD (.ofN .int)))
      | _ => none
def NHExprList.allShapeOf (elem : NHShape) :
    NHExprList → Bool
  | .nil => true
  | .cons e rest =>
      (e.shapeOf == some (elem)) &&
        rest.allShapeOf elem
end

/-- The element width a vector operation shuffles,
    from the scrutinee's static shape. -/
def NHExpr.elemWidthOf (a : NHExpr) : Nat :=
  match a.shapeOf with
  | some (.vec elem) => elem.width
  | _ => 0

/- Compilation: sum-layer segments embed by
    instruction mapping; vector operations are the
    five heap instructions with static element
    width. -/
mutual
def compileNH : NHExpr → List HInstr
  | .ofV a => (compileV a).map CInstr.toH
  | .vecLit elem elems =>
      compileNHList elems ++
        [HInstr.alloc elems.count elem.width]
  | .vecPush a e =>
      compileNH a ++
        (compileNH e ++ [HInstr.pushElem a.elemWidthOf])
  | .vecGet a i =>
      compileNH a ++
        (compileNH i ++ [HInstr.getElem a.elemWidthOf])
  | .vecSet a i e =>
      compileNH a ++
        (compileNH i ++
          (compileNH e ++
            [HInstr.setElem a.elemWidthOf]))
  | .vecLen a =>
      compileNH a ++ [HInstr.vecLen a.elemWidthOf]
def compileNHList : NHExprList → List HInstr
  | .nil => []
  | .cons e rest => compileNH e ++ compileNHList rest
end


theorem NHHeapWF.append {heap : List (NHShape × List NHVal)}
    {elem : NHShape} {vals : List NHVal}
    (h : NHHeapWF heap)
    (hvals : ∀ v ∈ vals, v.shape = elem) :
    NHHeapWF (heap ++ [(elem, vals)]) := by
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
theorem nhEval_shapeOf {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (NHShape × List NHVal))
      (a : NHExpr) (s : NHShape) (v : NHVal)
      (heap' : List (NHShape × List NHVal)),
      NHHeapWF heap → a.shapeOf = some s →
      nhEval fuel funcs env heap a = some (v, heap') →
      v.shape = s ∧ NHHeapWF heap'
  | env, heap, .ofV a, s, v, heap', hwf, hs, h => by
      cases hv : vEval fuel funcs env a with
      | none => simp [nhEval, hv] at h
      | some w =>
          simp only [nhEval, hv, Option.map_some] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          cases hsa : a.shapeOf with
          | none => simp [NHExpr.shapeOf, hsa] at hs
          | some t =>
              have hw := vEval_shapeOf env a t w hsa hv
              simp only [NHExpr.shapeOf, hsa,
                Option.map_some] at hs
              injection hs with hs
              exact ⟨by rw [NHVal.shape, hw, ← hs], hwf⟩
  | env, heap, .vecLit elem elems, s, v, heap',
      hwf, hs, h => by
      cases hl : nhEvalList fuel funcs env heap elems with
      | none => simp [nhEval, hl] at h
      | some p =>
          obtain ⟨vals, heap''⟩ := p
          simp only [nhEval, hl] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          by_cases hall : elems.allShapeOf elem
          · simp [NHExpr.shapeOf, hall] at hs
            obtain ⟨hvals, -, hwf'⟩ :=
              nhEvalList_shapeOf env heap elems elem
                vals heap'' hwf hall hl
            exact ⟨hs, hwf'.append hvals⟩
          · have hfalse : elems.allShapeOf elem =
                false := Bool.not_eq_true _ |>.mp hall
            simp [NHExpr.shapeOf, hfalse] at hs
  | env, heap, .vecPush a e, s, v, heap', hwf, hs,
      h => by
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases he : nhEval fuel funcs env heap₁ e with
              | none => simp [nhEval, ha, he] at h
              | some q =>
                  obtain ⟨ve, heap₂⟩ := q
                  obtain ⟨w, hw⟩ : ∃ w : NHVal, w = ve := ⟨ve, rfl⟩
                  subst hw
                  cases hcell : heap₂[addr]? with
                  | none =>
                      simp [nhEval, ha, he, hcell] at h
                  | some cell =>
                      obtain ⟨elem₀, vals⟩ := cell
                      by_cases helem : elem₀ = elem
                      · simp only [nhEval, ha, he,
                          hcell, if_pos helem] at h
                        injection h with h
                        injection h with h1 h2
                        subst h1
                        subst h2
                        obtain rfl : elem = elem₀ := helem.symm
                        cases hsa : a.shapeOf with
                        | none =>
                            simp [NHExpr.shapeOf, hsa]
                              at hs
                        | some sa =>
                            cases sa with
                            | ofV t =>
                                simp [NHExpr.shapeOf,
                                  hsa] at hs
                            | vec elem₁ =>
                                obtain ⟨haShape,
                                  hwf₁⟩ :=
                                  nhEval_shapeOf env
                                    heap a
                                    (.vec elem₁)
                                    (.vec elem addr)
                                    heap₁ hwf hsa ha
                                simp only [NHVal.shape,
                                  NHShape.vec.injEq]
                                  at haShape
                                subst haShape
                                cases hse :
                                    e.shapeOf with
                                | none =>
                                    simp [NHExpr.shapeOf,
                                      hsa, hse] at hs
                                | some se =>
                                    obtain ⟨t, ht0⟩ : ∃ t : NHShape, t = se := ⟨se, rfl⟩
                                    subst ht0
                                    by_cases ht : t = elem
                                    · rw [ht] at hse
                                      simp
                                        [NHExpr.shapeOf,
                                          hsa, hse]
                                        at hs
                                      obtain
                                        ⟨heShape,
                                          hwf₂⟩ :=
                                        nhEval_shapeOf
                                          env heap₁ e
                                          (elem)
                                          (w)
                                          heap₂ hwf₁
                                          hse he
                                      have hvals :
                                          ∀ x ∈ vals,
                                            x.shape =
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
                                        [NHExpr.shapeOf,
                                          hsa, hse, ht]
                                        at hs
                      · simp [nhEval, ha, he, hcell,
                          helem] at h
  | env, heap, .vecGet a i, s, v, heap', hwf, hs,
      h => by
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases hi : nhEval fuel funcs env heap₁ i with
              | none => simp [nhEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [nhEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [nhEval, ha, hi] at h
                      | inr _ _ =>
                          simp [nhEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [nhEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [nhEval, ha, hi]
                                    at h
                              | int idx =>
                                  by_cases hidx :
                                      0 ≤ idx
                                  · cases hcell :
                                        heap₂[addr]? with
                                    | none =>
                                        simp [nhEval, ha, hi,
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
                                              simp [nhEval, ha,
                                                hi, hidx,
                                                hcell, helem,
                                                hget] at h
                                          | some v₀ =>
                                              simp only
                                                [nhEval, ha, hi,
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
                                                    [NHExpr.shapeOf,
                                                      hsa] at hs
                                              | some sa =>
                                                  cases sa with
                                                  | ofV t =>
                                                      simp
                                                        [NHExpr.shapeOf,
                                                          hsa]
                                                        at hs
                                                  | vec elem₁ =>
                                                      obtain
                                                        ⟨haShape,
                                                          hwf₁⟩ :=
                                                        nhEval_shapeOf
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
                                                        [NHVal.shape,
                                                          NHShape.vec.injEq]
                                                        at haShape
                                                      subst
                                                        haShape
                                                      cases hsi :
                                                          i.shapeOf
                                                          with
                                                      | none =>
                                                          simp
                                                            [NHExpr.shapeOf,
                                                              hsa,
                                                              hsi]
                                                            at hs
                                                      | some si =>
                                                          obtain
                                                            ⟨hiShape,
                                                              hwf₂⟩ :=
                                                            nhEval_shapeOf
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
                                                            [NHVal.shape,
                                                              VVal.shape,
                                                              DVal.shape,
                                                              NVal.shape]
                                                            at hiShape
                                                          simp
                                                            [NHExpr.shapeOf,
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
                                        · simp [nhEval, ha,
                                            hi, hidx, hcell,
                                            helem] at h
                                  · simp [nhEval, ha, hi,
                                      hidx] at h
  | env, heap, .vecSet a i e, s, v, heap', hwf, hs,
      h => by
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases hi : nhEval fuel funcs env heap₁ i with
              | none => simp [nhEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [nhEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [nhEval, ha, hi] at h
                      | inr _ _ =>
                          simp [nhEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [nhEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [nhEval, ha, hi]
                                    at h
                              | int idx =>
                                  cases he :
                                      nhEval fuel funcs
                                        env heap₂ e with
                                  | none =>
                                      simp [nhEval, ha, hi,
                                        he] at h
                                  | some r =>
                                      obtain ⟨ve, heap₃⟩ :=
                                        r
                                      obtain ⟨w, hw⟩ : ∃ w : NHVal, w = ve := ⟨ve, rfl⟩
                                      subst hw
                                      by_cases hidx :
                                          0 ≤ idx
                                      · cases hcell :
                                            heap₃[addr]?
                                            with
                                        | none =>
                                            simp [nhEval,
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
                                                [nhEval, ha,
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
                                                    [NHExpr.shapeOf,
                                                      hsa]
                                                    at hs
                                              | some sa =>
                                                  cases sa
                                                    with
                                                  | ofV t =>
                                                      simp
                                                        [NHExpr.shapeOf,
                                                          hsa]
                                                        at hs
                                                  | vec
                                                      elem₁ =>
                                                      obtain
                                                        ⟨haShape,
                                                          hwf₁⟩ :=
                                                        nhEval_shapeOf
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
                                                        [NHVal.shape,
                                                          NHShape.vec.injEq]
                                                        at haShape
                                                      subst
                                                        haShape
                                                      cases hsi :
                                                          i.shapeOf
                                                          with
                                                      | none =>
                                                          simp
                                                            [NHExpr.shapeOf,
                                                              hsa,
                                                              hsi]
                                                            at hs
                                                      | some
                                                          si =>
                                                          obtain
                                                            ⟨hiShape,
                                                              hwf₂⟩ :=
                                                            nhEval_shapeOf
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
                                                                [NHExpr.shapeOf,
                                                                  hsa,
                                                                  hsi,
                                                                  hse]
                                                                at hs
                                                          | some
                                                              se =>
                                                              obtain ⟨t, ht0⟩ : ∃ t : NHShape, t = se := ⟨se, rfl⟩
                                                              subst ht0
                                                              by_cases ht : t = elem
                                                              · rw [ht]
                                                                  at hse
                                                                simp only
                                                                  [NHVal.shape,
                                                                    VVal.shape,
                                                                    DVal.shape,
                                                                    NVal.shape]
                                                                  at hiShape
                                                                simp
                                                                  [NHExpr.shapeOf,
                                                                    hsa,
                                                                    hsi,
                                                                    hse,
                                                                    ← hiShape]
                                                                  at hs
                                                                obtain
                                                                  ⟨heShape,
                                                                    hwf₃⟩ :=
                                                                  nhEval_shapeOf
                                                                    env
                                                                    heap₂
                                                                    e
                                                                    (elem)
                                                                    (w)
                                                                    heap₃
                                                                    hwf₂
                                                                    hse
                                                                    he
                                                                have
                                                                  hvals :
                                                                  ∀ x ∈
                                                                    vals.set
                                                                      idx.toNat
                                                                      (w),
                                                                    x.shape =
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
                                                                  [NHVal.shape,
                                                                    VVal.shape,
                                                                    DVal.shape,
                                                                    NVal.shape]
                                                                  at hiShape
                                                                simp
                                                                  [NHExpr.shapeOf,
                                                                    hsa,
                                                                    hsi,
                                                                    hse,
                                                                    ht,
                                                                    ← hiShape]
                                                                  at hs
                                            · simp [nhEval,
                                                ha, hi, he,
                                                if_pos hidx,
                                                hcell,
                                                if_neg hcond]
                                                at h
                                      · simp [nhEval, ha,
                                          hi, he, hidx]
                                          at h
  | env, heap, .vecLen a, s, v, heap', hwf, hs, h => by
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases hcell : heap₁[addr]? with
              | none => simp [nhEval, ha, hcell] at h
              | some cell =>
                  obtain ⟨elem₀, vals⟩ := cell
                  simp only [nhEval, ha, hcell] at h
                  injection h with h
                  injection h with h1 h2
                  subst h1
                  subst h2
                  cases hsa : a.shapeOf with
                  | none =>
                      simp [NHExpr.shapeOf, hsa] at hs
                  | some sa =>
                      cases sa with
                      | ofV t =>
                          simp [NHExpr.shapeOf, hsa] at hs
                      | vec elem₁ =>
                          obtain ⟨-, hwf₁⟩ :=
                            nhEval_shapeOf env heap a
                              (.vec elem₁)
                              (.vec elem addr) heap₁ hwf
                              hsa ha
                          simp [NHExpr.shapeOf, hsa] at hs
                          exact ⟨hs, hwf₁⟩
theorem nhEvalList_shapeOf {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (NHShape × List NHVal))
      (elems : NHExprList) (elem : NHShape)
      (vals : List NHVal)
      (heap' : List (NHShape × List NHVal)),
      NHHeapWF heap → elems.allShapeOf elem = true →
      nhEvalList fuel funcs env heap elems =
        some (vals, heap') →
      (∀ v ∈ vals, v.shape = elem) ∧
        vals.length = elems.count ∧ NHHeapWF heap'
  | env, heap, .nil, elem, vals, heap', hwf, _,
      h => by
      simp only [nhEvalList] at h
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      exact ⟨by simp, rfl, hwf⟩
  | env, heap, .cons e rest, elem, vals, heap', hwf,
      hall, h => by
      simp only [NHExprList.allShapeOf,
        Bool.and_eq_true, beq_iff_eq] at hall
      obtain ⟨heShapeOf, hrestShapeOf⟩ := hall
      cases he : nhEval fuel funcs env heap e with
      | none => simp [nhEvalList, he] at h
      | some p =>
          obtain ⟨v, heap₁⟩ := p
          cases hr :
              nhEvalList fuel funcs env heap₁ rest with
          | none => simp [nhEvalList, he, hr] at h
          | some q =>
              obtain ⟨vals', heap₂⟩ := q
              simp only [nhEvalList, he, hr] at h
              injection h with h
              injection h with h1 h2
              subst h1
              subst h2
              obtain ⟨hvShape, hwf₁⟩ :=
                nhEval_shapeOf env heap e (elem) v
                  heap₁ hwf heShapeOf he
              obtain ⟨hvals, hlen, hwf₂⟩ :=
                nhEvalList_shapeOf env heap₁ rest elem
                  vals' heap₂ hwf₁ hrestShapeOf hr
              refine ⟨?_, by simp [NHExprList.count, hlen],
                hwf₂⟩
              intro x hx
              simp only [List.mem_cons] at hx
              cases hx with
              | inl hx => rw [hx]; exact hvShape
              | inr hx => exact hvals x hx
end

theorem nhCellOf_append_singleton (vals : List NHVal)
    (v : NHVal) :
    nhCellOf (vals ++ [v]) = nhSlots v ++ nhCellOf vals := by
  induction vals with
  | nil => simp [nhCellOf]
  | cons x vals ih =>
      have hstep : nhCellOf ((x :: vals) ++ [v]) =
          nhCellOf (vals ++ [v]) ++ nhSlots x := by
        simp only [List.cons_append]
        rw [nhCellOf_cons]
      rw [hstep, ih, nhCellOf_cons, List.append_assoc]

/-- Dynamic index into a flattened cell reads
    exactly the indexed element's slots. -/
theorem vecSlice_nhCellOf {elem : NHShape}
    {vals : List NHVal}
    (hvals : ∀ v ∈ vals, v.shape = elem) :
    ∀ i : Nat, i < vals.length →
      ∃ v, vals[i]? = some v ∧
        vecSlice elem.width (nhCellOf vals) (i : Int) =
          some (nhSlots v) := by
  induction vals with
  | nil =>
      intro i hi
      simp at hi
  | cons x vals ih =>
      intro i hi
      have hx : x.shape = elem :=
        hvals x (by simp)
      have hrest : ∀ v ∈ vals, v.shape = elem :=
        fun v hv => hvals v (List.mem_cons_of_mem x hv)
      have hxlen : (nhSlots x).length = elem.width := by
        rw [nhSlots_length, hx]
      have hcellLen : (nhCellOf (x :: vals)).length =
          (vals.length + 1) * elem.width := by
        rw [nhCellOf_length hvals]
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
                (nhCellOf (x :: vals)).drop
                    ((nhCellOf (x :: vals)).length -
                      (0 + 1) * elem.width) =
                  nhSlots x := by
              rw [hcellLen, nhCellOf_cons]
              have harith :
                  (vals.length + 1) * elem.width -
                      (0 + 1) * elem.width =
                    (nhCellOf vals).length := by
                rw [nhCellOf_length hrest, Nat.add_mul]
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
                (nhCellOf vals).length := by
            rw [nhCellOf_length hrest]
            exact Nat.mul_le_mul_right _
              (by omega)
          have hslice' :
              ((nhCellOf vals).drop
                  ((nhCellOf vals).length -
                    (i + 1) * elem.width)).take
                    elem.width = nhSlots v := by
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
              (nhCellOf (x :: vals)).length -
                  (i + 1 + 1) * elem.width =
                (nhCellOf vals).length -
                  (i + 1) * elem.width := by
            rw [hcellLen, nhCellOf_length hrest,
              Nat.add_mul, Nat.add_mul]
            simp
            omega
          have hdropTake :
              ((nhCellOf (x :: vals)).drop
                  ((nhCellOf (x :: vals)).length -
                    (i + 1 + 1) * elem.width)).take
                  elem.width =
                ((nhCellOf vals).drop
                  ((nhCellOf vals).length -
                    (i + 1) * elem.width)).take
                  elem.width := by
            rw [harith, nhCellOf_cons,
              drop_append_of_le (by omega),
              take_append_of_le]
            rw [List.length_drop, nhCellOf_length hrest]
            have hcond' : (i + 1) * elem.width ≤
                vals.length * elem.width := by
              have := hcond
              rwa [nhCellOf_length hrest] at this
            have : (i + 1) * elem.width =
                i * elem.width + elem.width := by
              rw [Nat.add_mul]
              simp
            omega
          rw [hdropTake, hslice']

/-- Dynamic index update of a flattened cell is
    exactly the updated element list's cell. -/
theorem vecSplice_nhCellOf {elem : NHShape}
    {vals : List NHVal}
    (hvals : ∀ v ∈ vals, v.shape = elem) :
    ∀ (i : Nat) (v : NHVal), i < vals.length →
      v.shape = elem →
      vecSplice elem.width (nhCellOf vals) (i : Int)
          (nhSlots v) =
        some (nhCellOf (vals.set i v)) := by
  induction vals with
  | nil =>
      intro i v hi _
      simp at hi
  | cons x vals ih =>
      intro i v hi hv
      have hx : x.shape = elem :=
        hvals x (by simp)
      have hrest : ∀ u ∈ vals, u.shape = elem :=
        fun u hu => hvals u (List.mem_cons_of_mem x hu)
      have hxlen : (nhSlots x).length = elem.width := by
        rw [nhSlots_length, hx]
      have hcellLen : (nhCellOf (x :: vals)).length =
          (vals.length + 1) * elem.width := by
        rw [nhCellOf_length hvals]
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
                (nhCellOf (x :: vals)).take
                    ((nhCellOf (x :: vals)).length -
                      (0 + 1) * elem.width) =
                  nhCellOf vals := by
              rw [hcellLen, nhCellOf_cons]
              have harith :
                  (vals.length + 1) * elem.width -
                      (0 + 1) * elem.width =
                    (nhCellOf vals).length := by
                rw [nhCellOf_length hrest, Nat.add_mul]
                simp
              rw [harith, take_append_length]
            have hdrop :
                (nhCellOf (x :: vals)).drop
                    ((nhCellOf (x :: vals)).length -
                      0 * elem.width) = [] := by
              simp [List.drop_of_length_le]
            rw [htake, hdrop]
            simp [List.set, nhCellOf_cons]
      | succ i =>
          have hi' : i < vals.length := by
            simpa using hi
          have hsplice := ih hrest i v hi' hv
          have hcond :
              (i + 1) * elem.width ≤
                (nhCellOf vals).length := by
            rw [nhCellOf_length hrest]
            exact Nat.mul_le_mul_right _
              (by omega)
          have hsplice' :
              (nhCellOf vals).take
                    ((nhCellOf vals).length -
                      (i + 1) * elem.width) ++
                  nhSlots v ++
                  (nhCellOf vals).drop
                    ((nhCellOf vals).length -
                      i * elem.width) =
                nhCellOf (vals.set i v) := by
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
              (nhCellOf (x :: vals)).length -
                  (i + 1 + 1) * elem.width =
                (nhCellOf vals).length -
                  (i + 1) * elem.width := by
            rw [hcellLen, nhCellOf_length hrest,
              Nat.add_mul, Nat.add_mul]
            simp
            omega
          have harith2 :
              (nhCellOf (x :: vals)).length -
                  (i + 1) * elem.width =
                (nhCellOf vals).length -
                  i * elem.width := by
            rw [hcellLen, nhCellOf_length hrest,
              Nat.add_mul, Nat.add_mul]
            simp
            omega
          have htake :
              (nhCellOf (x :: vals)).take
                  ((nhCellOf (x :: vals)).length -
                    (i + 1 + 1) * elem.width) =
                (nhCellOf vals).take
                  ((nhCellOf vals).length -
                    (i + 1) * elem.width) := by
            rw [harith1, nhCellOf_cons,
              take_append_of_le (by omega)]
          have hdrop :
              (nhCellOf (x :: vals)).drop
                  ((nhCellOf (x :: vals)).length -
                    (i + 1) * elem.width) =
                (nhCellOf vals).drop
                    ((nhCellOf vals).length -
                      i * elem.width) ++
                  nhSlots x := by
            rw [harith2, nhCellOf_cons,
              drop_append_of_le (by omega)]
          rw [htake, hdrop, ← List.append_assoc,
            hsplice']
          simp [List.set, nhCellOf_cons]

/- Evaluation only appends to the heap. -/
mutual
theorem nhEval_extends {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (NHShape × List NHVal))
      (a : NHExpr) (v : NHVal)
      (heap' : List (NHShape × List NHVal)),
      nhEval fuel funcs env heap a = some (v, heap') →
      ∃ extra, heap' = heap ++ extra
  | env, heap, .ofV a, v, heap', h => by
      cases hv : vEval fuel funcs env a with
      | none => simp [nhEval, hv] at h
      | some w =>
          simp only [nhEval, hv, Option.map_some] at h
          injection h with h
          injection h with _ h2
          exact ⟨[], by rw [← h2]; simp⟩
  | env, heap, .vecLit elem elems, v, heap', h => by
      cases hl : nhEvalList fuel funcs env heap elems with
      | none => simp [nhEval, hl] at h
      | some p =>
          obtain ⟨vals, heap''⟩ := p
          simp only [nhEval, hl] at h
          injection h with h
          injection h with _ h2
          obtain ⟨extra, hextra⟩ :=
            nhEvalList_extends env heap elems vals
              heap'' hl
          exact ⟨extra ++ [(elem, vals)], by
            rw [← h2, hextra, List.append_assoc]⟩
  | env, heap, .vecPush a e, v, heap', h => by
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases he : nhEval fuel funcs env heap₁ e with
              | none => simp [nhEval, ha, he] at h
              | some q =>
                  obtain ⟨ve, heap₂⟩ := q
                  obtain ⟨w, hw⟩ : ∃ w : NHVal, w = ve := ⟨ve, rfl⟩
                  subst hw
                  cases hcell : heap₂[addr]? with
                  | none =>
                      simp [nhEval, ha, he, hcell] at h
                  | some cell =>
                      obtain ⟨elem₀, vals⟩ := cell
                      by_cases helem : elem₀ = elem
                      · simp only [nhEval, ha, he,
                          hcell, if_pos helem] at h
                        injection h with h
                        injection h with _ h2
                        obtain ⟨extra₁, hextra₁⟩ :=
                          nhEval_extends env heap a
                            (.vec elem addr) heap₁ ha
                        obtain ⟨extra₂, hextra₂⟩ :=
                          nhEval_extends env heap₁ e
                            (w) heap₂ he
                        exact ⟨extra₁ ++ extra₂ ++
                          [(elem, vals ++ [w])],
                          by simp [← h2, hextra₂,
                            hextra₁,
                            List.append_assoc]⟩
                      · simp [nhEval, ha, he, hcell,
                          helem] at h
  | env, heap, .vecGet a i, v, heap', h => by
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases hi : nhEval fuel funcs env heap₁ i with
              | none => simp [nhEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [nhEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [nhEval, ha, hi] at h
                      | inr _ _ =>
                          simp [nhEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [nhEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [nhEval, ha, hi]
                                    at h
                              | int idx =>
                                  by_cases hidx :
                                      0 ≤ idx
                                  · cases hcell :
                                        heap₂[addr]? with
                                    | none =>
                                        simp [nhEval, ha, hi,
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
                                              simp [nhEval, ha,
                                                hi, hidx,
                                                hcell, helem,
                                                hget] at h
                                          | some v₀ =>
                                              simp only
                                                [nhEval, ha, hi,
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
                                                nhEval_extends
                                                  env heap a
                                                  (.vec elem
                                                    addr)
                                                  heap₁ ha
                                              obtain
                                                ⟨extra₂,
                                                  hextra₂⟩ :=
                                                nhEval_extends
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
                                        · simp [nhEval, ha,
                                            hi, hidx, hcell,
                                            helem] at h
                                  · simp [nhEval, ha, hi,
                                      hidx] at h
  | env, heap, .vecSet a i e, v, heap', h => by
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases hi : nhEval fuel funcs env heap₁ i with
              | none => simp [nhEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [nhEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [nhEval, ha, hi] at h
                      | inr _ _ =>
                          simp [nhEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [nhEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [nhEval, ha, hi]
                                    at h
                              | int idx =>
                                  cases he :
                                      nhEval fuel funcs
                                        env heap₂ e with
                                  | none =>
                                      simp [nhEval, ha, hi,
                                        he] at h
                                  | some r =>
                                      obtain ⟨ve, heap₃⟩ :=
                                        r
                                      obtain ⟨w, hw⟩ : ∃ w : NHVal, w = ve := ⟨ve, rfl⟩
                                      subst hw
                                      by_cases hidx :
                                          0 ≤ idx
                                      · cases hcell :
                                            heap₃[addr]?
                                            with
                                        | none =>
                                            simp [nhEval,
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
                                                [nhEval, ha,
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
                                                nhEval_extends
                                                  env heap
                                                  a
                                                  (.vec
                                                    elem
                                                    addr)
                                                  heap₁ ha
                                              obtain
                                                ⟨extra₂,
                                                  hextra₂⟩ :=
                                                nhEval_extends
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
                                                nhEval_extends
                                                  env heap₂
                                                  e
                                                  (w)
                                                  heap₃ he
                                              exact
                                                ⟨extra₁ ++
                                                  extra₂ ++
                                                  extra₃ ++
                                                  [(elem,
                                                    vals.set
                                                      idx.toNat
                                                      (w))],
                                                  by
                                                  rw [← h2,
                                                    hextra₃,
                                                    hextra₂,
                                                    hextra₁]
                                                  simp
                                                    [List.append_assoc]⟩
                                            · simp [nhEval,
                                                ha, hi, he,
                                                if_pos hidx,
                                                hcell,
                                                if_neg hcond]
                                                at h
                                      · simp [nhEval, ha,
                                          hi, he, hidx]
                                          at h
  | env, heap, .vecLen a, v, heap', h => by
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases hcell : heap₁[addr]? with
              | none => simp [nhEval, ha, hcell] at h
              | some cell =>
                  obtain ⟨elem₀, vals⟩ := cell
                  simp only [nhEval, ha, hcell] at h
                  injection h with h
                  injection h with _ h2
                  obtain ⟨extra, hextra⟩ :=
                    nhEval_extends env heap a
                      (.vec elem addr) heap₁ ha
                  exact ⟨extra, by rw [← h2, hextra]⟩
theorem nhEvalList_extends {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (NHShape × List NHVal))
      (elems : NHExprList) (vals : List NHVal)
      (heap' : List (NHShape × List NHVal)),
      nhEvalList fuel funcs env heap elems =
        some (vals, heap') →
      ∃ extra, heap' = heap ++ extra
  | env, heap, .nil, vals, heap', h => by
      simp only [nhEvalList] at h
      injection h with h
      injection h with _ h2
      exact ⟨[], by rw [← h2]; simp⟩
  | env, heap, .cons e rest, vals, heap', h => by
      cases he : nhEval fuel funcs env heap e with
      | none => simp [nhEvalList, he] at h
      | some p =>
          obtain ⟨v, heap₁⟩ := p
          cases hr :
              nhEvalList fuel funcs env heap₁ rest with
          | none => simp [nhEvalList, he, hr] at h
          | some q =>
              obtain ⟨vals', heap₂⟩ := q
              simp only [nhEvalList, he, hr] at h
              injection h with h
              injection h with _ h2
              obtain ⟨extra₁, hextra₁⟩ :=
                nhEval_extends env heap e v heap₁ he
              obtain ⟨extra₂, hextra₂⟩ :=
                nhEvalList_extends env heap₁ rest vals'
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
theorem compileNH_preserves {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (NHShape × List NHVal))
      (machineHeap : List (List Int)) (a : NHExpr)
      (v : NHVal) (heap' : List (NHShape × List NHVal)),
      NHHeapWF heap → NHHeapRel heap machineHeap →
      a.shapeOf = some v.shape →
      nhEval fuel funcs env heap a = some (v, heap') →
      ∀ (code : List HInstr) (pc : Nat)
        (stack : List Int) (frames : List HFrame),
        SegH code pc (compileNH a) →
        ∃ machineHeap',
          HSteps
            ((compileFuncs funcs).map
              (List.map CInstr.toH))
            ⟨code, pc, env, stack, frames,
              machineHeap⟩
            ⟨code, pc + (compileNH a).length, env,
              nhSlots v ++ stack, frames,
              machineHeap'⟩ ∧
          NHHeapRel heap' machineHeap' ∧ NHHeapWF heap'
  | env, heap, machineHeap, .ofV a, v, heap', hwf,
      hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := nhEval_shapeOf env heap
        (.ofV a) v.shape v heap' hwf hs h
      cases hv : vEval fuel funcs env a with
      | none => simp [nhEval, hv] at h
      | some w =>
          simp only [nhEval, hv, Option.map_some] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          have hsa : a.shapeOf = some w.shape := by
            cases h' : a.shapeOf with
            | none => simp [NHExpr.shapeOf, h'] at hs
            | some t =>
                simp only [NHExpr.shapeOf, h',
                  Option.map_some, NHVal.shape,
                  Option.some.injEq,
                  NHShape.ofV.injEq] at hs
                rw [hs]
          refine ⟨machineHeap, ?_, hrel, hwf'⟩
          have hsteps := hSteps_compileV_segment hsa
            hv code pc stack frames machineHeap hseg
          simpa [compileNH, nhSlots] using hsteps
  | env, heap, machineHeap, .vecLit elem elems, v,
      heap', hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := nhEval_shapeOf env heap
        (.vecLit elem elems) v.shape v heap' hwf hs h
      cases hl : nhEvalList fuel funcs env heap elems with
      | none => simp [nhEval, hl] at h
      | some p =>
          obtain ⟨vals, heap''⟩ := p
          simp only [nhEval, hl] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          by_cases hall : elems.allShapeOf elem
          · have hsegList := SegH.append_left _ hseg
            have hsegAlloc := SegH.append_right _ hseg
            obtain ⟨machineHeap'', hsteps, hrel'',
              -, hvals, hlen⟩ :=
              compileNHList_preserves env heap
                machineHeap elems elem vals heap'' hwf
                hrel hall hl code pc stack frames
                hsegList
            have hcellLen : (nhCellOf vals).length =
                elems.count * elem.width := by
              rw [nhCellOf_length hvals, hlen]
            have halloc : hStep
                ((compileFuncs funcs).map
                  (List.map CInstr.toH))
                ⟨code, pc + (compileNHList elems).length,
                  env, nhCellOf vals ++ stack, frames,
                  machineHeap''⟩ =
                some ⟨code,
                  pc + (compileNHList elems).length + 1,
                  env, (heap''.length : Int) :: stack,
                  frames,
                  machineHeap'' ++
                    [(vals.length : Int) ::
                      nhCellOf vals]⟩ := by
              have hlenEq : machineHeap''.length =
                  heap''.length := hrel''.length
              simp [hStep, hsegAlloc.head, hcellLen,
                hlenEq, hlen, take_append_length,
                drop_append_length]
            refine ⟨machineHeap'' ++
              [(vals.length : Int) :: nhCellOf vals],
              ?_, hrel''.append elem vals, hwf'⟩
            have hsteps' := HSteps.trans hsteps
              (HSteps.one halloc)
            have hpc : pc + (compileNHList elems).length
                  + 1 =
                pc + (compileNH
                  (.vecLit elem elems)).length := by
              simp [compileNH, List.length_append]
              omega
            rw [hpc] at hsteps'
            simpa [nhSlots] using hsteps'
          · have hfalse : elems.allShapeOf elem =
                false := Bool.not_eq_true _ |>.mp hall
            simp [NHExpr.shapeOf, hfalse] at hs
  | env, heap, machineHeap, .vecPush a e, v, heap',
      hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := nhEval_shapeOf env heap
        (.vecPush a e) v.shape v heap' hwf hs h
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases he : nhEval fuel funcs env heap₁ e with
              | none => simp [nhEval, ha, he] at h
              | some q =>
                  obtain ⟨ve, heap₂⟩ := q
                  obtain ⟨w, hw⟩ : ∃ w : NHVal, w = ve := ⟨ve, rfl⟩
                  subst hw
                  cases hcell : heap₂[addr]? with
                  | none =>
                      simp [nhEval, ha, he, hcell] at h
                  | some cell =>
                      obtain ⟨elem₀, vals⟩ := cell
                      by_cases helem : elem₀ = elem
                      · simp only [nhEval, ha, he,
                          hcell, if_pos helem] at h
                        injection h with h
                        injection h with h1 h2
                        subst h1
                        subst h2
                        obtain rfl : elem = elem₀ :=
                          helem.symm
                        cases hsa : a.shapeOf with
                        | none =>
                            simp [NHExpr.shapeOf, hsa]
                              at hs
                        | some sa =>
                            cases sa with
                            | ofV t =>
                                simp [NHExpr.shapeOf,
                                  hsa] at hs
                            | vec elem₁ =>
                                obtain ⟨haShape,
                                  hwf₁⟩ :=
                                  nhEval_shapeOf env
                                    heap a
                                    (.vec elem₁)
                                    (.vec elem addr)
                                    heap₁ hwf hsa ha
                                simp only [NHVal.shape,
                                  NHShape.vec.injEq]
                                  at haShape
                                subst haShape
                                cases hse :
                                    e.shapeOf with
                                | none =>
                                    simp [NHExpr.shapeOf,
                                      hsa, hse] at hs
                                | some se =>
                                    obtain ⟨t, ht0⟩ : ∃ t : NHShape, t = se := ⟨se, rfl⟩
                                    subst ht0
                                    by_cases ht : t = elem
                                    · rw [ht] at hse
                                      obtain
                                        ⟨heShape,
                                          hwf₂⟩ :=
                                        nhEval_shapeOf
                                          env heap₁ e
                                          (elem)
                                          (w)
                                          heap₂ hwf₁
                                          hse he
                                      have hwlen :
                                          (nhSlots
                                            w).length =
                                            elem.width := by
                                        have :=
                                          nhSlots_length
                                            w
                                        rw [heShape]
                                          at this
                                        exact this
                                      have hwidth :
                                          a.elemWidthOf =
                                            elem.width := by
                                        simp
                                          [NHExpr.elemWidthOf,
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
                                        compileNH_preserves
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
                                        compileNH_preserves
                                          env heap₁
                                          machineHeap₁
                                          e (w)
                                          heap₂ hwf₁
                                          hrel₁
                                          (by rw [hse,
                                            ← heShape])
                                          he
                                          code
                                          (pc +
                                            (compileNH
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
                                                nhCellOf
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
                                                (compileNH
                                                  a).length +
                                                (compileNH
                                                  e).length,
                                              env,
                                              nhSlots w ++
                                                (addr :
                                                  Int) ::
                                                  stack,
                                              frames,
                                              machineHeap₂⟩ =
                                            some ⟨code,
                                              pc +
                                                (compileNH
                                                  a).length +
                                                (compileNH
                                                  e).length +
                                                1,
                                              env,
                                              (heap₂.length :
                                                Int) ::
                                                stack,
                                              frames,
                                              machineHeap₂ ++
                                                [((vals ++
                                                  [w]).length :
                                                  Int) ::
                                                  nhCellOf
                                                    (vals ++
                                                      [w])]⟩ := by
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
                                          nhCellOf_append_singleton]
                                      refine
                                        ⟨machineHeap₂ ++
                                          [((vals ++
                                            [w]).length :
                                            Int) ::
                                            nhCellOf
                                              (vals ++
                                                [w])],
                                          ?_,
                                          hrel₂.append
                                            elem
                                            (vals ++
                                              [w]),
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
                                              (compileNH
                                                a).length +
                                              (compileNH
                                                e).length +
                                              1 =
                                            pc +
                                              (compileNH
                                                (.vecPush
                                                  a
                                                  e)).length := by
                                        simp [compileNH,
                                          List.length_append]
                                        omega
                                      rw [hpc] at hsteps
                                      simpa [nhSlots]
                                        using hsteps
                                    · simp
                                        [NHExpr.shapeOf,
                                          hsa, hse, ht]
                                        at hs
                      · simp [nhEval, ha, he, hcell,
                          helem] at h
  | env, heap, machineHeap, .vecGet a i, v, heap',
      hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := nhEval_shapeOf env heap
        (.vecGet a i) v.shape v heap' hwf hs h
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases hi : nhEval fuel funcs env heap₁ i with
              | none => simp [nhEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [nhEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [nhEval, ha, hi] at h
                      | inr _ _ =>
                          simp [nhEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [nhEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [nhEval, ha, hi]
                                    at h
                              | int idx =>
                                  by_cases hidx :
                                      0 ≤ idx
                                  · cases hcell :
                                        heap₂[addr]? with
                                    | none =>
                                        simp [nhEval, ha, hi,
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
                                              simp [nhEval, ha,
                                                hi, hidx,
                                                hcell, helem,
                                                hget] at h
                                          | some v₀ =>
                                              simp only
                                                [nhEval, ha, hi,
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
                                                    [NHExpr.shapeOf,
                                                      hsa] at hs
                                              | some sa =>
                                                  cases sa with
                                                  | ofV t =>
                                                      simp
                                                        [NHExpr.shapeOf,
                                                          hsa]
                                                        at hs
                                                  | vec elem₁ =>
                                                      obtain
                                                        ⟨haShape,
                                                          hwf₁⟩ :=
                                                        nhEval_shapeOf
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
                                                        [NHVal.shape,
                                                          NHShape.vec.injEq]
                                                        at haShape
                                                      subst
                                                        haShape
                                                      cases hsi :
                                                          i.shapeOf
                                                          with
                                                      | none =>
                                                          simp
                                                            [NHExpr.shapeOf,
                                                              hsa,
                                                              hsi]
                                                            at hs
                                                      | some si =>
                                                          obtain
                                                            ⟨hiShape,
                                                              hwf₂⟩ :=
                                                            nhEval_shapeOf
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
                                                              [NHExpr.elemWidthOf,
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
                                                            compileNH_preserves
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
                                                            compileNH_preserves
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
                                                                (compileNH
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
                                                                  nhCellOf
                                                                    vals) :=
                                                            hrel₂.getElem?
                                                              hcell
                                                          have
                                                            hvals :
                                                            ∀ x ∈
                                                              vals,
                                                              x.shape =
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
                                                            vecSlice_nhCellOf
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
                                                                    (compileNH
                                                                      a).length +
                                                                    (compileNH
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
                                                                      (compileNH
                                                                        a).length +
                                                                      (compileNH
                                                                        i).length +
                                                                      1,
                                                                    env,
                                                                    nhSlots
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
                                                                  (compileNH
                                                                    a).length +
                                                                  (compileNH
                                                                    i).length +
                                                                  1 =
                                                                pc +
                                                                  (compileNH
                                                                    (.vecGet
                                                                      a
                                                                      i)).length := by
                                                            simp
                                                              [compileNH,
                                                                List.length_append]
                                                            omega
                                                          rw [hpc]
                                                            at hsteps
                                                          simpa
                                                            [nhSlots,
                                                              vSlots,
                                                              dSlots,
                                                              nSlots]
                                                            using
                                                            hsteps
                                        · simp [nhEval, ha,
                                            hi, hidx, hcell,
                                            helem] at h
                                  · simp [nhEval, ha, hi,
                                      hidx] at h
  | env, heap, machineHeap, .vecSet a i e, v, heap',
      hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := nhEval_shapeOf env heap
        (.vecSet a i e) v.shape v heap' hwf hs h
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases hi : nhEval fuel funcs env heap₁ i with
              | none => simp [nhEval, ha, hi] at h
              | some q =>
                  obtain ⟨vi, heap₂⟩ := q
                  cases vi with
                  | vec _ _ => simp [nhEval, ha, hi] at h
                  | ofV w =>
                      cases w with
                      | inl _ _ =>
                          simp [nhEval, ha, hi] at h
                      | inr _ _ =>
                          simp [nhEval, ha, hi] at h
                      | ofD d =>
                          cases d with
                          | record _ =>
                              simp [nhEval, ha, hi] at h
                          | ofN n =>
                              cases n with
                              | pair _ _ =>
                                  simp [nhEval, ha, hi]
                                    at h
                              | int idx =>
                                  cases he :
                                      nhEval fuel funcs
                                        env heap₂ e with
                                  | none =>
                                      simp [nhEval, ha, hi,
                                        he] at h
                                  | some r =>
                                      obtain ⟨ve, heap₃⟩ :=
                                        r
                                      obtain ⟨w, hw⟩ : ∃ w : NHVal, w = ve := ⟨ve, rfl⟩
                                      subst hw
                                      by_cases hidx :
                                          0 ≤ idx
                                      · cases hcell :
                                            heap₃[addr]?
                                            with
                                        | none =>
                                            simp [nhEval,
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
                                                [nhEval, ha,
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
                                                    [NHExpr.shapeOf,
                                                      hsa]
                                                    at hs
                                              | some sa =>
                                                  cases sa
                                                    with
                                                  | ofV t =>
                                                      simp
                                                        [NHExpr.shapeOf,
                                                          hsa]
                                                        at hs
                                                  | vec
                                                      elem₁ =>
                                                      obtain
                                                        ⟨haShape,
                                                          hwf₁⟩ :=
                                                        nhEval_shapeOf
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
                                                        [NHVal.shape,
                                                          NHShape.vec.injEq]
                                                        at haShape
                                                      subst
                                                        haShape
                                                      cases hsi :
                                                          i.shapeOf
                                                          with
                                                      | none =>
                                                          simp
                                                            [NHExpr.shapeOf,
                                                              hsa,
                                                              hsi]
                                                            at hs
                                                      | some
                                                          si =>
                                                          obtain
                                                            ⟨hiShape,
                                                              hwf₂⟩ :=
                                                            nhEval_shapeOf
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
                                                                [NHExpr.shapeOf,
                                                                  hsa,
                                                                  hsi,
                                                                  hse]
                                                                at hs
                                                          | some
                                                              se =>
                                                              obtain ⟨t, ht0⟩ : ∃ t : NHShape, t = se := ⟨se, rfl⟩
                                                              subst ht0
                                                              by_cases ht : t = elem
                                                              · rw
                                                                  [ht]
                                                                  at hse
                                                                obtain
                                                                  ⟨heShape,
                                                                    hwf₃⟩ :=
                                                                  nhEval_shapeOf
                                                                    env
                                                                    heap₂
                                                                    e
                                                                    (elem)
                                                                    (w)
                                                                    heap₃
                                                                    hwf₂
                                                                    hse
                                                                    he
                                                                have
                                                                  hwlen :
                                                                  (nhSlots
                                                                    w).length =
                                                                    elem.width := by
                                                                  have :=
                                                                    nhSlots_length
                                                                      w
                                                                  rw
                                                                    [heShape]
                                                                    at this
                                                                  exact
                                                                    this
                                                                have
                                                                  hwidth :
                                                                  a.elemWidthOf =
                                                                    elem.width := by
                                                                  simp
                                                                    [NHExpr.elemWidthOf,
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
                                                                  compileNH_preserves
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
                                                                  compileNH_preserves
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
                                                                      (compileNH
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
                                                                  compileNH_preserves
                                                                    env
                                                                    heap₂
                                                                    machineHeap₂
                                                                    e
                                                                    (w)
                                                                    heap₃
                                                                    hwf₂
                                                                    hrel₂
                                                                    (by rw
                                                                      [hse,
                                                                        ← heShape])
                                                                    he
                                                                    code
                                                                    (pc +
                                                                      (compileNH
                                                                        a).length +
                                                                      (compileNH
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
                                                                        nhCellOf
                                                                          vals) :=
                                                                  hrel₃.getElem?
                                                                    hcell
                                                                have
                                                                  hvals :
                                                                  ∀ x ∈
                                                                    vals,
                                                                    x.shape =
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
                                                                  vecSplice_nhCellOf
                                                                    hvals
                                                                    idx.toNat
                                                                    (w)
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
                                                                      (nhCellOf
                                                                        vals)
                                                                      idx
                                                                      (nhSlots
                                                                        w) =
                                                                    some
                                                                      (nhCellOf
                                                                        (vals.set
                                                                          idx.toNat
                                                                          (w))) :=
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
                                                                        (compileNH
                                                                          a).length +
                                                                        (compileNH
                                                                          i).length +
                                                                        (compileNH
                                                                          e).length,
                                                                      env,
                                                                      nhSlots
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
                                                                          (compileNH
                                                                            a).length +
                                                                          (compileNH
                                                                            i).length +
                                                                          (compileNH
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
                                                                            (w)).length :
                                                                            Int) ::
                                                                            nhCellOf
                                                                              (vals.set
                                                                                idx.toNat
                                                                                (w))]⟩ := by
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
                                                                      hsplice', List.length_set]
                                                                refine
                                                                  ⟨machineHeap₃ ++
                                                                    [((vals.set
                                                                      idx.toNat
                                                                      (w)).length :
                                                                      Int) ::
                                                                      nhCellOf
                                                                        (vals.set
                                                                          idx.toNat
                                                                          (w))],
                                                                    ?_,
                                                                    hrel₃.append
                                                                      elem
                                                                      (vals.set
                                                                        idx.toNat
                                                                        (w)),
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
                                                                      (compileNH
                                                                        a).length +
                                                                      (compileNH
                                                                        i).length +
                                                                      (compileNH
                                                                        e).length +
                                                                      1 =
                                                                    pc +
                                                                      (compileNH
                                                                        (.vecSet
                                                                          a
                                                                          i
                                                                          e)).length := by
                                                                  simp
                                                                    [compileNH,
                                                                      List.length_append]
                                                                  omega
                                                                rw
                                                                  [hpc]
                                                                  at hsteps
                                                                simpa
                                                                  [nhSlots,
                                                                    vSlots,
                                                                    dSlots,
                                                                    nSlots]
                                                                  using
                                                                  hsteps
                                                              · simp only
                                                                  [NHVal.shape,
                                                                    VVal.shape,
                                                                    DVal.shape,
                                                                    NVal.shape]
                                                                  at hiShape
                                                                simp
                                                                  [NHExpr.shapeOf,
                                                                    hsa,
                                                                    hsi,
                                                                    hse,
                                                                    ht,
                                                                    ← hiShape]
                                                                  at hs
                                            · simp [nhEval,
                                                ha, hi, he,
                                                if_pos hidx,
                                                hcell,
                                                if_neg hcond]
                                                at h
                                      · simp [nhEval, ha,
                                          hi, he, hidx]
                                          at h
  | env, heap, machineHeap, .vecLen a, v, heap',
      hwf, hrel, hs, h => by
      intro code pc stack frames hseg
      obtain ⟨-, hwf'⟩ := nhEval_shapeOf env heap
        (.vecLen a) v.shape v heap' hwf hs h
      cases ha : nhEval fuel funcs env heap a with
      | none => simp [nhEval, ha] at h
      | some p =>
          obtain ⟨va, heap₁⟩ := p
          cases va with
          | ofV w => simp [nhEval, ha] at h
          | vec elem addr =>
              cases hcell : heap₁[addr]? with
              | none => simp [nhEval, ha, hcell] at h
              | some cell =>
                  obtain ⟨elem₀, vals⟩ := cell
                  simp only [nhEval, ha, hcell] at h
                  injection h with h
                  injection h with h1 h2
                  subst h1
                  subst h2
                  cases hsa : a.shapeOf with
                  | none =>
                      simp [NHExpr.shapeOf, hsa] at hs
                  | some sa =>
                      cases sa with
                      | ofV t =>
                          simp [NHExpr.shapeOf, hsa] at hs
                      | vec elem₁ =>
                          obtain ⟨haShape, hwf₁⟩ :=
                            nhEval_shapeOf env heap a
                              (.vec elem₁)
                              (.vec elem addr) heap₁ hwf
                              hsa ha
                          simp only [NHVal.shape,
                            NHShape.vec.injEq] at haShape
                          subst haShape
                          have hwidth :
                              a.elemWidthOf =
                                elem.width := by
                            simp [NHExpr.elemWidthOf, hsa]
                          have hsegA :=
                            SegH.append_left _ hseg
                          have hsegLen :=
                            SegH.append_right _ hseg
                          simp only [List.length_cons,
                            List.length_nil, hwidth]
                            at hsegLen
                          obtain ⟨machineHeap₁, hstepsA,
                            hrel₁, -⟩ :=
                            compileNH_preserves env heap
                              machineHeap a
                              (.vec elem addr) heap₁ hwf
                              hrel hsa ha code pc stack
                              frames hsegA
                          have hcellM :
                              machineHeap₁[addr]? =
                                some ((vals.length :
                                  Int) :: nhCellOf vals) :=
                            hrel₁.getElem? hcell
                          have hlenStep : hStep
                              ((compileFuncs funcs).map
                                (List.map CInstr.toH))
                              ⟨code,
                                pc + (compileNH a).length,
                                env, (addr : Int) :: stack,
                                frames, machineHeap₁⟩ =
                              some ⟨code,
                                pc + (compileNH a).length +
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
                              pc + (compileNH a).length +
                                  1 =
                                pc + (compileNH
                                  (.vecLen a)).length := by
                            simp [compileNH,
                              List.length_append]
                            omega
                          rw [hpc] at hsteps
                          simpa [nhSlots, vSlots, dSlots,
                            nSlots] using hsteps
theorem compileNHList_preserves {fuel : Nat}
    {funcs : List CExpr} :
    ∀ (env : List Int) (heap : List (NHShape × List NHVal))
      (machineHeap : List (List Int))
      (elems : NHExprList) (elem : NHShape)
      (vals : List NHVal)
      (heap' : List (NHShape × List NHVal)),
      NHHeapWF heap → NHHeapRel heap machineHeap →
      elems.allShapeOf elem = true →
      nhEvalList fuel funcs env heap elems =
        some (vals, heap') →
      ∀ (code : List HInstr) (pc : Nat)
        (stack : List Int) (frames : List HFrame),
        SegH code pc (compileNHList elems) →
        ∃ machineHeap',
          HSteps
            ((compileFuncs funcs).map
              (List.map CInstr.toH))
            ⟨code, pc, env, stack, frames,
              machineHeap⟩
            ⟨code, pc + (compileNHList elems).length,
              env, nhCellOf vals ++ stack, frames,
              machineHeap'⟩ ∧
          NHHeapRel heap' machineHeap' ∧ NHHeapWF heap' ∧
          (∀ v ∈ vals, v.shape = elem) ∧
          vals.length = elems.count
  | env, heap, machineHeap, .nil, elem, vals, heap',
      hwf, hrel, _, h => by
      intro code pc stack frames _
      simp only [nhEvalList] at h
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      exact ⟨machineHeap, by
        simpa [compileNHList, nhCellOf] using
          HSteps.refl
            (⟨code, pc, env, stack, frames,
              machineHeap⟩ : HState),
        hrel, hwf, by simp, rfl⟩
  | env, heap, machineHeap, .cons e rest, elem, vals,
      heap', hwf, hrel, hall, h => by
      intro code pc stack frames hseg
      simp only [NHExprList.allShapeOf,
        Bool.and_eq_true, beq_iff_eq] at hall
      obtain ⟨heShapeOf, hrestShapeOf⟩ := hall
      cases he : nhEval fuel funcs env heap e with
      | none => simp [nhEvalList, he] at h
      | some p =>
          obtain ⟨v, heap₁⟩ := p
          cases hr :
              nhEvalList fuel funcs env heap₁ rest with
          | none => simp [nhEvalList, he, hr] at h
          | some q =>
              obtain ⟨vals', heap₂⟩ := q
              simp only [nhEvalList, he, hr] at h
              injection h with h
              injection h with h1 h2
              subst h1
              subst h2
              obtain ⟨hvShape, hwf₁⟩ :=
                nhEval_shapeOf env heap e (elem) v
                  heap₁ hwf heShapeOf he
              have hsegE := SegH.append_left _ hseg
              have hsegRest := SegH.append_right _ hseg
              obtain ⟨machineHeap₁, hstepsE, hrel₁, -⟩ :=
                compileNH_preserves env heap machineHeap
                  e v heap₁ hwf hrel
                  (by rw [heShapeOf, hvShape]) he code
                  pc stack frames hsegE
              obtain ⟨machineHeap₂, hstepsRest, hrel₂,
                hwf₂, hvals, hlen⟩ :=
                compileNHList_preserves env heap₁
                  machineHeap₁ rest elem vals' heap₂
                  hwf₁ hrel₁ hrestShapeOf hr code
                  (pc + (compileNH e).length)
                  (nhSlots v ++ stack) frames hsegRest
              refine ⟨machineHeap₂, ?_, hrel₂, hwf₂,
                ?_, by simp [NHExprList.count, hlen]⟩
              · have hsteps := HSteps.trans hstepsE
                  hstepsRest
                have hpc : pc + (compileNH e).length +
                      (compileNHList rest).length =
                    pc + (compileNHList
                      (.cons e rest)).length := by
                  simp [compileNHList, List.length_append]
                  omega
                rw [hpc] at hsteps
                simpa [nhCellOf_cons, List.append_assoc]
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
theorem compileNH_program_halts {fuel : Nat}
    {funcs : List CExpr} {env : List Int}
    {heap : List (NHShape × List NHVal)}
    {machineHeap : List (List Int)}
    {a : NHExpr} {v : NHVal}
    {heap' : List (NHShape × List NHVal)}
    (hwf : NHHeapWF heap)
    (hrel : NHHeapRel heap machineHeap)
    (hs : a.shapeOf = some v.shape)
    (h : nhEval fuel funcs env heap a = some (v, heap')) :
    ∃ machineHeap',
      HSteps
        ((compileFuncs funcs).map (List.map CInstr.toH))
        ⟨compileNH a, 0, env, [], [], machineHeap⟩
        ⟨compileNH a, (compileNH a).length, env,
          nhSlots v, [], machineHeap'⟩ ∧
      hStep ((compileFuncs funcs).map
          (List.map CInstr.toH))
        ⟨compileNH a, (compileNH a).length, env,
          nhSlots v, [], machineHeap'⟩ = none ∧
      NHHeapRel heap' machineHeap' ∧ NHHeapWF heap' := by
  obtain ⟨machineHeap', hsteps, hrel', hwf'⟩ :=
    compileNH_preserves env heap machineHeap a v heap'
      hwf hrel hs h (compileNH a) 0 [] []
      (SegH.self _)
  refine ⟨machineHeap', by simpa using hsteps, ?_,
    hrel', hwf'⟩
  simp [hStep]

-- Nested read-back: `[[1, 2], [3]]` get 0, then
-- get 1 of the inner vector, is 2; the inner
-- vectors are heap cells addressed from the outer
-- cell's slots.
example :
    nhEval 100 factFuncs [] []
        (.vecGet
          (.vecGet
            (.vecLit (.vec (.ofV (.ofD (.ofN .int))))
              (.cons
                (.vecLit (.ofV (.ofD (.ofN .int)))
                  (.cons
                    (.ofV (.ofD (.ofN (.ofC
                      (.base (.lit 1))))))
                    (.cons
                      (.ofV (.ofD (.ofN (.ofC
                        (.base (.lit 2))))))
                      .nil)))
                (.cons
                  (.vecLit (.ofV (.ofD (.ofN .int)))
                    (.cons
                      (.ofV (.ofD (.ofN (.ofC
                        (.base (.lit 3))))))
                      .nil))
                  .nil)))
            (.ofV (.ofD (.ofN (.ofC
              (.base (.lit 0)))))))
          (.ofV (.ofD (.ofN (.ofC
            (.base (.lit 1))))))) =
      some (.ofV (.ofD (.ofN (.int 2))),
        [(.ofV (.ofD (.ofN .int)),
          [.ofV (.ofD (.ofN (.int 1))),
            .ofV (.ofD (.ofN (.int 2)))]),
          (.ofV (.ofD (.ofN .int)),
            [.ofV (.ofD (.ofN (.int 3)))]),
          (.vec (.ofV (.ofD (.ofN .int))),
            [.vec (.ofV (.ofD (.ofN .int))) 0,
              .vec (.ofV (.ofD (.ofN .int))) 1])]) := by
  decide

end BackendControl

end XPhageCore
