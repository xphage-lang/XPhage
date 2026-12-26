/- XPhage formal core — AlgoMore: algo stdlib models: quickselect, next permutation, rotate/median, A* reopen.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.AlgoPaths

namespace XPhageCore

/-! ## Algo stdlib: quickselect ∀-theorems

    `algo_kth_smallest` copies the input, then repeatedly
    takes the middle element of the live window as pivot,
    Lomuto-partitions the window around it (the `store`
    scan: everything left of `store` is `< pivot`,
    everything from `store` to the scan point is
    `>= pivot`), and narrows to the side holding `k`,
    returning the pivot when `k == store`.  The model is
    that algorithm read functionally over lists: the
    middle element is the pivot, `lomutoScan` is the
    partition scan over the remaining elements, and the
    recursion narrows to the side holding `k`
    (`quickselect`, fuelled by the element count since
    each step drops at least the pivot).  Proved for
    every list and index (`quickselect_spec`,
    `kthSmallest_spec`): an in-range `k` returns an
    element of the list with at least `k + 1` elements
    `≤` it and at least `length - k` elements `≥` it --
    the counting form of "the result is `sorted[k]`",
    duplicates included -- and the result is `none`
    exactly when `k` is out of range
    (`kthSmallest_eq_none_iff`).  The surface window
    indices and swap order are abstracted away (the
    model's right segment keeps scan order; the surface
    swaps scramble it, which the specification does not
    observe); generic element type is abstracted to
    `Int`, `Vec` to list, and the surface is tied by
    `check_algo_linkage.py` quickselect cases.
    Correctness only: no expected-linear-time claim is
    mechanized.

    Source: Hoare, "Algorithm 65: Find", *Communications
    of the ACM* 4(7), 1961 (quickselect); Lomuto's
    partition scheme as presented in Bentley,
    *Programming Pearls*, 1986.  The model and proofs are
    this project's own; no code copied. -/

namespace AlgoQuickselect

/-- Moving one element to the front across a prefix is a
    permutation (the list form of the surface swap that
    brings the pivot to its store position). -/
theorem perm_cons_middle (a : Int) :
    ∀ l₁ l₂ : List Int,
      List.Perm (l₁ ++ a :: l₂) (a :: (l₁ ++ l₂)) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; exact List.Perm.refl _
  | cons x xs ih =>
      intro l₂
      simp only [List.cons_append]
      exact (List.Perm.cons x (ih l₂)).trans (List.Perm.swap a x (xs ++ l₂))

/-- Lomuto partition scan, functional form: one left-to-right
    pass over the non-pivot elements, collecting those below
    the pivot into the left segment and the rest into the
    right segment -- the invariant the surface loop maintains
    with its `store` index (`work[lo..store] < pivot`,
    `work[store..i] >= pivot`).  Segment order inside each
    side is the scan order here; the surface swaps scramble
    the right segment, which the specification does not
    observe. -/
def lomutoScan (pivot : Int) : List Int → List Int × List Int
  | [] => ([], [])
  | x :: xs =>
      let (lt, ge) := lomutoScan pivot xs
      if x < pivot then (x :: lt, ge) else (lt, x :: ge)

theorem lomutoScan_spec (pivot : Int) :
    ∀ l : List Int,
      List.Perm ((lomutoScan pivot l).1 ++ (lomutoScan pivot l).2) l ∧
      (∀ x ∈ (lomutoScan pivot l).1, x < pivot) ∧
      (∀ x ∈ (lomutoScan pivot l).2, pivot ≤ x) ∧
      (lomutoScan pivot l).1.length + (lomutoScan pivot l).2.length =
        l.length := by
  intro l
  induction l with
  | nil =>
      refine ⟨List.Perm.refl [], ?_, ?_, rfl⟩ <;> simp [lomutoScan]
  | cons x xs ih =>
      obtain ⟨hperm, hlt, hge, hlen⟩ := ih
      by_cases hx : x < pivot
      · have h : lomutoScan pivot (x :: xs) =
            (x :: (lomutoScan pivot xs).1, (lomutoScan pivot xs).2) := by
          simp [lomutoScan, hx]
        rw [h]
        refine ⟨?_, ?_, hge, ?_⟩
        · simp only [List.cons_append]
          exact List.Perm.cons x hperm
        · intro y hy
          cases hy with
          | head => exact hx
          | tail _ hy => exact hlt y hy
        · simp only [List.length_cons]
          omega
      · have h : lomutoScan pivot (x :: xs) =
            ((lomutoScan pivot xs).1, x :: (lomutoScan pivot xs).2) := by
          simp [lomutoScan, hx]
        rw [h]
        refine ⟨?_, hlt, ?_, ?_⟩
        · exact (perm_cons_middle x _ _).trans (List.Perm.cons x hperm)
        · intro y hy
          cases hy with
          | head => omega
          | tail _ hy => exact hge y hy
        · simp only [List.length_cons]
          omega

/-- Quickselect on the middle-element pivot, mirroring
    `algo_kth_smallest`: take the middle element as pivot,
    Lomuto-partition the rest around it, then recurse into
    the side holding index `k` (or return the pivot when
    `k` is exactly the left segment's length -- the surface
    `k == store` exit).  Fuel is the element count; each
    recursion drops at least the pivot. -/
def quickselect : Nat → List Int → Nat → Option Int
  | 0, _, _ => none
  | fuel + 1, l, k =>
      match l[l.length / 2]? with
      | none => none
      | some pivot =>
          let (lt, ge) := lomutoScan pivot (l.eraseIdx (l.length / 2))
          if k < lt.length then quickselect fuel lt k
          else if k = lt.length then some pivot
          else quickselect fuel ge (k - lt.length - 1)

theorem quickselect_succ (fuel : Nat) (l : List Int) (k : Nat)
    (pivot : Int) (hget : l[l.length / 2]? = some pivot) :
    quickselect (fuel + 1) l k =
      (let (lt, ge) := lomutoScan pivot (l.eraseIdx (l.length / 2))
       if k < lt.length then quickselect fuel lt k
       else if k = lt.length then some pivot
       else quickselect fuel ge (k - lt.length - 1)) := by
  simp [quickselect, hget]

/-- The partition step rearranges the whole list: the input
    is a permutation of `lt ++ pivot :: ge`. -/
theorem partition_perm {l : List Int} {pivot : Int}
    (hget : l[l.length / 2]? = some pivot) :
    List.Perm l
      ((lomutoScan pivot (l.eraseIdx (l.length / 2))).1 ++
        pivot :: (lomutoScan pivot (l.eraseIdx (l.length / 2))).2) := by
  obtain ⟨hperm, -, -, -⟩ :=
    lomutoScan_spec pivot (l.eraseIdx (l.length / 2))
  have hmid : l.length / 2 < l.length := by
    by_cases h : l.length / 2 < l.length
    · exact h
    · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget
      exact absurd hget (by simp)
  have hdrop : l.drop (l.length / 2) =
      pivot :: l.drop (l.length / 2 + 1) := by
    cases hd : l.drop (l.length / 2) with
    | nil =>
        rw [List.drop_eq_nil_iff] at hd
        omega
    | cons y ys =>
        have hy : y = pivot := by
          have h1 : (l.drop (l.length / 2))[0]? = some pivot := by
            rw [List.getElem?_drop]
            simpa using hget
          rw [hd] at h1
          exact Option.some.inj h1
        have hys : ys = l.drop (l.length / 2 + 1) := by
          have h2 : (l.drop (l.length / 2)).drop 1 =
              l.drop (l.length / 2 + 1) := by
            rw [List.drop_drop]
          rw [hd] at h2
          simpa using h2
        rw [hy, hys]
  have hsplit : l = l.take (l.length / 2) ++
      pivot :: l.drop (l.length / 2 + 1) := by
    calc l = l.take (l.length / 2) ++ l.drop (l.length / 2) :=
          (List.take_append_drop _ _).symm
      _ = l.take (l.length / 2) ++
            pivot :: l.drop (l.length / 2 + 1) := by rw [hdrop]
  have herase : l.eraseIdx (l.length / 2) =
      l.take (l.length / 2) ++ l.drop (l.length / 2 + 1) :=
    List.eraseIdx_eq_take_drop_succ l _
  have hfront : List.Perm l (pivot :: l.eraseIdx (l.length / 2)) := by
    have h := perm_cons_middle pivot (l.take (l.length / 2))
      (l.drop (l.length / 2 + 1))
    rw [← hsplit, ← herase] at h
    exact h
  have hback : List.Perm (pivot :: l.eraseIdx (l.length / 2))
      ((lomutoScan pivot (l.eraseIdx (l.length / 2))).1 ++
        pivot :: (lomutoScan pivot (l.eraseIdx (l.length / 2))).2) :=
    ((perm_cons_middle pivot _ _).trans
      (List.Perm.cons pivot hperm)).symm
  exact hfront.trans hback

/-- Quickselect correctness for every list and every
    in-range index: the result is an element of the list,
    at least `k + 1` elements are `≤` it and at least
    `length - k` are `≥` it -- the counting form of
    "the result is `sorted[k]`", duplicates included. -/
theorem quickselect_spec :
    ∀ (fuel : Nat) (l : List Int) (k : Nat),
      l.length ≤ fuel → k < l.length →
      ∃ r, quickselect fuel l k = some r ∧ r ∈ l ∧
        k + 1 ≤ List.countP (fun x => decide (x ≤ r)) l ∧
        l.length - k ≤ List.countP (fun x => decide (r ≤ x)) l := by
  intro fuel
  induction fuel with
  | zero =>
      intro l k hlen hk
      omega
  | succ fuel ih =>
      intro l k hlen hk
      have hmid : l.length / 2 < l.length := by omega
      obtain ⟨pivot, hget⟩ : ∃ p, l[l.length / 2]? = some p :=
        ⟨l[l.length / 2], List.getElem?_eq_getElem hmid⟩
      obtain ⟨lt, ge, hscan⟩ :
          ∃ a b, lomutoScan pivot (l.eraseIdx (l.length / 2)) = (a, b) :=
        ⟨_, _, rfl⟩
      obtain ⟨hperm_scan, hlt_bound, hge_bound, hlen_scan⟩ :=
        lomutoScan_spec pivot (l.eraseIdx (l.length / 2))
      rw [hscan] at hperm_scan hlt_bound hge_bound hlen_scan
      simp only [] at hperm_scan hlt_bound hge_bound hlen_scan
      have herase_len : (l.eraseIdx (l.length / 2)).length =
          l.length - 1 := by
        rw [List.length_eraseIdx, if_pos hmid]
      have htotal : lt.length + ge.length + 1 = l.length := by omega
      have hpivot_mem : pivot ∈ l := List.mem_of_getElem? hget
      have hperm := partition_perm hget
      rw [hscan] at hperm
      simp only [] at hperm
      have hcount_le : ∀ r : Int,
          List.countP (fun x => decide (x ≤ r)) l =
            List.countP (fun x => decide (x ≤ r)) lt +
              (if pivot ≤ r then 1 else 0) +
              List.countP (fun x => decide (x ≤ r)) ge := by
        intro r
        rw [hperm.countP_eq, List.countP_append, List.countP_cons]
        by_cases hp : pivot ≤ r <;> simp [hp] <;> omega
      have hcount_ge : ∀ r : Int,
          List.countP (fun x => decide (r ≤ x)) l =
            List.countP (fun x => decide (r ≤ x)) lt +
              (if r ≤ pivot then 1 else 0) +
              List.countP (fun x => decide (r ≤ x)) ge := by
        intro r
        rw [hperm.countP_eq, List.countP_append, List.countP_cons]
        by_cases hp : r ≤ pivot <;> simp [hp] <;> omega
      have hmem_of_lt : ∀ r ∈ lt, r ∈ l := by
        intro r hr
        exact hperm.symm.subset (List.mem_append_left _ hr)
      have hmem_of_ge : ∀ r ∈ ge, r ∈ l := by
        intro r hr
        exact hperm.symm.subset
          (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
      rw [quickselect_succ fuel l k pivot hget, hscan]
      simp only []
      by_cases hklt : k < lt.length
      · rw [if_pos hklt]
        obtain ⟨r, hres, hrmem, hcle, hcge⟩ :=
          ih lt k (by omega) hklt
        have hrp : r < pivot := hlt_bound r hrmem
        have hge_le : List.countP (fun x => decide (x ≤ r)) ge = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hxb := hge_bound x hx
          simp only [decide_eq_true_eq]
          omega
        have hge_ge : List.countP (fun x => decide (r ≤ x)) ge =
            ge.length := by
          rw [List.countP_eq_length]
          intro x hx
          have hxb := hge_bound x hx
          simp only [decide_eq_true_eq]
          omega
        refine ⟨r, hres, hmem_of_lt r hrmem, ?_, ?_⟩
        · rw [hcount_le r, hge_le, if_neg (by omega)]
          omega
        · rw [hcount_ge r, hge_ge, if_pos (by omega)]
          omega
      · by_cases hkeq : k = lt.length
        · rw [if_neg hklt, if_pos hkeq]
          have hlt_le : List.countP (fun x => decide (x ≤ pivot)) lt =
              lt.length := by
            rw [List.countP_eq_length]
            intro x hx
            have hxb := hlt_bound x hx
            simp only [decide_eq_true_eq]
            omega
          have hge_ge : List.countP (fun x => decide (pivot ≤ x)) ge =
              ge.length := by
            rw [List.countP_eq_length]
            intro x hx
            have hxb := hge_bound x hx
            simp only [decide_eq_true_eq]
            exact hxb
          have hlt_ge : List.countP (fun x => decide (pivot ≤ x)) lt = 0 := by
            rw [List.countP_eq_zero]
            intro x hx
            have hxb := hlt_bound x hx
            simp only [decide_eq_true_eq]
            omega
          refine ⟨pivot, rfl, hpivot_mem, ?_, ?_⟩
          · rw [hcount_le pivot, hlt_le, if_pos (by omega : pivot ≤ pivot)]
            omega
          · rw [hcount_ge pivot, hlt_ge, hge_ge,
              if_pos (by omega : pivot ≤ pivot)]
            omega
        · rw [if_neg hklt, if_neg hkeq]
          have hkge : k - lt.length - 1 < ge.length := by omega
          obtain ⟨r, hres, hrmem, hcle, hcge⟩ :=
            ih ge (k - lt.length - 1) (by omega) hkge
          have hrp : pivot ≤ r := hge_bound r hrmem
          have hlt_le : List.countP (fun x => decide (x ≤ r)) lt =
              lt.length := by
            rw [List.countP_eq_length]
            intro x hx
            have hxb := hlt_bound x hx
            simp only [decide_eq_true_eq]
            omega
          have hlt_ge : List.countP (fun x => decide (r ≤ x)) lt = 0 := by
            rw [List.countP_eq_zero]
            intro x hx
            have hxb := hlt_bound x hx
            simp only [decide_eq_true_eq]
            omega
          refine ⟨r, hres, hmem_of_ge r hrmem, ?_, ?_⟩
          · rw [hcount_le r, hlt_le, if_pos hrp]
            omega
          · rw [hcount_ge r, hlt_ge]
            split <;> omega

/-- The surface shape: `algo_kth_smallest` takes an `int`
    index and returns `None` out of range. -/
def kthSmallest (l : List Int) (k : Int) : Option Int :=
  if 0 ≤ k ∧ k < l.length then quickselect l.length l k.toNat
  else none

theorem kthSmallest_spec {l : List Int} {k : Int}
    (hk0 : 0 ≤ k) (hk1 : k < l.length) :
    ∃ r, kthSmallest l k = some r ∧ r ∈ l ∧
      k.toNat + 1 ≤ List.countP (fun x => decide (x ≤ r)) l ∧
      l.length - k.toNat ≤ List.countP (fun x => decide (r ≤ x)) l := by
  have hkn : k.toNat < l.length := by
    rw [Int.toNat_lt (by omega)]
    exact hk1
  obtain ⟨r, hres, hrmem, hcle, hcge⟩ :=
    quickselect_spec l.length l k.toNat (Nat.le_refl _) hkn
  exact ⟨r, by simp [kthSmallest, hk0, hk1, hres], hrmem, hcle, hcge⟩

theorem kthSmallest_eq_none_iff {l : List Int} {k : Int} :
    kthSmallest l k = none ↔ k < 0 ∨ (l.length : Int) ≤ k := by
  constructor
  · intro h
    by_cases hk0 : 0 ≤ k
    · by_cases hk1 : k < (l.length : Int)
      · obtain ⟨r, hres, -⟩ := kthSmallest_spec hk0 hk1
        rw [h] at hres
        simp at hres
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · intro h
    unfold kthSmallest
    rw [if_neg]
    intro hcon
    cases h with
    | inl h => omega
    | inr h => omega

example : kthSmallest [5, 1, 4, 1, 3] 0 = some 1 := by decide
example : kthSmallest [5, 1, 4, 1, 3] 2 = some 3 := by decide
example : kthSmallest [5, 1, 4, 1, 3] 4 = some 5 := by decide
example : kthSmallest [5, 1, 4, 1, 3] 5 = none := by decide
example : kthSmallest [5, 1, 4, 1, 3] (-1) = none := by decide
example : kthSmallest ([] : List Int) 0 = none := by decide
example : kthSmallest [2, 2, 2] 1 = some 2 := by decide
example : kthSmallest [-2, 0, -5, 3] 1 = some (-2) := by decide

end AlgoQuickselect

/-! ## Algo stdlib: next permutation ∀-theorems

    `algo_next_permutation_int` scans from the right for
    the pivot (the rightmost ascent), swaps it with the
    least greater element to its right, and reverses the
    suffix after it; when there is no pivot the list is
    descending and it resets to ascending, returning
    `false`.  The model reads that scan from the right
    functionally (`nextPermStep`): advance the suffix if
    it can advance; otherwise the suffix is descending,
    so the head swaps with its least greater element in
    the suffix (`leastGreater`, the surface `j` scan) and
    the remaining elements go in ascending order (the
    surface reversal of the still-descending suffix,
    here the already-proved heap sort).  Lexicographic
    order is the inductive `LexLt`.  Proved for every
    list (`nextPermutation_spec`): the output is always
    a permutation of the input; on `true` it is
    lexicographically greater and immediate -- no
    permutation of the input lies strictly between --
    and on `false` the input is descending (pairwise
    `≥`) and the output ascending (pairwise `≤`).  The
    immediacy proof rests on the two extremal facts
    `lexLt_desc_max` / `lexLt_asc_min`: a descending
    list is maximal and an ascending list minimal among
    their permutations.  In-place mutation and `Vec`
    layout are abstracted to list values; the surface
    is tied by `check_algo_linkage.py` next-permutation
    cases.

    Sources: Narayana Pandita, *Ganita Kaumudi*, 1356
    (the next-permutation algorithm); Knuth, TAoCP
    vol. 4A, §7.2.1.2 (lexicographic generation).  The
    model and proofs are this project's own; no code
    copied. -/

namespace AlgoNextPerm

open AlgoHeapDrain

/-- Ascending sort, the already-proved heap sort: the
    surface `algo_sort` the false branch resets with, and
    the ascending form of the reversed descending suffix
    in the pivot step. -/
def sortAsc (l : List Int) : List Int := heapSortDir false l

theorem sortAsc_spec (l : List Int) :
    (sortAsc l).Pairwise (· ≤ ·) ∧ List.Perm (sortAsc l) l ∧
    (sortAsc l).length = l.length :=
  heapSort_spec

/-- Lexicographic order on lists, the order
    `algo_next_permutation_int` advances in. -/
inductive LexLt : List Int → List Int → Prop
  | head {a b : Int} {l l' : List Int} : a < b → LexLt (a :: l) (b :: l')
  | tail {a : Int} {l l' : List Int} : LexLt l l' → LexLt (a :: l) (a :: l')

theorem lexLt_cons_inv {a b : Int} {l l' : List Int}
    (h : LexLt (a :: l) (b :: l')) :
    a < b ∨ (a = b ∧ LexLt l l') := by
  cases h with
  | head h => exact Or.inl h
  | tail h => exact Or.inr ⟨rfl, h⟩

/-- A descending list is lexicographically maximal among
    its permutations: nothing permuting it is greater. -/
theorem lexLt_desc_max :
    ∀ {l m : List Int}, l.Pairwise (fun a b => b ≤ a) →
      List.Perm m l → ¬ LexLt l m := by
  intro l
  induction l with
  | nil =>
      intro m _ _ h
      cases h
  | cons a xs ih =>
      intro m hdesc hperm hlex
      cases m with
      | nil =>
          have := hperm.length_eq
          simp at this
      | cons b ys =>
          obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdesc
          by_cases hab : a = b
          · subst hab
            have hperm' : List.Perm ys xs := List.Perm.cons_inv hperm
            have hlex' : LexLt xs ys := by
              cases lexLt_cons_inv hlex with
              | inl h => omega
              | inr h => exact h.2
            exact ih htail hperm' hlex'
          · have hbmem : b ∈ a :: xs := hperm.subset (by simp)
            have hbxs : b ∈ xs := by
              cases hbmem with
              | head => exact absurd rfl hab
              | tail _ h => exact h
            have hba : b ≤ a := hhead b hbxs
            cases lexLt_cons_inv hlex with
            | inl h => omega
            | inr h => exact hab h.1

/-- An ascending list is lexicographically minimal among
    its permutations. -/
theorem lexLt_asc_min :
    ∀ {l m : List Int}, l.Pairwise (· ≤ ·) →
      List.Perm m l → ¬ LexLt m l := by
  intro l
  induction l with
  | nil =>
      intro m _ _ h
      cases m with
      | nil => cases h
      | cons b ys => cases h
  | cons a xs ih =>
      intro m hasc hperm hlex
      cases m with
      | nil =>
          have := hperm.length_eq
          simp at this
      | cons b ys =>
          obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hasc
          by_cases hab : b = a
          · subst hab
            have hperm' : List.Perm ys xs := List.Perm.cons_inv hperm
            have hlex' : LexLt ys xs := by
              cases lexLt_cons_inv hlex with
              | inl h => omega
              | inr h => exact h.2
            exact ih htail hperm' hlex'
          · have hbmem : b ∈ a :: xs := hperm.subset (by simp)
            have hbxs : b ∈ xs := by
              cases hbmem with
              | head => exact absurd rfl hab
              | tail _ h => exact h
            have hab' : a ≤ b := hhead b hbxs
            cases lexLt_cons_inv hlex with
            | inl h => omega
            | inr h => exact hab h.1

/-- The least element of the list strictly greater than
    `x` -- the successor the surface `j` scan finds from
    the right of the descending suffix. -/
def leastGreater (x : Int) : List Int → Option Int
  | [] => none
  | y :: ys =>
      match leastGreater x ys with
      | none => if x < y then some y else none
      | some z => if x < y then some (min y z) else some z

theorem leastGreater_some {x : Int} :
    ∀ (l : List Int) (z : Int), leastGreater x l = some z →
      z ∈ l ∧ x < z ∧ ∀ w ∈ l, x < w → z ≤ w := by
  intro l
  induction l with
  | nil =>
      intro z h
      simp [leastGreater] at h
  | cons y ys ih =>
      intro z h
      cases hrec : leastGreater x ys with
      | none =>
          have hnone : ∀ w ∈ ys, ¬ x < w := by
            intro w hw hxw
            -- leastGreater none is handled by the companion
            -- lemma below; inline the contrapositive here
            have := leastGreater_none_aux hrec w hw
            exact this hxw
          simp only [leastGreater, hrec] at h
          by_cases hxy : x < y
          · rw [if_pos hxy] at h
            have hz : z = y := (Option.some.inj h).symm
            rw [hz]
            refine ⟨by simp, hxy, ?_⟩
            intro w hw hxw
            cases hw with
            | head => omega
            | tail _ hw => exact absurd hxw (hnone w hw)
          · rw [if_neg hxy] at h
            simp at h
      | some z' =>
          obtain ⟨hz'mem, hxz', hz'min⟩ := ih z' hrec
          simp only [leastGreater, hrec] at h
          by_cases hxy : x < y
          · rw [if_pos hxy] at h
            have hz : z = min y z' := (Option.some.inj h).symm
            rw [hz]
            refine ⟨?_, by omega, ?_⟩
            · by_cases hmin : min y z' = y
              · rw [hmin]; simp
              · have : min y z' = z' := by omega
                rw [this]; simp [hz'mem]
            · intro w hw hxw
              cases hw with
              | head => omega
              | tail _ hw =>
                  have := hz'min w hw hxw
                  omega
          · rw [if_neg hxy] at h
            have hz : z = z' := (Option.some.inj h).symm
            rw [hz]
            refine ⟨by simp [hz'mem], hxz', ?_⟩
            intro w hw hxw
            cases hw with
            | head => omega
            | tail _ hw => exact hz'min w hw hxw
where
  leastGreater_none_aux {x : Int} :
      ∀ {l : List Int}, leastGreater x l = none →
        ∀ w ∈ l, ¬ x < w := by
    intro l
    induction l with
    | nil => intro _ w hw; simp at hw
    | cons y ys ih =>
        intro h w hw
        cases hrec : leastGreater x ys with
        | none =>
            simp only [leastGreater, hrec] at h
            by_cases hxy : x < y
            · rw [if_pos hxy] at h
              simp at h
            · cases hw with
              | head => exact hxy
              | tail _ hw => exact ih hrec w hw
        | some z' =>
            simp only [leastGreater, hrec] at h
            by_cases hxy : x < y
            · rw [if_pos hxy] at h
              simp at h
            · rw [if_neg hxy] at h
              simp at h

theorem leastGreater_none {x : Int} {l : List Int}
    (h : leastGreater x l = none) : ∀ w ∈ l, ¬ x < w :=
  leastGreater_some.leastGreater_none_aux h

/-- Erasing one occurrence and putting it back at the
    front is a permutation. -/
theorem perm_cons_erase {a : Int} :
    ∀ {l : List Int}, a ∈ l → List.Perm (a :: l.erase a) l := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
      intro h
      by_cases hax : a = x
      · subst hax
        simp [List.erase_cons_head]
      · have haxs : a ∈ xs := by
          cases h with
          | head => exact absurd rfl hax
          | tail _ h => exact h
        have herase : (x :: xs).erase a = x :: xs.erase a := by
          have hxa : ¬ x = a := fun h => hax h.symm
          simp [hxa]
        rw [herase]
        exact (List.Perm.swap x a (xs.erase a)).trans
          (List.Perm.cons x (ih haxs))

/-- The next-permutation step, read from the right like
    the surface pivot scan: advance the suffix if it can
    advance; otherwise the suffix is descending, so swap
    the head with its least greater element in the suffix
    (the surface `j` scan) and put the remaining elements
    in ascending order (the surface reversal of the
    still-descending suffix).  `none` exactly when the
    whole list is descending. -/
def nextPermStep : List Int → Option (List Int)
  | [] => none
  | x :: xs =>
      match nextPermStep xs with
      | some ys => some (x :: ys)
      | none =>
          match leastGreater x xs with
          | none => none
          | some y => some (y :: sortAsc ((x :: xs).erase y))

theorem nextPermStep_spec :
    ∀ l : List Int,
      (∀ ys, nextPermStep l = some ys →
        List.Perm ys l ∧ LexLt l ys ∧
        ∀ m, List.Perm m l → LexLt l m → ¬ LexLt m ys) ∧
      (nextPermStep l = none → l.Pairwise (fun a b => b ≤ a)) := by
  intro l
  induction l with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro ys h
        simp [nextPermStep] at h
      · intro _
        exact List.Pairwise.nil
  | cons x xs ih =>
      obtain ⟨ih_some, ih_none⟩ := ih
      cases hstep : nextPermStep xs with
      | some ys =>
          have hcons : nextPermStep (x :: xs) = some (x :: ys) := by
            simp [nextPermStep, hstep]
          obtain ⟨hperm, hlex, himm⟩ := ih_some ys hstep
          refine ⟨?_, ?_⟩
          · intro zs h
            rw [hcons] at h
            have hz : zs = x :: ys := (Option.some.inj h).symm
            subst hz
            refine ⟨List.Perm.cons x hperm, LexLt.tail hlex, ?_⟩
            intro m hmperm hmlex hcontra
            cases m with
            | nil =>
                have := hmperm.length_eq
                simp at this
            | cons b ys' =>
                cases lexLt_cons_inv hmlex with
                | inl hxb =>
                    cases lexLt_cons_inv hcontra with
                    | inl h => omega
                    | inr h => omega
                | inr h =>
                    obtain ⟨hxb, hlex'⟩ := h
                    subst hxb
                    have hmperm' : List.Perm ys' xs :=
                      List.Perm.cons_inv hmperm
                    have hcontra' : LexLt ys' ys := by
                      cases lexLt_cons_inv hcontra with
                      | inl h => omega
                      | inr h => exact h.2
                    exact himm ys' hmperm' hlex' hcontra'
          · intro h
            rw [hcons] at h
            simp at h
      | none =>
          have hxs_desc : xs.Pairwise (fun a b => b ≤ a) :=
            ih_none hstep
          cases hlg : leastGreater x xs with
          | none =>
              have hcons : nextPermStep (x :: xs) = none := by
                simp [nextPermStep, hstep, hlg]
              refine ⟨?_, ?_⟩
              · intro zs h
                rw [hcons] at h
                simp at h
              · intro _
                rw [List.pairwise_cons]
                refine ⟨?_, hxs_desc⟩
                intro w hw
                have := leastGreater_none hlg w hw
                omega
          | some y =>
              obtain ⟨hymem, hxy, hymin⟩ := leastGreater_some xs y hlg
              have hcons : nextPermStep (x :: xs) =
                  some (y :: sortAsc ((x :: xs).erase y)) := by
                simp [nextPermStep, hstep, hlg]
              obtain ⟨hsort_pair, hsort_perm, -⟩ :=
                sortAsc_spec ((x :: xs).erase y)
              have hperm_out :
                  List.Perm (y :: sortAsc ((x :: xs).erase y))
                    (x :: xs) :=
                (List.Perm.cons y hsort_perm).trans
                  (perm_cons_erase (List.mem_cons_of_mem x hymem))
              refine ⟨?_, ?_⟩
              · intro zs h
                rw [hcons] at h
                have hz : zs = y :: sortAsc ((x :: xs).erase y) :=
                  (Option.some.inj h).symm
                subst hz
                refine ⟨hperm_out, LexLt.head hxy, ?_⟩
                intro m hmperm hmlex hcontra
                cases m with
                | nil =>
                    have := hmperm.length_eq
                    simp at this
                | cons b ys' =>
                    cases lexLt_cons_inv hmlex with
                    | inl hxb =>
                        have hbmem : b ∈ x :: xs :=
                          hmperm.subset (by simp)
                        have hbxs : b ∈ xs := by
                          cases hbmem with
                          | head => omega
                          | tail _ h => exact h
                        have hyb : y ≤ b := hymin b hbxs hxb
                        cases lexLt_cons_inv hcontra with
                        | inl h => omega
                        | inr h =>
                            obtain ⟨hby, hlex'⟩ := h
                            subst hby
                            have hmperm' :
                                List.Perm ys'
                                  (sortAsc ((x :: xs).erase b)) :=
                              List.Perm.cons_inv
                                (hmperm.trans hperm_out.symm)
                            exact lexLt_asc_min hsort_pair
                              hmperm' hlex'
                    | inr h =>
                        obtain ⟨hxb, hlex'⟩ := h
                        subst hxb
                        have hmperm' : List.Perm ys' xs :=
                          List.Perm.cons_inv hmperm
                        exact lexLt_desc_max hxs_desc hmperm' hlex'
              · intro h
                rw [hcons] at h
                simp at h

/-- The surface shape: `algo_next_permutation_int`
    returns `true` with the next permutation, or `false`
    with the list reset to ascending. -/
def nextPermutation (l : List Int) : Bool × List Int :=
  match nextPermStep l with
  | some ys => (true, ys)
  | none => (false, sortAsc l)

theorem nextPermutation_spec (l : List Int) :
    List.Perm (nextPermutation l).2 l ∧
    ((nextPermutation l).1 = true →
      LexLt l (nextPermutation l).2 ∧
      ∀ m, List.Perm m l → LexLt l m →
        ¬ LexLt m (nextPermutation l).2) ∧
    ((nextPermutation l).1 = false →
      l.Pairwise (fun a b => b ≤ a) ∧
      (nextPermutation l).2.Pairwise (· ≤ ·)) := by
  obtain ⟨hsome, hnone⟩ := nextPermStep_spec l
  cases hstep : nextPermStep l with
  | some ys =>
      have hnp : nextPermutation l = (true, ys) := by
        simp [nextPermutation, hstep]
      obtain ⟨hperm, hlex, himm⟩ := hsome ys hstep
      rw [hnp]
      exact ⟨hperm, fun _ => ⟨hlex, himm⟩, fun h => by simp at h⟩
  | none =>
      have hnp : nextPermutation l = (false, sortAsc l) := by
        simp [nextPermutation, hstep]
      obtain ⟨hsort_pair, hsort_perm, -⟩ := sortAsc_spec l
      rw [hnp]
      exact ⟨hsort_perm, fun h => by simp at h,
        fun _ => ⟨hnone hstep, hsort_pair⟩⟩


example : nextPermutation [1, 2, 3] = (true, [1, 3, 2]) := by decide
example : nextPermutation [1, 3, 2] = (true, [2, 1, 3]) := by decide
example : nextPermutation [3, 2, 1] = (false, [1, 2, 3]) := by decide
example : nextPermutation [1, 1, 2] = (true, [1, 2, 1]) := by decide
example : nextPermutation [2, 1, 1] = (false, [1, 1, 2]) := by decide
example : nextPermutation ([] : List Int) = (false, []) := by decide
example : nextPermutation [7] = (false, [7]) := by decide

end AlgoNextPerm

/-! ## Algo stdlib: rotate and median ∀-theorems

    `algo_rotate_left` copies the input rotated left by
    `k` positions, `k` wrapping modulo the length and
    negative `k` rotating right; `algo_median_int`
    sorts and returns the middle element (odd length)
    or the mean of the two middle elements (even
    length) as a float, `None` on empty.  The rotate
    model is `drop shift ++ take shift` at the wrapped
    shift (`rotateLeft`), proved for every list and
    shift: length preserved, a permutation of the
    input, rotation by `0` and by the length the
    identity, and composition -- rotating by `a` then
    by `b` is rotating by `a + b`
    (`rotateLeft_add`, through the index form
    `rotateLeftNat_get`).  The median model is the
    exact rational value (`medianInt` over the
    already-proved heap sort; the surface float cast
    can round for very large inputs, the model does
    not), proved `none` exactly on the empty list
    (`medianInt_eq_none_iff`) and otherwise the sorted
    middle / mean of middles with at most half the
    elements strictly on either side
    (`medianInt_spec`).  Generic element type and `Vec`
    layout are abstracted to `Int` lists, pinned by
    `check_algo_linkage.py` rotate/median cases.

    Sources: Bentley, *Programming Pearls*, 1986,
    §2.3 (rotation by reversal / juggling; the
    drop-take form here is the same cyclic shift);
    Knuth, TAoCP vol. 3, §5.3.3 (order statistics and
    the median).  The model and proofs are this
    project's own; no code copied. -/

namespace AlgoRotateMedian

open AlgoNextPerm

/-- Left rotation by a natural shift: the surface loop
    pushes `v[(i + shift) % len]` for each `i`, which is
    `drop shift ++ take shift`. -/
def rotateLeftNat (l : List Int) (s : Nat) : List Int :=
  l.drop s ++ l.take s

theorem rotateLeftNat_length (l : List Int) (s : Nat) :
    (rotateLeftNat l s).length = l.length := by
  simp [rotateLeftNat, List.length_append, List.length_drop,
    List.length_take]
  omega

theorem rotateLeftNat_perm (l : List Int) (s : Nat) :
    List.Perm (rotateLeftNat l s) l := by
  unfold rotateLeftNat
  exact List.perm_append_comm.trans (by
    rw [List.take_append_drop])

theorem rotateLeftNat_zero (l : List Int) :
    rotateLeftNat l 0 = l := by
  simp [rotateLeftNat]

theorem rotateLeftNat_get {l : List Int} {s i : Nat}
    (hs : s ≤ l.length) (hi : i < l.length) :
    (rotateLeftNat l s)[i]'(by
      rw [rotateLeftNat_length]; exact hi) =
      l[(i + s) % l.length]'(Nat.mod_lt _ (by omega)) := by
  unfold rotateLeftNat
  rw [List.getElem_append]
  by_cases hcase : i < (l.drop s).length
  · rw [dif_pos hcase, List.getElem_drop]
    have hmod : (i + s) % l.length = s + i := by
      rw [List.length_drop] at hcase
      have hlt : i + s < l.length := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    congr 1
    exact hmod.symm
  · rw [dif_neg hcase, List.getElem_take]
    have hmod : (i + s) % l.length = i - (l.length - s) := by
      rw [List.length_drop] at hcase
      have h1 : (i + s) % l.length = i + s - l.length := by
        rw [Nat.mod_eq_sub_mod (show l.length ≤ i + s by omega)]
        exact Nat.mod_eq_of_lt (show i + s - l.length < l.length by omega)
      omega
    congr 1
    rw [List.length_drop]
    exact hmod.symm

theorem rotateLeftNat_add {l : List Int} {s t : Nat}
    (hs : s < l.length) (ht : t < l.length) :
    rotateLeftNat (rotateLeftNat l s) t =
      rotateLeftNat l ((s + t) % l.length) := by
  have hlen1 : (rotateLeftNat l s).length = l.length :=
    rotateLeftNat_length l s
  apply List.ext_getElem
  · rw [rotateLeftNat_length, rotateLeftNat_length,
      rotateLeftNat_length]
  · intro i h1 h2
    have hi : i < l.length := by
      have := h1
      rw [rotateLeftNat_length, rotateLeftNat_length] at this
      exact this
    have hleft : (rotateLeftNat (rotateLeftNat l s) t)[i] =
        l[((i + t) % l.length + s) % l.length]'
          (Nat.mod_lt _ (by omega)) := by
      rw [rotateLeftNat_get (l := rotateLeftNat l s) (s := t) (i := i)
        (by rw [hlen1]; omega) (by rw [hlen1]; exact hi)]
      simp only [hlen1]
      exact rotateLeftNat_get (by omega) (Nat.mod_lt _ (by omega))
    have hright : (rotateLeftNat l ((s + t) % l.length))[i] =
        l[(i + (s + t) % l.length) % l.length]'
          (Nat.mod_lt _ (by omega)) :=
      rotateLeftNat_get
        (by have := Nat.mod_lt (s + t) (show 0 < l.length by omega)
            omega) hi
    rw [hleft, hright]
    congr 1
    have e1 : ((i + t) % l.length + s) % l.length =
        (i + t + s) % l.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have e2 : (i + (s + t) % l.length) % l.length =
        (i + (s + t)) % l.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [e1, e2]
    congr 1
    omega

/-- The surface shape: `algo_rotate_left` wraps `k`
    modulo the length (negative `k` rotates right) and
    returns the empty list on empty input. -/
def rotateLeft (l : List Int) (k : Int) : List Int :=
  if l = [] then []
  else rotateLeftNat l (k % (l.length : Int)).toNat

theorem rotateLeft_length (l : List Int) (k : Int) :
    (rotateLeft l k).length = l.length := by
  unfold rotateLeft
  by_cases h : l = []
  · rw [if_pos h, h]
  · rw [if_neg h, rotateLeftNat_length]

theorem rotateLeft_perm (l : List Int) (k : Int) :
    List.Perm (rotateLeft l k) l := by
  unfold rotateLeft
  by_cases h : l = []
  · rw [if_pos h, h]
  · rw [if_neg h]
    exact rotateLeftNat_perm l _

theorem rotateLeft_zero (l : List Int) :
    rotateLeft l 0 = l := by
  unfold rotateLeft
  by_cases h : l = []
  · rw [if_pos h, h]
  · rw [if_neg h]
    simp [rotateLeftNat_zero]

theorem rotateLeft_of_length (l : List Int) :
    rotateLeft l (l.length : Int) = l := by
  unfold rotateLeft
  by_cases h : l = []
  · rw [if_pos h, h]
  · rw [if_neg h]
    have hlen : (l.length : Int) ≠ 0 := by
      simp [List.length_eq_zero_iff, h]
    rw [Int.emod_self]
    exact rotateLeftNat_zero l

theorem shift_lt {l : List Int} (h : l ≠ []) (k : Int) :
    (k % (l.length : Int)).toNat < l.length := by
  have hlen : (0 : Int) < l.length := by
    have : 0 < l.length := by
      cases l with
      | nil => exact absurd rfl h
      | cons x xs => simp
    omega
  have h1 : 0 ≤ k % (l.length : Int) :=
    Int.emod_nonneg k (by omega)
  have h2 : k % (l.length : Int) < (l.length : Int) := by
    have := Int.emod_lt k (show (l.length : Int) ≠ 0 by omega)
    simpa using this
  omega

theorem rotateLeft_add (l : List Int) (a b : Int) :
    rotateLeft (rotateLeft l a) b = rotateLeft l (a + b) := by
  by_cases h : l = []
  · subst h
    simp [rotateLeft]
  · have hlen : (rotateLeft l a).length = l.length :=
      rotateLeft_length l a
    have hne : rotateLeft l a ≠ [] := by
      intro hcontra
      have : (rotateLeft l a).length = 0 := by rw [hcontra]; rfl
      rw [hlen] at this
      exact h (List.length_eq_zero_iff.mp this)
    have hstep : rotateLeft (rotateLeft l a) b =
        rotateLeftNat (rotateLeft l a) (b % (l.length : Int)).toNat := by
      rw [show rotateLeft (rotateLeft l a) b =
          (if rotateLeft l a = [] then []
           else rotateLeftNat (rotateLeft l a)
             (b % ((rotateLeft l a).length : Int)).toNat) from rfl,
        if_neg hne, hlen]
    have hinner : rotateLeft l a =
        rotateLeftNat l (a % (l.length : Int)).toNat := by
      rw [show rotateLeft l a =
          (if l = [] then []
           else rotateLeftNat l (a % (l.length : Int)).toNat) from rfl,
        if_neg h]
    have hrhs : rotateLeft l (a + b) =
        rotateLeftNat l ((a + b) % (l.length : Int)).toNat := by
      rw [show rotateLeft l (a + b) =
          (if l = [] then []
           else rotateLeftNat l ((a + b) % (l.length : Int)).toNat)
          from rfl, if_neg h]
    rw [hstep, hinner, hrhs,
      rotateLeftNat_add (shift_lt h a) (shift_lt h b)]
    congr 1
    -- the wrapped shifts add modulo the length
    have hA : ((a % (l.length : Int)).toNat : Int) =
        a % (l.length : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg a (by
        have : (0 : Int) < l.length := by
          have hpos : 0 < l.length := by
            cases l with
            | nil => exact absurd rfl h
            | cons x xs => simp
          omega
        omega))
    have hB : ((b % (l.length : Int)).toNat : Int) =
        b % (l.length : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg b (by
        have : (0 : Int) < l.length := by
          have hpos : 0 < l.length := by
            cases l with
            | nil => exact absurd rfl h
            | cons x xs => simp
          omega
        omega))
    have hsum : (((a % (l.length : Int)).toNat +
        (b % (l.length : Int)).toNat) % l.length : Int) =
        (a + b) % (l.length : Int) := by
      rw [Int.add_emod]
      simp [hA, hB]
    have hto := congrArg Int.toNat hsum
    exact hto

/-- In a sorted list, fewer than `i + 1` elements lie
    strictly below the element at index `i`: they all sit
    in the prefix before it. -/
theorem countP_lt_le_of_sorted {s : List Int}
    (hsorted : s.Pairwise (· ≤ ·)) {i : Nat} (hi : i < s.length) :
    List.countP (fun x => decide (x < s[i])) s ≤ i := by
  have hsplit : s = s.take i ++ s.drop i :=
    (List.take_append_drop i s).symm
  have hdrop0 : List.countP (fun x => decide (x < s[i])) (s.drop i) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop] at htx
    have hle : s[i] ≤ x := by
      rw [← htx]
      by_cases hti : t = 0
      · subst hti
        simp
      · exact List.Pairwise.rel_getElem_of_lt hi _ hsorted (by omega)
    simp only [decide_eq_true_eq]
    omega
  have htake : List.countP (fun x => decide (x < s[i])) (s.take i) ≤ i := by
    have h1 := List.countP_le_length (p := fun x => decide (x < s[i]))
      (l := s.take i)
    rw [List.length_take] at h1
    omega
  calc List.countP (fun x => decide (x < s[i])) s
      = List.countP (fun x => decide (x < s[i])) (s.take i) +
          List.countP (fun x => decide (x < s[i])) (s.drop i) := by
        rw [congrArg (List.countP (fun x => decide (x < s[i]))) hsplit,
          List.countP_append]
    _ ≤ i := by omega

/-- Dually, at most `length - i - 1` elements lie
    strictly above the element at index `i`. -/
theorem countP_gt_le_of_sorted {s : List Int}
    (hsorted : s.Pairwise (· ≤ ·)) {i : Nat} (hi : i < s.length) :
    List.countP (fun x => decide (s[i] < x)) s ≤
      s.length - i - 1 := by
  have hsplit : s = s.take (i + 1) ++ s.drop (i + 1) :=
    (List.take_append_drop (i + 1) s).symm
  have htake0 :
      List.countP (fun x => decide (s[i] < x)) (s.take (i + 1)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take] at htx
    have hlen_take : (s.take (i + 1)).length = i + 1 := by
      rw [List.length_take]
      omega
    have hle : x ≤ s[i] := by
      rw [← htx]
      by_cases hti : t = i
      · subst hti
        omega
      · exact List.Pairwise.rel_getElem_of_lt _ hi hsorted (by omega)
    simp only [decide_eq_true_eq]
    omega
  have hdrop : List.countP (fun x => decide (s[i] < x)) (s.drop (i + 1)) ≤
      s.length - i - 1 := by
    have h1 := List.countP_le_length (p := fun x => decide (s[i] < x))
      (l := s.drop (i + 1))
    rw [List.length_drop] at h1
    omega
  calc List.countP (fun x => decide (s[i] < x)) s
      = List.countP (fun x => decide (s[i] < x)) (s.take (i + 1)) +
          List.countP (fun x => decide (s[i] < x)) (s.drop (i + 1)) := by
        rw [congrArg (List.countP (fun x => decide (s[i] < x))) hsplit,
          List.countP_append]
    _ ≤ s.length - i - 1 := by omega

/-- Counting transfers across a permutation. -/
theorem countP_le_of_perm {s l : List Int} (hperm : List.Perm s l)
    {p : Int → Bool} {n : Nat}
    (h : List.countP p s ≤ n) : List.countP p l ≤ n := by
  rwa [hperm.countP_eq] at h

/-- The median as an exact rational: the middle element
    of the sorted list for odd length, the mean of the
    two middle elements for even length, `none` on
    empty.  The surface returns a float cast of the same
    value, which can round for very large inputs; the
    model is the exact value. -/
def medianInt (l : List Int) : Option Rat :=
  if l = [] then none
  else
    let s := sortAsc l
    if s.length % 2 = 1 then
      some ((s[s.length / 2]?.getD 0 : Int) : Rat)
    else
      some (((s[s.length / 2 - 1]?.getD 0 +
        s[s.length / 2]?.getD 0 : Int) : Rat) / 2)

theorem medianInt_eq_none_iff {l : List Int} :
    medianInt l = none ↔ l = [] := by
  unfold medianInt
  by_cases h : l = []
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro hcontra
      simp only [] at hcontra
      split at hcontra <;> simp at hcontra
    · intro hcontra
      exact absurd hcontra h

theorem medianInt_spec {l : List Int} (h : l ≠ []) :
    ∃ s, List.Perm s l ∧ s.Pairwise (· ≤ ·) ∧
      s.length = l.length ∧
      ((l.length % 2 = 1 ∧
        ∃ a, a ∈ l ∧ s[l.length / 2]? = some a ∧
          medianInt l = some (a : Rat) ∧
          List.countP (fun x => decide (x < a)) l ≤ l.length / 2 ∧
          List.countP (fun x => decide (a < x)) l ≤ l.length / 2) ∨
       (l.length % 2 = 0 ∧
        ∃ a b, a ∈ l ∧ b ∈ l ∧ a ≤ b ∧
          s[l.length / 2 - 1]? = some a ∧
          s[l.length / 2]? = some b ∧
          medianInt l = some (((a + b : Int) : Rat) / 2) ∧
          List.countP (fun x => decide (x < a)) l ≤ l.length / 2 ∧
          List.countP (fun x => decide (b < x)) l ≤ l.length / 2)) := by
  obtain ⟨hsorted, hperm, hlen⟩ := sortAsc_spec l
  have hpos : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl h
    | cons x xs => simp
  have hmid : l.length / 2 < l.length := by omega
  refine ⟨sortAsc l, hperm, hsorted, hlen, ?_⟩
  by_cases hodd : l.length % 2 = 1
  · left
    refine ⟨hodd, (sortAsc l)[l.length / 2]'(by omega), ?_, ?_, ?_, ?_, ?_⟩
    · exact hperm.subset (List.getElem_mem _)
    · rw [List.getElem?_eq_getElem]
    · unfold medianInt
      rw [if_neg h]
      simp only []
      have hodd' : (sortAsc l).length % 2 = 1 := by omega
      have hidx : (sortAsc l).length / 2 = l.length / 2 := by omega
      rw [if_pos hodd', hidx,
        List.getElem?_eq_getElem (show l.length / 2 < (sortAsc l).length by omega)]
      simp
    · exact countP_le_of_perm hperm
        (countP_lt_le_of_sorted hsorted (i := l.length / 2) (by omega))
    · have h1 := countP_le_of_perm hperm
        (countP_gt_le_of_sorted hsorted (i := l.length / 2) (by omega))
      omega
  · right
    have heven : l.length % 2 = 0 := by omega
    have hmid1 : l.length / 2 - 1 < l.length := by omega
    have hab : (sortAsc l)[l.length / 2 - 1]'(by omega) ≤
        (sortAsc l)[l.length / 2]'(by omega) := by
      by_cases hcase : l.length / 2 - 1 = l.length / 2
      · have heq : (sortAsc l)[l.length / 2 - 1]'(by omega) =
            (sortAsc l)[l.length / 2]'(by omega) := by
          congr 1
        omega
      · exact List.Pairwise.rel_getElem_of_lt _ _ hsorted (by omega)
    refine ⟨heven, (sortAsc l)[l.length / 2 - 1]'(by omega),
      (sortAsc l)[l.length / 2]'(by omega), ?_, ?_, hab, ?_, ?_, ?_, ?_, ?_⟩
    · exact hperm.subset (List.getElem_mem _)
    · exact hperm.subset (List.getElem_mem _)
    · rw [List.getElem?_eq_getElem]
    · rw [List.getElem?_eq_getElem]
    · unfold medianInt
      rw [if_neg h]
      simp only []
      have heven' : ¬ (sortAsc l).length % 2 = 1 := by omega
      have hidx : (sortAsc l).length / 2 = l.length / 2 := by omega
      rw [if_neg heven', hidx,
        List.getElem?_eq_getElem
          (show l.length / 2 - 1 < (sortAsc l).length by omega),
        List.getElem?_eq_getElem
          (show l.length / 2 < (sortAsc l).length by omega)]
      simp
    · have h1 := countP_le_of_perm hperm
        (countP_lt_le_of_sorted hsorted (i := l.length / 2 - 1) (by omega))
      omega
    · have h1 := countP_le_of_perm hperm
        (countP_gt_le_of_sorted hsorted (i := l.length / 2) (by omega))
      omega


example : rotateLeft [1, 2, 3, 4] 1 = [2, 3, 4, 1] := by decide
example : rotateLeft [1, 2, 3, 4] (-1) = [4, 1, 2, 3] := by decide
example : rotateLeft [1, 2, 3, 4] 4 = [1, 2, 3, 4] := by decide
example : rotateLeft [1, 2, 3, 4] 6 = [3, 4, 1, 2] := by decide
example : rotateLeft ([] : List Int) 3 = [] := by decide
example : medianInt [5, 1, 4, 1, 3] = some 3 := by rfl
example : medianInt [1, 2, 3, 4] = some (5 / 2) := by rfl
example : medianInt ([] : List Int) = none := by rfl
example : medianInt [-3, 2] = some (-1 / 2) := by rfl

end AlgoRotateMedian

/- ── Algo stdlib model: A* re-expansion ─────────────────────

   The `AlgoAStar` section above settles each node once,
   which is correct under a consistent heuristic.  The
   surface `graph_astar` (library/algo/algo.xh) keeps no
   closed set: it pops the smallest `f = g + heuristic`
   heap entry, skips it when stale (`g + heuristic ≠ f`),
   returns when the goal is popped, and otherwise relaxes
   the popped node's row, pushing an entry for every
   strict improvement of `g`.  Under a merely admissible
   heuristic a node can therefore be expanded, later
   improved, and expanded again -- re-expansion.  This
   section models exactly that process: the frontier is
   the explicit entry list (heap layout abstracted to
   extract-min, as before; ties and the exact returned
   path are pinned by tests/formal/check_algo_linkage.py,
   including an admissible-but-inconsistent case whose
   optimal path is found only after a node is expanded
   twice), stale entries are skipped, improvements push
   fresh entries, and there is no closed set.

   The invariant (`ReInv`) is coverage: every finite `g`
   entry either still has its exact frontier entry
   `(g + h v, v)` present or has already been expanded
   at that value (its row relaxed, `Expanded`); frontier
   entries are sound (some current `g` no larger than
   the entry's implied `g`); the goal's exact entry is
   always present while its `g` is finite (the goal is
   returned, never expanded).  From coverage, every
   walk to the goal is shadowed by a frontier entry
   with `f` no larger than the walk's cost, or by an
   expanded goal entry no larger (`cover_path`), which
   is the Hart/Nilsson/Raphael optimality argument in
   the form that survives re-expansion.

   Honest scope: proved for every edge list and every
   admissible heuristic with `h goal = 0` (the standard
   hypothesis; admissibility alone allows `h goal < 0`,
   under which a goal entry's `f` understates its `g`
   and the goal can pop before a cheaper route -- the
   surface contract now states `heuristic[goal] = 0`
   explicitly), every fuel: *if* the process returns
   within the fuel, a returned cost is an achievable
   walk cost no walk beats, and a returned `none`
   means no walk to the goal exists
   (`astarReopen_spec`).  Termination is not modelled:
   the fuel bounds pops (each push strictly decreases
   some integer `g` bounded below by `0` under
   non-negative weights, so the surface loop is finite,
   but no fuel bound is proved here), parent pointers
   and path reconstruction are not modelled, and the
   named panics (negative weight, out-of-range node,
   wrong-length heuristic) are validity hypotheses.
   Sources: Hart, Nilsson & Raphael, "A formal basis
   for the heuristic determination of minimum cost
   paths", IEEE Transactions on Systems Science and
   Cybernetics 4(2), 1968; Dechter & Pearl,
   "Generalized best-first search strategies and the
   optimality of A*", Journal of the ACM 32(3), 1985
   (admissible-but-inconsistent heuristics, where
   re-expansion can occur).  The model and proofs are
   this project's own. -/

namespace AlgoAStarReopen

open AlgoSP AlgoDijkstra

/-- A node expanded at value `z`: its whole row has been
    relaxed against `z`, so every successor's entry is
    finite and no larger than `z + w`. -/
def Expanded (E : List Edge) (d : Nat → Option Int)
    (v : Nat) (z : Int) : Prop :=
  ∀ e ∈ E, e.1 = v →
    ∃ y, d e.2.1 = some y ∧ y ≤ z + e.2.2

/-- Coverage: every finite entry either has its exact
    frontier entry present or was expanded at that
    value.  This is the invariant re-expansion keeps:
    an improvement pushes a fresh exact entry, so a
    node expanded at a stale value is covered again. -/
def Cover (E : List Edge) (h : Nat → Int)
    (F : List (Int × Nat)) (d : Nat → Option Int) : Prop :=
  ∀ v z, d v = some z →
    (z + h v, v) ∈ F ∨ Expanded E d v z

/-- Frontier soundness: every entry's implied `g` is at
    least the node's current `g` (stale entries are
    exactly the strict ones). -/
def Sound (h : Nat → Int) (F : List (Int × Nat))
    (d : Nat → Option Int) : Prop :=
  ∀ p ∈ F, ∃ z, d p.2 = some z ∧ z + h p.2 ≤ p.1

/-- The re-expansion invariant. -/
def ReInv (E : List Edge) (h : Nat → Int) (s goal : Nat)
    (F : List (Int × Nat)) (d : Nat → Option Int) : Prop :=
  Achievable E s d ∧
  (∃ zs, d s = some zs ∧ zs ≤ 0) ∧
  Cover E h F d ∧ Sound h F d ∧
  (∀ z, d goal = some z → (z + h goal, goal) ∈ F)

theorem mem_erase_of_ne_pair {x p : Int × Nat}
    {F : List (Int × Nat)} (hxp : x ≠ p) (hx : x ∈ F) :
    x ∈ F.erase p := by
  induction F with
  | nil => simp at hx
  | cons q F ih =>
      simp only [List.mem_cons] at hx
      by_cases hq : q = p
      · subst hq
        rw [List.erase_cons_head]
        rcases hx with rfl | hx
        · exact absurd rfl hxp
        · exact hx
      · rw [List.erase_cons_tail (by simp [hq])]
        simp only [List.mem_cons]
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (ih hx)

/-- Point update of the distance table. -/
def upd (d : Nat → Option Int) (v : Nat) (z : Int) :
    Nat → Option Int :=
  fun x => if x = v then some z else d x

theorem upd_self (d : Nat → Option Int) (v : Nat) (z : Int) :
    upd d v z v = some z := by simp [upd]

theorem upd_of_ne {d : Nat → Option Int} {v x : Nat}
    {z : Int} (hx : x ≠ v) : upd d v z x = d x := by
  simp [upd, hx]

/-- One surface relaxation: improving `g` at the edge's
    target pushes a fresh frontier entry; a
    non-improvement pushes nothing. -/
def relaxPush (h : Nat → Int) (gu : Int)
    (st : (Nat → Option Int) × List (Int × Nat))
    (e : Edge) : (Nat → Option Int) × List (Int × Nat) :=
  match st.1 e.2.1 with
  | some y =>
      if gu + e.2.2 < y then
        (upd st.1 e.2.1 (gu + e.2.2),
          (gu + e.2.2 + h e.2.1, e.2.1) :: st.2)
      else st
  | none =>
      (upd st.1 e.2.1 (gu + e.2.2),
        (gu + e.2.2 + h e.2.1, e.2.1) :: st.2)

/-- Relax exactly one node's row, pushing improvements:
    the surface's expansion step. -/
def relaxRowPush (E : List Edge) (h : Nat → Int) (gu : Int)
    (F : List (Int × Nat)) (d : Nat → Option Int)
    (u : Nat) : (Nat → Option Int) × List (Int × Nat) :=
  (E.filter (fun e => decide (e.1 = u))).foldl
    (relaxPush h gu) (d, F)

/-- Coverage during a row fold: as `Cover`, except the
    node being expanded at its expansion value is not
    yet known expanded until the whole row is folded. -/
def CoverOr (E : List Edge) (h : Nat → Int)
    (F : List (Int × Nat)) (d : Nat → Option Int)
    (u : Nat) (gu : Int) : Prop :=
  ∀ v z, d v = some z →
    (v = u ∧ z = gu) ∨ (z + h v, v) ∈ F ∨
      Expanded E d v z

theorem coverOr_of_cover {E : List Edge} {h : Nat → Int}
    {F : List (Int × Nat)} {d : Nat → Option Int}
    {u : Nat} {gu : Int} (hc : Cover E h F d) :
    CoverOr E h F d u gu :=
  fun v z hz => (hc v z hz).elim
    (fun hm => Or.inr (Or.inl hm))
    (fun he => Or.inr (Or.inr he))

theorem expanded_mono {E : List Edge}
    {d d' : Nat → Option Int} {v : Nat} {z : Int}
    (hle : ∀ x y, d x = some y →
      ∃ z', d' x = some z' ∧ z' ≤ y)
    (hexp : Expanded E d v z) : Expanded E d' v z := by
  intro e he hea
  obtain ⟨y, hy, hle'⟩ := hexp e he hea
  obtain ⟨z', hz', hle''⟩ := hle e.2.1 y hy
  exact ⟨z', hz', by omega⟩

/-- Folding one row of relaxations preserves
    achievability, soundness and `CoverOr`, only
    decreases finite entries, bounds every folded
    edge's target, keeps the goal's exact entry, and
    only grows the frontier. -/
theorem relaxPush_fold_spec {E : List Edge} {s u goal : Nat}
    {h : Nat → Int} {gu : Int}
    (hgu : ∃ k, WPath E s u gu k) :
    ∀ (L : List Edge) (d : Nat → Option Int)
      (F : List (Int × Nat)),
      (∀ e ∈ L, e ∈ E ∧ e.1 = u) →
      Achievable E s d → CoverOr E h F d u gu →
      Sound h F d →
      (∀ z, d goal = some z → (z + h goal, goal) ∈ F) →
      Achievable E s (L.foldl (relaxPush h gu) (d, F)).1 ∧
      CoverOr E h (L.foldl (relaxPush h gu) (d, F)).2
        (L.foldl (relaxPush h gu) (d, F)).1 u gu ∧
      Sound h (L.foldl (relaxPush h gu) (d, F)).2
        (L.foldl (relaxPush h gu) (d, F)).1 ∧
      (∀ v y, d v = some y →
        ∃ z, (L.foldl (relaxPush h gu) (d, F)).1 v =
          some z ∧ z ≤ y) ∧
      (∀ e ∈ L, ∃ y,
        (L.foldl (relaxPush h gu) (d, F)).1 e.2.1 =
          some y ∧ y ≤ gu + e.2.2) ∧
      (∀ z, (L.foldl (relaxPush h gu) (d, F)).1 goal =
          some z →
        (z + h goal, goal) ∈
          (L.foldl (relaxPush h gu) (d, F)).2) ∧
      (∀ p ∈ F, p ∈ (L.foldl (relaxPush h gu) (d, F)).2) := by
  intro L
  induction L with
  | nil =>
      intro d F _ hach hcover hsound hgoalcover
      exact ⟨hach, hcover, hsound,
        fun v y hy => ⟨y, hy, Int.le_refl y⟩,
        fun e he => by simp at he, hgoalcover,
        fun p hp => hp⟩
  | cons e L ih =>
      intro d F hL hach hcover hsound hgoalcover
      obtain ⟨heE, hea⟩ := hL e List.mem_cons_self
      obtain ⟨a, b, w⟩ := e
      dsimp only at hea heE
      obtain rfl : u = a := hea.symm
      -- The single relaxation step.
      obtain ⟨d₁, F₁, hst₁⟩ :
          ∃ d₁ F₁, (d₁, F₁) =
            relaxPush h gu (d, F) (u, b, w) := ⟨_, _, rfl⟩
      have hd₁ : d₁ =
          (relaxPush h gu (d, F) (u, b, w)).1 :=
        congrArg Prod.fst hst₁
      have hF₁ : F₁ =
          (relaxPush h gu (d, F) (u, b, w)).2 :=
        congrArg Prod.snd hst₁
      have hmono₁ : ∀ v y, d v = some y →
          ∃ z, d₁ v = some z ∧ z ≤ y := by
        intro v y hy
        rw [hd₁]
        simp only [relaxPush]
        cases hd : d b with
        | none =>
            dsimp only
            by_cases hv : v = b
            · obtain rfl : b = v := hv.symm
              rw [upd_self]
              exact ⟨gu + w, rfl, by
                rw [hd] at hy; simp at hy⟩
            · rw [upd_of_ne hv]
              exact ⟨y, hy, Int.le_refl y⟩
        | some yb =>
            dsimp only
            by_cases himp : gu + w < yb
            · rw [ite_eq_left himp]
              dsimp only
              by_cases hv : v = b
              · obtain rfl : b = v := hv.symm
                rw [upd_self]
                rw [hd] at hy
                injection hy with hy
                exact ⟨gu + w, rfl, by omega⟩
              · rw [upd_of_ne hv]
                exact ⟨y, hy, Int.le_refl y⟩
            · rw [ite_eq_right himp]
              exact ⟨y, hy, Int.le_refl y⟩
      have hcarry : ∀ v z, d₁ v = some z →
          d v = some z ∨
            (v = b ∧ z = gu + w ∧
              ∀ y, d b = some y → gu + w < y) := by
        intro v z hz
        rw [hd₁] at hz
        simp only [relaxPush] at hz
        cases hd : d b with
        | none =>
            rw [hd] at hz
            dsimp only at hz
            by_cases hv : v = b
            · obtain rfl : b = v := hv.symm
              rw [upd_self] at hz
              injection hz with hz
              exact Or.inr ⟨rfl, hz.symm, fun y hy => by
                simp at hy⟩
            · rw [upd_of_ne hv] at hz
              exact Or.inl hz
        | some yb =>
            rw [hd] at hz
            dsimp only at hz
            by_cases himp : gu + w < yb
            · rw [ite_eq_left himp] at hz
              dsimp only at hz
              by_cases hv : v = b
              · obtain rfl : b = v := hv.symm
                rw [upd_self] at hz
                injection hz with hz
                refine Or.inr ⟨rfl, hz.symm, fun y hy => ?_⟩
                simp only [Option.some.injEq] at hy
                omega
              · rw [upd_of_ne hv] at hz
                exact Or.inl hz
            · rw [ite_eq_right himp] at hz
              exact Or.inl hz
      have hpush_mem : ∀ v z,
          v = b ∧ z = gu + w ∧
            (∀ y, d b = some y → gu + w < y) →
          (z + h v, v) ∈ F₁ := by
        rintro v z ⟨hv, hz', himp⟩
        obtain rfl : b = v := hv.symm
        subst hz'
        rw [hF₁]
        simp only [relaxPush]
        cases hd : d b with
        | none => exact List.mem_cons_self
        | some yb =>
            dsimp only
            rw [ite_eq_left (himp yb hd)]
            exact List.mem_cons_self
      have hfront₁ : ∀ p ∈ F, p ∈ F₁ := by
        intro p hp
        rw [hF₁]
        simp only [relaxPush]
        cases hd : d b with
        | none => exact List.mem_cons_of_mem _ hp
        | some yb =>
            dsimp only
            by_cases himp : gu + w < yb
            · rw [ite_eq_left himp]
              exact List.mem_cons_of_mem _ hp
            · rw [ite_eq_right himp]
              exact hp
      have hach₁ : Achievable E s d₁ := by
        intro v z hz
        rcases hcarry v z hz with hcarry | ⟨rfl, rfl, -⟩
        · exact hach v z hcarry
        · obtain ⟨k, hk⟩ := hgu
          exact ⟨k + 1, WPath.step hk heE⟩
      have hcover₁ : CoverOr E h F₁ d₁ u gu := by
        intro v z hz
        rcases hcarry v z hz with hcarry | hpush
        · rcases hcover v z hcarry with hugu | hmem | hexp
          · exact Or.inl hugu
          · exact Or.inr (Or.inl (hfront₁ _ hmem))
          · exact Or.inr (Or.inr
              (expanded_mono hmono₁ hexp))
        · exact Or.inr (Or.inl (hpush_mem v z hpush))
      have hsound₁ : Sound h F₁ d₁ := by
        intro p hp
        rw [hF₁] at hp
        simp only [relaxPush] at hp
        cases hd : d b with
        | none =>
            rw [hd] at hp
            dsimp only at hp
            cases hp with
            | head =>
                refine ⟨gu + w, ?_, Int.le_refl _⟩
                rw [hd₁]
                simp only [relaxPush, hd]
                exact upd_self d b (gu + w)
            | tail _ hp =>
                obtain ⟨z, hz, hle⟩ := hsound p hp
                obtain ⟨z', hz', hle'⟩ := hmono₁ p.2 z hz
                exact ⟨z', hz', by omega⟩
        | some yb =>
            rw [hd] at hp
            dsimp only at hp
            by_cases himp : gu + w < yb
            · rw [ite_eq_left himp] at hp
              dsimp only at hp
              cases hp with
              | head =>
                  refine ⟨gu + w, ?_, Int.le_refl _⟩
                  rw [hd₁]
                  simp only [relaxPush, hd,
                    ite_eq_left himp]
                  exact upd_self d b (gu + w)
              | tail _ hp =>
                  obtain ⟨z, hz, hle⟩ := hsound p hp
                  obtain ⟨z', hz', hle'⟩ := hmono₁ p.2 z hz
                  exact ⟨z', hz', by omega⟩
            · rw [ite_eq_right himp] at hp
              obtain ⟨z, hz, hle⟩ := hsound p hp
              obtain ⟨z', hz', hle'⟩ := hmono₁ p.2 z hz
              exact ⟨z', hz', by omega⟩
      have htarget₁ : ∃ y, d₁ b = some y ∧ y ≤ gu + w := by
        rw [hd₁]
        simp only [relaxPush]
        cases hd : d b with
        | none =>
            dsimp only
            rw [upd_self]
            exact ⟨gu + w, rfl, Int.le_refl _⟩
        | some yb =>
            dsimp only
            by_cases himp : gu + w < yb
            · rw [ite_eq_left himp]
              dsimp only
              rw [upd_self]
              exact ⟨gu + w, rfl, Int.le_refl _⟩
            · rw [ite_eq_right himp]
              exact ⟨yb, hd, by omega⟩
      have hgoal₁ : ∀ z, d₁ goal = some z →
          (z + h goal, goal) ∈ F₁ := by
        intro z hz
        rcases hcarry goal z hz with hcarry | hpush
        · exact hfront₁ _ (hgoalcover z hcarry)
        · exact hpush_mem goal z hpush
      -- Fold the rest of the row.
      obtain ⟨hach₂, hcover₂, hsound₂, hmono₂, htarget₂,
        hgoal₂, hfront₂⟩ :=
        ih d₁ F₁
          (fun f hf => hL f (List.mem_cons_of_mem _ hf))
          hach₁ hcover₁ hsound₁ hgoal₁
      have hfold : ((u, b, w) :: L).foldl (relaxPush h gu)
            (d, F) =
          L.foldl (relaxPush h gu) (d₁, F₁) := by
        rw [hst₁]
        rfl
      rw [hfold]
      refine ⟨hach₂, hcover₂, hsound₂, ?_, ?_, hgoal₂,
        fun p hp => hfront₂ p (hfront₁ p hp)⟩
      · intro v y hy
        obtain ⟨z, hz, hle⟩ := hmono₁ v y hy
        obtain ⟨z', hz', hle'⟩ := hmono₂ v z hz
        exact ⟨z', hz', by omega⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · obtain ⟨y, hy, hle⟩ := htarget₁
          obtain ⟨z, hz, hle'⟩ := hmono₂ b y hy
          exact ⟨z, hz, by dsimp only; omega⟩
        · exact htarget₂ f hf

/-- Expanding a non-goal node preserves the invariant:
    the expanded node becomes `Expanded` once its full
    row is folded, and every improvement is covered by
    its fresh entry -- this is the re-expansion step. -/
theorem reInv_expand {E : List Edge} {h : Nat → Int}
    {s goal u : Nat} {F : List (Int × Nat)}
    {d : Nat → Option Int} {f : Int}
    (hInv : ReInv E h s goal F d)
    (hp : (f, u) ∈ F) (hstale : d u = some (f - h u))
    (hgoal : u ≠ goal) :
    ReInv E h s goal
      (relaxRowPush E h (f - h u) (F.erase (f, u)) d u).2
      (relaxRowPush E h (f - h u) (F.erase (f, u)) d u).1 := by
  obtain ⟨hach, hs, hcover, hsound, hgoalcover⟩ := hInv
  have hgu : ∃ k, WPath E s u (f - h u) k :=
    hach u _ hstale
  have hsound₀ : Sound h (F.erase (f, u)) d :=
    fun p hp => hsound p (List.mem_of_mem_erase hp)
  have hcover₀ : CoverOr E h (F.erase (f, u)) d u
      (f - h u) := by
    intro v z hz
    rcases hcover v z hz with hmem | hexp
    · by_cases hvu : v = u ∧ z = f - h u
      · exact Or.inl hvu
      · refine Or.inr (Or.inl ?_)
        apply mem_erase_of_ne_pair _ hmem
        intro heq
        apply hvu
        injection heq with h1 h2
        subst h2
        exact ⟨rfl, by omega⟩
    · exact Or.inr (Or.inr hexp)
  have hgoal₀ : ∀ z, d goal = some z →
      (z + h goal, goal) ∈ F.erase (f, u) := by
    intro z hz
    apply mem_erase_of_ne_pair _ (hgoalcover z hz)
    intro heq
    injection heq with _ h2
    exact hgoal h2.symm
  obtain ⟨hach', hcover', hsound', hmono', htarget',
    hgoal', -⟩ :=
    relaxPush_fold_spec hgu
      (E.filter (fun e => decide (e.1 = u))) d
      (F.erase (f, u))
      (fun e he => by
        obtain ⟨heE, hea⟩ := List.mem_filter.mp he
        exact ⟨heE, by simpa using hea⟩)
      hach hcover₀ hsound₀ hgoal₀
  refine ⟨hach', ?_, ?_, hsound', hgoal'⟩
  · obtain ⟨zs, hzs, hle⟩ := hs
    obtain ⟨z, hz, hle'⟩ := hmono' s zs hzs
    exact ⟨z, hz, by omega⟩
  · intro v z hz
    rcases hcover' v z hz with ⟨hv, hz'⟩ | hmem | hexp
    · obtain rfl : u = v := hv.symm
      subst hz'
      refine Or.inr ?_
      intro e heE hea
      have heF : e ∈ E.filter
          (fun e => decide (e.1 = u)) :=
        List.mem_filter.mpr ⟨heE, by simp [hea]⟩
      exact htarget' e heF
    · exact Or.inl hmem
    · exact Or.inr hexp

/-- Skipping a stale entry preserves the invariant: the
    exact entry of every finite value differs from the
    stale one, so coverage survives the erase. -/
theorem reInv_erase_stale {E : List Edge} {h : Nat → Int}
    {s goal : Nat} {F : List (Int × Nat)}
    {d : Nat → Option Int} {p : Int × Nat}
    (hInv : ReInv E h s goal F d)
    (hstale : d p.2 ≠ some (p.1 - h p.2)) :
    ReInv E h s goal (F.erase p) d := by
  obtain ⟨hach, hs, hcover, hsound, hgoalcover⟩ := hInv
  refine ⟨hach, hs, ?_,
    fun q hq => hsound q (List.mem_of_mem_erase hq), ?_⟩
  · intro v z hz
    rcases hcover v z hz with hmem | hexp
    · refine Or.inl (mem_erase_of_ne_pair ?_ hmem)
      intro heq
      apply hstale
      have h2 : v = p.2 := congrArg Prod.snd heq
      have h1 : z + h v = p.1 := congrArg Prod.fst heq
      rw [← h2]
      rw [hz]
      congr 1
      omega
    · exact Or.inr hexp
  · intro z hz
    refine mem_erase_of_ne_pair ?_ (hgoalcover z hz)
    intro heq
    apply hstale
    have h2 : goal = p.2 := congrArg Prod.snd heq
    have h1 : z + h goal = p.1 := congrArg Prod.fst heq
    rw [← h2, hz]
    congr 1
    omega

/-- First-edge decomposition of a nonempty walk. -/
theorem wpath_first {E : List Edge} :
    ∀ {a b : Nat} {c : Int} {k : Nat},
      WPath E a b c k → k ≠ 0 →
      ∃ x w c' k', (a, x, w) ∈ E ∧ WPath E x b c' k' ∧
        c = w + c' ∧ k = k' + 1 := by
  intro a b c k hpath
  induction hpath with
  | refl => intro hk; exact absurd rfl hk
  | step hpath he ih =>
      rename_i y b cost kk w
      intro _
      by_cases hk : kk = 0
      · subst hk
        cases hpath with
        | refl =>
            exact ⟨b, w, 0, 0, he, WPath.refl b, by omega,
              rfl⟩
      · obtain ⟨x, w₁, c', k', he₁, hsuffix, hc, hkk⟩ :=
          ih hk
        refine ⟨x, w₁, c' + w, k' + 1, he₁, ?_, by omega,
          by omega⟩
        have happ := WPath.append hsuffix
          (WPath.step (WPath.refl y) he)
        simpa using happ

/-- Coverage shadows every walk to the goal: some
    frontier entry has `f` no larger than the walk cost
    (offset by the prefix bound `P`), or the goal is
    already expanded at a value no larger.  This is
    the optimality argument that survives
    re-expansion: the first not-yet-expanded node on
    the walk still has its exact entry present. -/
theorem cover_path {E : List Edge} {h : Nat → Int}
    {goal : Nat} {F : List (Int × Nat)}
    {d : Nat → Option Int}
    (hadm : Admissible E h goal) (hcover : Cover E h F d) :
    ∀ (k : Nat) {a : Nat} {r P z : Int},
      WPath E a goal r k → d a = some z → z ≤ P →
      (∃ q ∈ F, q.1 ≤ P + r) ∨
        (∃ zg, d goal = some zg ∧ zg ≤ P + r ∧
          Expanded E d goal zg) := by
  intro k
  induction k with
  | zero =>
      intro a r P z hpath hd hz
      cases hpath with
      | refl =>
          rcases hcover goal z hd with hmem | hexp
          · refine Or.inl ⟨(z + h goal, goal), hmem, ?_⟩
            have hh := hadm goal 0 0 (WPath.refl goal)
            dsimp only
            omega
          · exact Or.inr ⟨z, hd, by omega, hexp⟩
  | succ k ih =>
      intro a r P z hpath hd hz
      obtain ⟨x, w, r', k', he, hsuffix, hr, hk⟩ :=
        wpath_first hpath (by simp)
      have hk' : k' = k := by omega
      subst hk'
      rcases hcover a z hd with hmem | hexp
      · refine Or.inl ⟨(z + h a, a), hmem, ?_⟩
        have hh := hadm a r _ hpath
        dsimp only
        omega
      · obtain ⟨y, hy, hle⟩ := hexp (a, x, w) he rfl
        dsimp only at hy hle
        rcases ih hsuffix hy (P := P + w) (by omega) with
          ⟨q, hq, hle'⟩ | ⟨zg, hzg, hle', hexp'⟩
        · exact Or.inl ⟨q, hq, by omega⟩
        · exact Or.inr ⟨zg, hzg, by omega, hexp'⟩

/-- The re-expansion process: pop the smallest `f`
    entry, skip it when stale, return the goal's `g`
    when the goal pops, otherwise expand (relax the
    row, pushing improvements).  No closed set: a node
    improved after expansion is pushed and expanded
    again.  `none` is fuel exhaustion; `some none` is
    an empty frontier. -/
def reopenFrom (E : List Edge) (h : Nat → Int)
    (goal : Nat) :
    Nat → List (Int × Nat) → (Nat → Option Int) →
      Option (Option Int)
  | 0, _, _ => none
  | fuel + 1, F, d =>
      match minEntry F with
      | none => some none
      | some p =>
          if d p.2 = some (p.1 - h p.2) then
            if p.2 = goal then some (some (p.1 - h p.2))
            else reopenFrom E h goal fuel
              (relaxRowPush E h (p.1 - h p.2)
                (F.erase p) d p.2).2
              (relaxRowPush E h (p.1 - h p.2)
                (F.erase p) d p.2).1
          else reopenFrom E h goal fuel (F.erase p) d

/-- Conditional correctness of the re-expansion
    process, for every fuel: a returned cost is an
    achievable walk cost no walk beats, and a returned
    `none` means no walk to the goal exists. -/
theorem reopenFrom_spec {E : List Edge} {h : Nat → Int}
    {s goal : Nat}
    (hadm : Admissible E h goal) (hgoal : h goal = 0) :
    ∀ (fuel : Nat) (F : List (Int × Nat))
      (d : Nat → Option Int),
      ReInv E h s goal F d →
      ∀ r, reopenFrom E h goal fuel F d = some r →
        (∀ g, r = some g →
          (∃ k, WPath E s goal g k) ∧
            ∀ c k, WPath E s goal c k → g ≤ c) ∧
        (r = none → ∀ c k, ¬ WPath E s goal c k) := by
  intro fuel
  induction fuel with
  | zero =>
      intro F d _ r hr
      simp [reopenFrom] at hr
  | succ fuel ih =>
      intro F d hInv r hr
      obtain ⟨hach, hs, hcover, hsound, hgoalcover⟩ := hInv
      cases hm : minEntry F with
      | none =>
          have hF : F = [] := minEntry_none_iff.mp hm
          have hr' : r = none := by
            simp only [reopenFrom, hm, Option.some.injEq]
              at hr
            exact hr.symm
          refine ⟨fun g hg => by rw [hr'] at hg; simp at hg,
            fun _ c k hpath => ?_⟩
          obtain ⟨zs, hzs, hle⟩ := hs
          rcases cover_path hadm hcover k hpath hzs
              (P := 0) hle with
            ⟨q, hq, -⟩ | ⟨zg, hzg, -, -⟩
          · rw [hF] at hq; simp at hq
          · have := hgoalcover zg hzg
            rw [hF] at this; simp at this
      | some p =>
          have hpF : p ∈ F := minEntry_mem hm
          by_cases hstale : d p.2 = some (p.1 - h p.2)
          · by_cases hgoalp : p.2 = goal
            · have hr' : r = some (p.1 - h p.2) := by
                simp only [reopenFrom, hm,
                  ite_eq_left hstale, ite_eq_left hgoalp,
                  Option.some.injEq] at hr
                exact hr.symm
              refine ⟨fun g hg => ?_,
                fun hnone => by rw [hr'] at hnone; simp at hnone⟩
              rw [hr'] at hg
              injection hg with hg
              subst hg
              have hdgoal : d goal = some (p.1 - h p.2) := by
                rw [← hgoalp]; exact hstale
              obtain ⟨k, hk⟩ := hach goal _ hdgoal
              refine ⟨⟨k, hk⟩, fun c k' hpath => ?_⟩
              obtain ⟨zs, hzs, hle⟩ := hs
              rcases cover_path hadm hcover k' hpath hzs
                  (P := 0) hle with
                ⟨q, hq, hle'⟩ | ⟨zg, hzg, hle', -⟩
              · have hmin := minEntry_le hm q hq
                rw [hgoalp, hgoal] at *
                omega
              · rw [hdgoal] at hzg
                injection hzg with hzg
                omega
            · have hr' : reopenFrom E h goal fuel
                    (relaxRowPush E h (p.1 - h p.2)
                      (F.erase p) d p.2).2
                    (relaxRowPush E h (p.1 - h p.2)
                      (F.erase p) d p.2).1 = some r := by
                simp only [reopenFrom, hm,
                  ite_eq_left hstale, ite_eq_right hgoalp]
                  at hr
                exact hr
              obtain ⟨f, u⟩ := p
              dsimp only at hstale hgoalp hr' ⊢
              exact ih _ _ (reInv_expand
                ⟨hach, hs, hcover, hsound, hgoalcover⟩
                hpF hstale hgoalp) r hr'
          · have hr' : reopenFrom E h goal fuel
                  (F.erase p) d = some r := by
              simp only [reopenFrom, hm,
                ite_eq_right hstale] at hr
              exact hr
            exact ih _ _ (reInv_erase_stale
              ⟨hach, hs, hcover, hsound, hgoalcover⟩
              hstale) r hr'

/-- A* with re-expansion from `s`: the surface process,
    fuel-bounded. -/
def astarReopen (E : List Edge) (h : Nat → Int)
    (s goal fuel : Nat) : Option (Option Int) :=
  reopenFrom E h goal fuel [(h s, s)] (init s)

theorem reInv_init (E : List Edge) (h : Nat → Int)
    (s goal : Nat) :
    ReInv E h s goal [(h s, s)] (init s) := by
  have hinit : ∀ v z, init s v = some z → v = s ∧ z = 0 := by
    intro v z hz
    simp only [init] at hz
    by_cases hv : v = s
    · rw [ite_eq_left hv] at hz
      injection hz with hz
      exact ⟨hv, hz.symm⟩
    · rw [ite_eq_right hv] at hz
      simp at hz
  refine ⟨fun v z hz => ?_, ⟨0, by simp [init],
    Int.le_refl 0⟩, fun v z hz => ?_, fun p hp => ?_,
    fun z hz => ?_⟩
  · obtain ⟨hv, hz'⟩ := hinit v z hz
    obtain rfl : s = v := hv.symm
    subst hz'
    exact ⟨0, WPath.refl s⟩
  · obtain ⟨hv, hz'⟩ := hinit v z hz
    obtain rfl : s = v := hv.symm
    subst hz'
    exact Or.inl (by simp)
  · simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hp
    subst hp
    exact ⟨0, by simp [init], by dsimp only; omega⟩
  · obtain ⟨hgs, hz'⟩ := hinit goal z hz
    subst hz'
    rw [hgs]
    simp

/-- A* re-expansion specification: for every edge list,
    every admissible heuristic with `h goal = 0`, and
    every fuel, if the process returns then a returned
    cost is optimal and achievable, and a returned
    `none` means the goal is unreachable.  In
    particular this covers admissible-but-inconsistent
    heuristics, where nodes are re-expanded. -/
theorem astarReopen_spec {E : List Edge} {h : Nat → Int}
    {s goal fuel : Nat}
    (hadm : Admissible E h goal) (hgoal : h goal = 0)
    {r : Option Int}
    (hr : astarReopen E h s goal fuel = some r) :
    (∀ g, r = some g →
      (∃ k, WPath E s goal g k) ∧
        ∀ c k, WPath E s goal c k → g ≤ c) ∧
    (r = none → ∀ c k, ¬ WPath E s goal c k) :=
  reopenFrom_spec hadm hgoal fuel [(h s, s)] (init s)
    (reInv_init E h s goal) r hr

-- Golden graph, consistent heuristic: goal cost 4.
example :
    astarReopen goldenEdges (fun v => [4, 1, 3, 0, 0].getD v 0)
      0 3 20 = some (some 4) := by decide

-- Admissible but inconsistent heuristic
-- `h = [12, 0, 11, 0]` on `0→1 (3), 0→2 (1), 2→1 (1),
-- 1→3 (10)`: node 1 is first expanded at `g = 3`
-- (pushing goal `g = 13`), then improved to `g = 2`
-- via node 2 and re-expanded, giving the optimal 12.
-- Four pops are not enough; five are.
def reopenEdges : List Edge :=
  [(0, 1, 3), (0, 2, 1), (2, 1, 1), (1, 3, 10)]

example :
    astarReopen reopenEdges (fun v => [12, 0, 11, 0].getD v 0)
      0 3 4 = none := by decide

example :
    astarReopen reopenEdges (fun v => [12, 0, 11, 0].getD v 0)
      0 3 5 = some (some 12) := by decide

example :
    astarReopen goldenEdges (fun _ => 0) 0 4 20 =
      some none := by decide

example :
    astarReopen goldenEdges (fun _ => 0) 0 0 20 =
      some (some 0) := by decide

end AlgoAStarReopen


end XPhageCore
