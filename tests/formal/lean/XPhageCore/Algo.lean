/- XPhage formal core — Algo: algo stdlib models: sort, heap, union-find, graph, topo, SCC, KMP.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.Diagnostics

namespace XPhageCore

/- ── Algo stdlib model: merge sort and binary heap ──────────────

   Correspondence with library/algo/algo.xh.  The merge below is
   `algo_msort_range`'s merge loop read functionally: the right
   head is taken only when it is strictly smaller than the left
   head (`if v.get(j) < v.get(i)`), so equal keys keep the left
   element first — that tie rule is exactly the stability the
   surface documents, and it is proved below for every input,
   not sampled.  `algoMsortBy` splits at the midpoint
   (`mid = lo + (hi - lo) / 2`) like the surface worker; the
   in-place Vec/tmp scratch layout is abstracted to lists, and
   the element type to a key function into Int (the surface is
   generic over T with `<`/`==`; Int keys are the model of that
   order, tagged pairs below model stability).

   The heap is modelled as a binary tree rather than the
   surface's Vec layout (children of i at 2i+1, 2i+2): insert
   bubbles the new element up the path it descends, swapping
   with a larger parent — `heap_sift_up_dir`'s rule — and pop
   returns the root and melds the two sub-heaps by repeatedly
   promoting the smaller root, the heap-order restoration
   `heap_sift_down_dir` performs by choosing the smaller child.
   What is proved for every heap is the invariant the surface
   maintains (every root is ≤ everything below it), that push
   and pop preserve it, that pop returns a minimum, and that
   draining by repeated pop is sorted.  The array index
   arithmetic, the last-element move in `heap_pop_dir`, and the
   complete-tree shape/balance are not modelled here; the
   array layout itself, both directions (`largest = true`
   included), is modelled and proved in the AlgoHeapArr
   section below, and the surface is tied to both models by
   the golden algo/algo2 pop-order checks, a random
   differential against the transpiler and the algo linkage
   check (see docs/algo-design.md).

   Sources: Hoare, "Quicksort", Computer Journal 1962 (the
   divide-and-conquer sorting frame; merge sort itself is von
   Neumann's, 1945); Williams, "Algorithm 232: Heapsort", CACM
   1964 (the binary heap); Knuth, TAoCP vol. 3, §5.2.4/§5.4
   (merge sorting, stability, priority queues).  The model and
   proofs are this project's own. -/

/-- Merge of two key-sorted lists, left head winning ties —
    `algo_msort_range`'s merge loop. -/
def algoMergeBy {α : Type} (key : α → Int) :
    List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys =>
      if key b < key a then b :: algoMergeBy key (a :: xs) ys
      else a :: algoMergeBy key xs (b :: ys)
termination_by xs ys => xs.length + ys.length

/-- Key-sortedness: every earlier key ≤ every later key. -/
abbrev AlgoSortedBy {α : Type} (key : α → Int) (l : List α) : Prop :=
  l.Pairwise (fun x y => key x ≤ key y)

/-- Merge neither drops, duplicates nor invents elements. -/
theorem algoMergeBy_perm {α : Type} (key : α → Int) :
    ∀ xs ys, (algoMergeBy key xs ys).Perm (xs ++ ys) := by
  intro xs ys
  induction xs, ys using algoMergeBy.induct key with
  | case1 ys => simp [algoMergeBy]
  | case2 xs _ => simp [algoMergeBy]
  | case3 a xs b ys h ih =>
      simp only [algoMergeBy, h, ite_true]
      exact (List.Perm.cons b ih).trans
        (List.perm_middle.symm.trans
          (List.Perm.cons a (List.Perm.refl _)))
  | case4 a xs b ys h ih =>
      simp only [algoMergeBy, h, ite_false]
      exact List.Perm.cons a ih

/-- Merging two sorted lists is sorted, for every pair of
    inputs.  The head taken is ≤ every element that can follow
    it: membership in the merge is membership in the inputs
    (the permutation theorem), and each input's head bounds its
    tail. -/
theorem algoMergeBy_sorted {α : Type} (key : α → Int) :
    ∀ xs ys, AlgoSortedBy key xs → AlgoSortedBy key ys →
      AlgoSortedBy key (algoMergeBy key xs ys) := by
  intro xs ys
  induction xs, ys using algoMergeBy.induct key with
  | case1 ys => intro _ hy; simpa [algoMergeBy] using hy
  | case2 xs _ => intro hx _; simpa [algoMergeBy] using hx
  | case3 a xs b ys h ih =>
      intro hx hy
      have hx := List.pairwise_cons.mp hx
      have hy := List.pairwise_cons.mp hy
      simp only [algoMergeBy, h, ite_true]
      refine List.pairwise_cons.mpr
        ⟨?_, ih (List.pairwise_cons.mpr hx) hy.2⟩
      intro x hmem
      have hmem' : x ∈ (a :: xs) ++ ys :=
        (algoMergeBy_perm key (a :: xs) ys).mem_iff.mp hmem
      simp only [List.mem_append, List.mem_cons] at hmem'
      rcases hmem' with (rfl | hmem') | hmem'
      · omega
      · exact Int.le_trans (by omega) (hx.1 x hmem')
      · exact hy.1 x hmem'
  | case4 a xs b ys h ih =>
      intro hx hy
      have hx := List.pairwise_cons.mp hx
      have hy := List.pairwise_cons.mp hy
      simp only [algoMergeBy, h, ite_false]
      refine List.pairwise_cons.mpr
        ⟨?_, ih hx.2 (List.pairwise_cons.mpr hy)⟩
      intro x hmem
      have hmem' : x ∈ xs ++ b :: ys :=
        (algoMergeBy_perm key xs (b :: ys)).mem_iff.mp hmem
      simp only [List.mem_append, List.mem_cons] at hmem'
      have hab : key a ≤ key b := by omega
      rcases hmem' with hmem' | (rfl | hmem')
      · exact hx.1 x hmem'
      · exact hab
      · exact Int.le_trans hab (hy.1 x hmem')

/-- Merge stability: the elements of any one key come out as
    the left list's such elements followed by the right list's,
    in order.  The only delicate step is taking a right head
    of key k, which happens only when the left head's key is
    greater than k — and then sortedness of the left list
    excludes key k from it entirely. -/
theorem algoMergeBy_filter_key {α : Type} (key : α → Int)
    (k : Int) :
    ∀ xs ys, AlgoSortedBy key xs → AlgoSortedBy key ys →
      (algoMergeBy key xs ys).filter (fun x => decide (key x = k))
        = xs.filter (fun x => decide (key x = k))
          ++ ys.filter (fun x => decide (key x = k)) := by
  intro xs ys
  induction xs, ys using algoMergeBy.induct key with
  | case1 ys => intro _ _; simp [algoMergeBy]
  | case2 xs _ => intro _ _; simp [algoMergeBy]
  | case3 a xs b ys h ih =>
      intro hx hy
      have hx := List.pairwise_cons.mp hx
      have hy := List.pairwise_cons.mp hy
      have ih' := ih (List.pairwise_cons.mpr hx) hy.2
      simp only [algoMergeBy, h, ite_true]
      by_cases hb : key b = k
      · have hleft : (a :: xs).filter
            (fun x => decide (key x = k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hmem
          simp only [List.mem_cons] at hmem
          simp only [decide_eq_true_eq]
          rcases hmem with rfl | hmem
          · omega
          · have := hx.1 x hmem; omega
        simp [hb, ih', hleft]
      · simp [List.filter_cons, hb, ih']
  | case4 a xs b ys h ih =>
      intro hx hy
      have hx := List.pairwise_cons.mp hx
      have hy := List.pairwise_cons.mp hy
      have ih' := ih hx.2 (List.pairwise_cons.mpr hy)
      simp only [algoMergeBy, h, ite_false]
      by_cases ha : key a = k
      · simp [List.filter_cons, ha, ih']
      · simp [List.filter_cons, ha, ih']

/-- Merge sort: split at the midpoint, sort both halves,
    merge — `algo_sort` / `algo_msort_range`. -/
def algoMsortBy {α : Type} (key : α → Int) (l : List α) :
    List α :=
  if _h : l.length ≤ 1 then l
  else algoMergeBy key
    (algoMsortBy key (l.take (l.length / 2)))
    (algoMsortBy key (l.drop (l.length / 2)))
termination_by l.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- The merge sort theorem, for every input list: the output
    is key-sorted, is a permutation of the input, and is
    stable (each key's elements keep their input order). -/
theorem algoMsortBy_spec {α : Type} (key : α → Int) :
    ∀ l, AlgoSortedBy key (algoMsortBy key l)
      ∧ (algoMsortBy key l).Perm l
      ∧ ∀ k : Int,
          (algoMsortBy key l).filter
              (fun x => decide (key x = k))
            = l.filter (fun x => decide (key x = k)) := by
  intro l
  induction hlen : l.length using Nat.strongRecOn
    generalizing l with
  | _ n ih =>
    by_cases hsmall : l.length ≤ 1
    · have hEq : algoMsortBy key l = l := by
        rw [algoMsortBy]; simp [hsmall]
      refine ⟨?_, by rw [hEq],
        fun k => by rw [hEq]⟩
      rw [hEq]
      match l, hsmall with
      | [], _ => exact List.Pairwise.nil
      | [_], _ => exact List.Pairwise.cons (by simp) List.Pairwise.nil
      | _ :: _ :: _, h => simp at h
    · have hEq : algoMsortBy key l = algoMergeBy key
          (algoMsortBy key (l.take (l.length / 2)))
          (algoMsortBy key (l.drop (l.length / 2))) := by
        rw [algoMsortBy]; simp [hsmall]
      have htake : (l.take (l.length / 2)).length < n := by
        rw [← hlen]; simp only [List.length_take]; omega
      have hdrop : (l.drop (l.length / 2)).length < n := by
        rw [← hlen]; simp only [List.length_drop]; omega
      obtain ⟨hs1, hp1, hf1⟩ :=
        ih _ htake _ rfl
      obtain ⟨hs2, hp2, hf2⟩ :=
        ih _ hdrop _ rfl
      refine ⟨hEq ▸ algoMergeBy_sorted key _ _ hs1 hs2, ?_, ?_⟩
      · rw [hEq]
        exact (algoMergeBy_perm key _ _).trans
          ((hp1.append hp2).trans
            (by rw [List.take_append_drop]))
      · intro k
        rw [hEq, algoMergeBy_filter_key key k _ _ hs1 hs2,
          hf1 k, hf2 k, ← List.filter_append,
          List.take_append_drop]

/-- `algo_sort` on Int elements: sorted and a permutation,
    for every input. -/
theorem algoSortModel_spec (l : List Int) :
    AlgoSortedBy id (algoMsortBy id l)
      ∧ (algoMsortBy id l).Perm l :=
  ⟨(algoMsortBy_spec id l).1, (algoMsortBy_spec id l).2.1⟩

/-- Stability read on tagged elements: sorting pairs by their
    first component keeps each key's tags in input order, for
    every input — the surface's "equal elements keep their
    input order". -/
theorem algoSortModel_stable (l : List (Int × Int)) (k : Int) :
    (algoMsortBy Prod.fst l).filter
        (fun p => decide (p.1 = k))
      = l.filter (fun p => decide (p.1 = k)) :=
  (algoMsortBy_spec Prod.fst l).2.2 k

/-- The golden algo data, sorted by the model: the same list
    `algo_sort` prints in tests/golden/stdlib/algo.xp. -/
theorem algoSortModel_golden :
    algoMsortBy id [7, 2, 9, 2, 5, 2, 8, 1]
      = [1, 2, 2, 2, 5, 7, 8, 9] := by
  simp [algoMsortBy, algoMergeBy]

/-- Stability on a concrete tagged input: the three key-2
    tags 10, 20, 30 keep their order. -/
theorem algoSortModel_stable_example :
    algoMsortBy Prod.fst
        [(2, 10), (1, 99), (2, 20), (3, 7), (2, 30)]
      = [(1, 99), (2, 10), (2, 20), (2, 30), (3, 7)] := by
  simp [algoMsortBy, algoMergeBy]

/- ── Binary heap ─────────────────────────────────────────────── -/

/-- Binary heap as a tree (see the correspondence note at the
    head of this section for what this abstracts). -/
inductive AlgoHeap where
  | empty : AlgoHeap
  | node (v : Int) (l r : AlgoHeap) : AlgoHeap

/-- The elements of a heap, root first. -/
def AlgoHeap.elems : AlgoHeap → List Int
  | .empty => []
  | .node v l r => v :: (l.elems ++ r.elems)

/-- The heap invariant: every root is ≤ everything below it,
    recursively — the property `heap_sift_up_dir` /
    `heap_sift_down_dir` maintain in the Vec layout. -/
def AlgoHeap.Ordered : AlgoHeap → Prop
  | .empty => True
  | .node v l r =>
      (∀ x ∈ l.elems, v ≤ x) ∧ (∀ x ∈ r.elems, v ≤ x)
        ∧ l.Ordered ∧ r.Ordered

/-- Push: descend one path, bubbling the smaller of the new
    element and each root upward — sift-up's swap rule. -/
def AlgoHeap.insert (x : Int) : AlgoHeap → AlgoHeap
  | .empty => .node x .empty .empty
  | .node v l r =>
      if x < v then .node x (l.insert v) r
      else .node v (l.insert x) r

/-- Meld two heaps by promoting the smaller root — the
    heap-order restoration pop performs. -/
def AlgoHeap.merge : AlgoHeap → AlgoHeap → AlgoHeap
  | .empty, t => t
  | t, .empty => t
  | .node v l r, .node w l' r' =>
      if v ≤ w then .node v (AlgoHeap.merge l (.node w l' r')) r
      else .node w (AlgoHeap.merge (.node v l r) l') r'
termination_by a b => a.elems.length + b.elems.length
decreasing_by
  · simp only [AlgoHeap.elems, List.length_cons,
      List.length_append]; omega
  · simp only [AlgoHeap.elems, List.length_cons,
      List.length_append]; omega

/-- Pop: the root, with the sub-heaps melded — `heap_pop`. -/
def AlgoHeap.pop : AlgoHeap → Option (Int × AlgoHeap)
  | .empty => none
  | .node v l r => some (v, AlgoHeap.merge l r)

/-- Push adds exactly the pushed element. -/
theorem AlgoHeap.insert_elems_perm :
    ∀ (x : Int) (t : AlgoHeap),
      (t.insert x).elems.Perm (x :: t.elems) := by
  intro x t
  induction t generalizing x with
  | empty => simp [AlgoHeap.insert, AlgoHeap.elems]
  | node v l r ihl _ =>
      by_cases h : x < v
      · simp only [AlgoHeap.insert, h, ite_true, AlgoHeap.elems]
        exact List.Perm.cons x
          ((ihl v).append (List.Perm.refl _))
      · simp only [AlgoHeap.insert, h, ite_false, AlgoHeap.elems]
        exact (List.Perm.cons v
          ((ihl x).append (List.Perm.refl _))).trans
          (List.Perm.swap x v _)

/-- Push preserves the heap invariant, for every heap and
    element. -/
theorem AlgoHeap.insert_ordered :
    ∀ (x : Int) (t : AlgoHeap), t.Ordered → (t.insert x).Ordered := by
  intro x t
  induction t generalizing x with
  | empty => intro _; simp [AlgoHeap.insert, AlgoHeap.Ordered,
      AlgoHeap.elems]
  | node v l r ihl _ =>
      intro ht
      obtain ⟨hvl, hvr, hl, hr⟩ := ht
      by_cases h : x < v
      · simp only [AlgoHeap.insert, h, ite_true, AlgoHeap.Ordered]
        refine ⟨?_, fun y hy => Int.le_trans (by omega) (hvr y hy),
          ihl v hl, hr⟩
        intro y hy
        have hy' : y ∈ v :: l.elems :=
          (AlgoHeap.insert_elems_perm v l).mem_iff.mp hy
        simp only [List.mem_cons] at hy'
        rcases hy' with rfl | hy'
        · omega
        · exact Int.le_trans (by omega) (hvl y hy')
      · simp only [AlgoHeap.insert, h, ite_false, AlgoHeap.Ordered]
        refine ⟨?_, hvr, ihl x hl, hr⟩
        intro y hy
        have hy' : y ∈ x :: l.elems :=
          (AlgoHeap.insert_elems_perm x l).mem_iff.mp hy
        simp only [List.mem_cons] at hy'
        rcases hy' with rfl | hy'
        · exact by omega
        · exact hvl y hy'

/-- Meld neither drops, duplicates nor invents elements. -/
theorem AlgoHeap.merge_elems_perm :
    ∀ a b, (AlgoHeap.merge a b).elems.Perm (a.elems ++ b.elems) := by
  intro a b
  induction a, b using AlgoHeap.merge.induct with
  | case1 t => simp [AlgoHeap.merge, AlgoHeap.elems]
  | case2 t _ => simp [AlgoHeap.merge, AlgoHeap.elems]
  | case3 v l r w l' r' h ih =>
      simp only [AlgoHeap.merge, h, ite_true, AlgoHeap.elems]
      exact List.Perm.cons v
        ((ih.append (List.Perm.refl _)).trans
          (by show (l.elems ++ (AlgoHeap.node w l' r').elems
                  ++ r.elems).Perm
                ((l.elems ++ r.elems)
                  ++ w :: (l'.elems ++ r'.elems))
              simp only [List.append_assoc, AlgoHeap.elems]
              exact List.Perm.append (List.Perm.refl _)
                List.perm_append_comm))
  | case4 v l r w l' r' h ih =>
      simp only [AlgoHeap.merge, h, ite_false, AlgoHeap.elems]
      show (w :: ((AlgoHeap.merge (AlgoHeap.node v l r) l').elems
            ++ r'.elems)).Perm
          ((v :: (l.elems ++ r.elems))
            ++ w :: (l'.elems ++ r'.elems))
      exact (List.Perm.cons w
        ((ih.append (List.Perm.refl _)).trans
          (by show (((AlgoHeap.node v l r).elems
                  ++ l'.elems) ++ r'.elems).Perm
                ((v :: (l.elems ++ r.elems))
                  ++ (l'.elems ++ r'.elems))
              simp only [List.append_assoc, AlgoHeap.elems]
              exact (List.Perm.refl _)))).trans
        (List.perm_middle (a := w)
          (l₁ := v :: (l.elems ++ r.elems))
          (l₂ := l'.elems ++ r'.elems)).symm

/-- Meld preserves the heap invariant, for every pair of
    heaps. -/
theorem AlgoHeap.merge_ordered :
    ∀ a b, a.Ordered → b.Ordered → (AlgoHeap.merge a b).Ordered := by
  intro a b
  induction a, b using AlgoHeap.merge.induct with
  | case1 t => intro _ ht; simpa [AlgoHeap.merge] using ht
  | case2 t _ => intro ht _; simpa [AlgoHeap.merge] using ht
  | case3 v l r w l' r' h ih =>
      intro ha hb
      obtain ⟨hvl, hvr, hl, hr⟩ := ha
      simp only [AlgoHeap.merge, h, ite_true, AlgoHeap.Ordered]
      refine ⟨?_, hvr, ih hl hb, hr⟩
      intro y hy
      have hy' : y ∈ l.elems ++ (AlgoHeap.node w l' r').elems :=
        (AlgoHeap.merge_elems_perm l _).mem_iff.mp hy
      simp only [AlgoHeap.elems, List.mem_append,
        List.mem_cons] at hy'
      obtain ⟨hwl, hwr, _, _⟩ := hb
      rcases hy' with hy' | rfl | hy' | hy'
      · exact hvl y hy'
      · exact h
      · exact Int.le_trans h (hwl y hy')
      · exact Int.le_trans h (hwr y hy')
  | case4 v l r w l' r' h ih =>
      intro ha hb
      obtain ⟨hwl, hwr, hl', hr'⟩ := hb
      have hwv : w ≤ v := by omega
      simp only [AlgoHeap.merge, h, ite_false, AlgoHeap.Ordered]
      refine ⟨?_, hwr, ih ha hl', hr'⟩
      intro y hy
      have hy' : y ∈ (AlgoHeap.node v l r).elems ++ l'.elems :=
        (AlgoHeap.merge_elems_perm _ l').mem_iff.mp hy
      simp only [AlgoHeap.elems, List.mem_append,
        List.mem_cons] at hy'
      obtain ⟨hvl, hvr, _, _⟩ := ha
      rcases hy' with (rfl | hy' | hy') | hy'
      · exact hwv
      · exact Int.le_trans hwv (hvl y hy')
      · exact Int.le_trans hwv (hvr y hy')
      · exact hwl y hy'

/-- Pop on a non-empty heap returns a minimum of the whole
    heap, leaves a heap satisfying the invariant, and removes
    exactly that element — for every heap. -/
theorem AlgoHeap.pop_spec :
    ∀ t : AlgoHeap, t.Ordered → ∀ v t', t.pop = some (v, t') →
      t'.Ordered
        ∧ (∀ x ∈ t.elems, v ≤ x)
        ∧ t.elems.Perm (v :: t'.elems) := by
  intro t ht v t' hpop
  match t, ht, hpop with
  | .node a l r, ht, hpop =>
      simp only [AlgoHeap.pop, Option.some.injEq,
        Prod.mk.injEq] at hpop
      obtain ⟨rfl, rfl⟩ := hpop
      obtain ⟨hal, har, hl, hr⟩ := ht
      refine ⟨AlgoHeap.merge_ordered l r hl hr, ?_, ?_⟩
      · intro x hx
        simp only [AlgoHeap.elems, List.mem_cons,
          List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · omega
        · exact hal x hx
        · exact har x hx
      · simp only [AlgoHeap.elems]
        exact List.Perm.cons a
          (AlgoHeap.merge_elems_perm l r).symm

/-- Drain a heap by repeated pop — `heap_sort`'s extraction
    loop. -/
def AlgoHeap.drain : AlgoHeap → List Int
  | .empty => []
  | .node v l r => v :: (AlgoHeap.merge l r).drain
termination_by t => t.elems.length
decreasing_by
  have hlen := (AlgoHeap.merge_elems_perm l r).length_eq
  simp only [AlgoHeap.elems, List.length_cons,
    List.length_append] at hlen ⊢
  omega

/-- Draining an ordered heap yields a sorted permutation of
    its elements, for every heap. -/
theorem AlgoHeap.drain_spec :
    ∀ t : AlgoHeap, t.Ordered →
      AlgoSortedBy id t.drain ∧ t.drain.Perm t.elems := by
  intro t
  induction hlen : t.elems.length using Nat.strongRecOn
    generalizing t with
  | _ n ih =>
    intro ht
    match t, ht, hlen with
    | .empty, _, _ =>
        simp [AlgoHeap.drain, AlgoHeap.elems, AlgoSortedBy]
    | .node v l r, ht, hlen =>
        obtain ⟨hvl, hvr, hl, hr⟩ := ht
        have hmergeOrd := AlgoHeap.merge_ordered l r hl hr
        have hlen' : (AlgoHeap.merge l r).elems.length < n := by
          have h := (AlgoHeap.merge_elems_perm l r).length_eq
          simp only [AlgoHeap.elems, List.length_cons,
            List.length_append] at h hlen
          omega
        obtain ⟨hsorted, hperm⟩ := ih _ hlen' _ rfl hmergeOrd
        simp only [AlgoHeap.drain]
        refine ⟨?_, ?_⟩
        · rw [AlgoSortedBy, List.pairwise_cons]
          refine ⟨?_, hsorted⟩
          intro x hx
          have hx' : x ∈ (AlgoHeap.merge l r).elems :=
            hperm.mem_iff.mp hx
          have hx'' : x ∈ l.elems ++ r.elems :=
            (AlgoHeap.merge_elems_perm l r).mem_iff.mp hx'
          simp only [List.mem_append] at hx''
          show id v ≤ id x
          rcases hx'' with hx'' | hx''
          · exact hvl x hx''
          · exact hvr x hx''
        · simp only [AlgoHeap.elems]
          exact List.Perm.cons v
            (hperm.trans (AlgoHeap.merge_elems_perm l r))

/-- Building a heap by pushing every element of a list, then
    draining it, sorts the list — `heap_sort`, for every
    input. -/
theorem algoHeapSortModel_spec (l : List Int) :
    AlgoSortedBy id
        ((l.foldl (fun t x => t.insert x) AlgoHeap.empty).drain)
      ∧ ((l.foldl (fun t x => t.insert x)
            AlgoHeap.empty).drain).Perm l := by
  have hfold : ∀ (xs : List Int) (t : AlgoHeap),
      t.Ordered →
      (xs.foldl (fun t x => t.insert x) t).Ordered
        ∧ (xs.foldl (fun t x => t.insert x) t).elems.Perm
            (xs ++ t.elems) := by
    intro xs
    induction xs with
    | nil => intro t ht; exact ⟨ht, by simp⟩
    | cons x xs ih =>
        intro t ht
        obtain ⟨hord, hperm⟩ :=
          ih (t.insert x) (AlgoHeap.insert_ordered x t ht)
        refine ⟨hord, hperm.trans ?_⟩
        simp only [List.cons_append]
        exact (List.Perm.append (List.Perm.refl _)
          (AlgoHeap.insert_elems_perm x t)).trans
          List.perm_middle
  obtain ⟨hord, hperm⟩ := hfold l AlgoHeap.empty trivial
  obtain ⟨hsorted, hdrain⟩ := AlgoHeap.drain_spec _ hord
  exact ⟨hsorted, hdrain.trans (hperm.trans (by simp [AlgoHeap.elems]))⟩

/-- The golden heap sequence: pushing 5, 1, 4, 1, 3 and
    popping to empty yields 1, 1, 3, 4, 5 — the
    `heap_pop_order` line of tests/golden/stdlib/algo.xp. -/
theorem algoHeap_golden :
    (([5, 1, 4, 1, 3].foldl (fun t x => t.insert x)
        AlgoHeap.empty).drain) = [1, 1, 3, 4, 5] := by
  simp [AlgoHeap.drain, AlgoHeap.merge, AlgoHeap.insert]



/- ── Binary heap, array (Vec) layout ─────────────────────────

   The tree model above proves the heap-order invariant
   abstractly; this section proves it for the surface's own
   layout.  `AlgoHeapArr` mirrors library/algo/algo.xh
   verbatim in index arithmetic: parent (i-1)/2, children
   2i+1 / 2i+2, `heap_before` as `before` with the
   `largest : Bool` direction parameter (min-heap and
   max-heap are the same machinery, as on the surface --
   both are proved, neither is a dual-reading remark),
   sift-up swapping with the parent while the child is
   before it, sift-down choosing the before-most child
   (`chooseTop` is the surface's two top-updates), push
   appending then sifting up from the last index, pop
   taking the root, moving the last element to the root
   and sifting down.  `HeapArr largest l` is the layout
   invariant: every in-bounds child is below its parent in
   the chosen direction.

   Proved for every list and both directions: sift-up and
   sift-down restore the invariant from their stated
   one-edge/one-node violations, preserving length and
   permutation; push preserves it (`pushArr_heap`); pop
   preserves it, returns the root, which is an extremum of
   the whole array (`heapArr_root_extremum`: minimum for
   min-heap, maximum for max-heap), and removes exactly
   that element (`popArr_spec`).  Bottom-up heapify is
   modelled as the surface loop itself (`heapifyDir`:
   `i = len / 2`, decrement, sift down, down to 0) and
   proved a heap permutation of its input for every list
   in both directions (`heapifyDir_spec`), via a sift-down
   correctness form relative to a parent-index bound
   (`siftDown_ge_spec`: edges below the current index are
   already heap-ordered, edges above it are not yet
   touched).  `heapifyArr`, an insertion fold over push,
   is also proved a heap permutation.  Generic element
   type is abstracted to Int, Vec to List; the surface is
   tied to this model by tests/formal/check_algo_linkage.py
   (push/pop/heapify drains, both directions, vs a sorted
   oracle, plus exact heapify layouts vs the loop oracle,
   mismatch self-test) and the golden algo/algo2 heap
   lines.  Correctness only: the bottom-up construction's
   linear-time bound is not mechanized.

   Source: Williams, "Algorithm 232: Heapsort", CACM 1964,
   cited above; Floyd, "Algorithm 245: Treesort 3", CACM
   1964 (bottom-up heap construction); Knuth, TAoCP vol. 3,
   §5.2.4.  The model and proofs are this project's own. -/

namespace AlgoHeapArr

/-- Direction-aware non-strict order: min-heap `a ≤ b`,
    max-heap `b ≤ a` (a belongs above b). -/
def leDir (largest : Bool) (a b : Int) : Prop :=
  if largest then b ≤ a else a ≤ b

/-- Surface `heap_before(a, b, largest)`: true iff a belongs
    strictly above b. -/
def before (largest : Bool) (a b : Int) : Bool :=
  if largest then decide (b < a) else decide (a < b)

theorem leDir_refl (largest : Bool) (a : Int) : leDir largest a a := by
  cases largest <;> simp [leDir]

theorem leDir_trans {largest : Bool} {a b c : Int}
    (h₁ : leDir largest a b) (h₂ : leDir largest b c) :
    leDir largest a c := by
  cases largest <;> simp_all [leDir] <;> omega

theorem before_leDir {largest : Bool} {a b : Int}
    (h : before largest a b = true) : leDir largest a b := by
  cases largest <;> simp_all [before, leDir] <;> omega

theorem not_before_leDir {largest : Bool} {a b : Int}
    (h : before largest a b = false) : leDir largest b a := by
  cases largest <;> simp_all [before, leDir] <;> omega

/-- Element at index `i` (0 outside bounds; only used in-bounds). -/
def getAt (l : List Int) (i : Nat) : Int := l.getD i 0

/-- Array-layout heap invariant: every in-bounds child
    `2*i+1` / `2*i+2` is below its parent in the chosen direction. -/
def HeapArr (largest : Bool) (l : List Int) : Prop :=
  ∀ i c : Nat, (c = 2 * i + 1 ∨ c = 2 * i + 2) →
    c < l.length → leDir largest (getAt l i) (getAt l c)

theorem heapArr_nil (largest : Bool) : HeapArr largest [] := by
  intro i c _ hc
  simp at hc

/-- Edge form of the invariant, indexed by the child. -/
theorem heapArr_iff_edge {largest : Bool} {l : List Int} :
    HeapArr largest l ↔
      ∀ j : Nat, 0 < j → j < l.length →
        leDir largest (getAt l ((j - 1) / 2)) (getAt l j) := by
  constructor
  · intro h j hj0 hj
    have hpar : j = 2 * ((j - 1) / 2) + 1 ∨ j = 2 * ((j - 1) / 2) + 2 := by
      omega
    exact h ((j - 1) / 2) j hpar hj
  · intro h i c hc hclen
    have hc0 : 0 < c := by omega
    have hpar : (c - 1) / 2 = i := by omega
    have := h c hc0 hclen
    rwa [hpar] at this

theorem heapArr_of_edge {largest : Bool} {l : List Int}
    (h : ∀ j : Nat, 0 < j → j < l.length →
      leDir largest (getAt l ((j - 1) / 2)) (getAt l j)) :
    HeapArr largest l :=
  heapArr_iff_edge.mpr h

theorem edge_of_heapArr {largest : Bool} {l : List Int}
    (h : HeapArr largest l) :
    ∀ j : Nat, 0 < j → j < l.length →
      leDir largest (getAt l ((j - 1) / 2)) (getAt l j) :=
  heapArr_iff_edge.mp h

/-! ## Swap -/

/-- Exchange positions `i` and `j` (surface `algo_swap`). -/
def swap (l : List Int) (i j : Nat) : List Int :=
  (l.set i (getAt l j)).set j (getAt l i)

theorem length_swap (l : List Int) (i j : Nat) :
    (swap l i j).length = l.length := by
  simp [swap]

theorem at_set {l : List Int} {i j : Nat} {x : Int} (hi : i < l.length) :
    getAt (l.set i x) j = if j = i then x else getAt l j := by
  by_cases h : j = i
  · subst h
    simp [getAt, List.getD, hi]
  · have h' : ¬ i = j := fun hh => h hh.symm
    simp [getAt, List.getD, h, h']

theorem at_swap {l : List Int} {i j k : Nat}
    (hi : i < l.length) (hj : j < l.length) :
    getAt (swap l i j) k =
      if k = i then getAt l j else if k = j then getAt l i else getAt l k := by
  unfold swap
  rw [at_set (l := l.set i (getAt l j)) (i := j) (j := k)
    (by simpa using hj), at_set hi]
  by_cases h1 : k = i
  · by_cases h2 : k = j
    · subst h1; subst h2; simp
    · have h3 : ¬ i = j := fun hh => h2 (h1.trans hh)
      simp [h1, h3]
  · by_cases h2 : k = j
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem at_append_left {l : List Int} {x : Int} {i : Nat}
    (hi : i < l.length) : getAt (l ++ [x]) i = getAt l i := by
  unfold getAt
  rw [List.getD, List.getD, List.getElem?_append]
  simp [hi]

theorem at_append_last (l : List Int) (x : Int) :
    getAt (l ++ [x]) l.length = x := by
  unfold getAt
  rw [List.getD, List.getElem?_append]
  simp

/-- Auxiliary exchange-with-head permutation. -/
theorem perm_at_set_cons :
    ∀ (l : List Int) (k : Nat) (x : Int), k < l.length →
      List.Perm (getAt l k :: l.set k x) (x :: l)
  | [], k, _, hk => by simp at hk
  | y :: ys, 0, x, _ => by
      simp [getAt]
      exact List.Perm.swap x y ys
  | y :: ys, k + 1, x, hk => by
      have hk' : k < ys.length := by simpa using hk
      have ih := perm_at_set_cons ys k x hk'
      simp only [List.length_cons] at hk
      show List.Perm (getAt (y :: ys) (k + 1) :: (y :: ys).set (k + 1) x)
        (x :: y :: ys)
      rw [show getAt (y :: ys) (k + 1) = getAt ys k from rfl,
        show (y :: ys).set (k + 1) x = y :: ys.set k x from rfl]
      exact List.Perm.trans (List.Perm.swap y (getAt ys k) (ys.set k x))
        (List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y ys))

theorem perm_swap :
    ∀ (l : List Int) (i j : Nat), i < l.length → j < l.length →
      List.Perm (swap l i j) l
  | [], i, _, hi, _ => by simp at hi
  | x :: xs, 0, 0, _, _ => by
      simp [swap, getAt]
  | x :: xs, 0, j + 1, _, hj => by
      have hj' : j < xs.length := by simpa using hj
      show List.Perm (swap (x :: xs) 0 (j + 1)) (x :: xs)
      rw [show swap (x :: xs) 0 (j + 1) = getAt xs j :: xs.set j x from rfl]
      exact perm_at_set_cons xs j x hj'
  | x :: xs, i + 1, 0, hi, _ => by
      have hi' : i < xs.length := by simpa using hi
      show List.Perm (swap (x :: xs) (i + 1) 0) (x :: xs)
      rw [show swap (x :: xs) (i + 1) 0 = getAt xs i :: xs.set i x from rfl]
      exact perm_at_set_cons xs i x hi'
  | x :: xs, i + 1, j + 1, hi, hj => by
      have hi' : i < xs.length := by simpa using hi
      have hj' : j < xs.length := by simpa using hj
      show List.Perm (swap (x :: xs) (i + 1) (j + 1)) (x :: xs)
      rw [show swap (x :: xs) (i + 1) (j + 1) = x :: swap xs i j from rfl]
      exact List.Perm.cons x (perm_swap xs i j hi' hj')


theorem at_swap_fst {l : List Int} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) :
    getAt (swap l i j) i = getAt l j := by
  rw [at_swap hi hj]
  simp

theorem at_swap_snd {l : List Int} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) :
    getAt (swap l i j) j = getAt l i := by
  rw [at_swap hi hj]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem at_swap_of_ne {l : List Int} {i j k : Nat}
    (hi : i < l.length) (hj : j < l.length)
    (hki : k ≠ i) (hkj : k ≠ j) :
    getAt (swap l i j) k = getAt l k := by
  rw [at_swap hi hj]
  simp [hki, hkj]

/-! ## Sift up (surface `heap_sift_up_dir`) -/

/-- Fuelled sift-up: while `i > 0`, swap with parent `(i-1)/2`
    iff the child is strictly before the parent. -/
def siftUp (largest : Bool) : Nat → List Int → Nat → List Int
  | 0, l, _ => l
  | fuel + 1, l, i =>
      if i = 0 then l
      else if before largest (getAt l i) (getAt l ((i - 1) / 2)) = true then
        siftUp largest fuel (swap l i ((i - 1) / 2)) ((i - 1) / 2)
      else l

/-- Sift-up correctness.  Precondition: every heap edge holds
    except possibly the edge into `i`, and the parent of `i`
    is already above the children of `i` (vacuous for the fresh
    leaf in push; preserved as the element climbs). -/
theorem siftUp_spec {largest : Bool} :
    ∀ (fuel : Nat) (l : List Int) (i : Nat),
      i < l.length → i < fuel →
      (∀ j : Nat, 0 < j → j < l.length → j ≠ i →
        leDir largest (getAt l ((j - 1) / 2)) (getAt l j)) →
      (∀ c : Nat, (c = 2 * i + 1 ∨ c = 2 * i + 2) → c < l.length →
        0 < i → leDir largest (getAt l ((i - 1) / 2)) (getAt l c)) →
      HeapArr largest (siftUp largest fuel l i) ∧
        (siftUp largest fuel l i).length = l.length ∧
        List.Perm (siftUp largest fuel l i) l
  | 0, _, i, _, hf, _, _ => absurd hf (Nat.not_lt_zero i)
  | fuel + 1, l, i, hi, hf, hedge, hchild => by
      by_cases hi0 : i = 0
      · subst hi0
        have hstep : siftUp largest (fuel + 1) l 0 = l := by
          simp [siftUp]
        rw [hstep]
        refine ⟨?_, rfl, List.Perm.refl l⟩
        apply heapArr_of_edge
        intro j hj0 hjlen
        exact hedge j hj0 hjlen (Nat.ne_of_gt hj0)
      · have hi0' : 0 < i := Nat.pos_of_ne_zero hi0
        by_cases hb :
            before largest (getAt l i) (getAt l ((i - 1) / 2)) = true
        · generalize hpdef : (i - 1) / 2 = p
          rw [hpdef] at hb hchild
          have hp_lt : p < i := by omega
          have hp_len : p < l.length := Nat.lt_trans hp_lt hi
          have hstep : siftUp largest (fuel + 1) l i =
              siftUp largest fuel (swap l i p) p := by
            simp [siftUp, hi0, hpdef, hb]
          rw [hstep]
          have hedge' : ∀ j : Nat, 0 < j → j < (swap l i p).length →
              j ≠ p →
              leDir largest (getAt (swap l i p) ((j - 1) / 2))
                (getAt (swap l i p) j) := by
            intro j hj0 hjlen hjp
            rw [length_swap] at hjlen
            by_cases hji : j = i
            · subst hji
              rw [hpdef,
                at_swap_snd hi hp_len, at_swap_fst hi hp_len]
              exact before_leDir hb
            · by_cases hpar_p : (j - 1) / 2 = p
              · rw [hpar_p, at_swap_snd hi hp_len,
                  at_swap_of_ne hi hp_len hji hjp]
                have h2 := hedge j hj0 hjlen hji
                rw [hpar_p] at h2
                exact leDir_trans (before_leDir hb) h2
              · by_cases hpar_i : (j - 1) / 2 = i
                · have hj_child : j = 2 * i + 1 ∨ j = 2 * i + 2 := by
                    omega
                  rw [hpar_i, at_swap_fst hi hp_len,
                    at_swap_of_ne hi hp_len hji hjp]
                  exact hchild j hj_child hjlen hi0'
                · rw [at_swap_of_ne hi hp_len hpar_i hpar_p,
                    at_swap_of_ne hi hp_len hji hjp]
                  exact hedge j hj0 hjlen hji
          have hchild' : ∀ c : Nat, (c = 2 * p + 1 ∨ c = 2 * p + 2) →
              c < (swap l i p).length → 0 < p →
              leDir largest (getAt (swap l i p) ((p - 1) / 2))
                (getAt (swap l i p) c) := by
            intro c hc hclen hp0
            rw [length_swap] at hclen
            have hg_ne_i : (p - 1) / 2 ≠ i := by omega
            have hg_ne_p : (p - 1) / 2 ≠ p := by omega
            rw [at_swap_of_ne hi hp_len hg_ne_i hg_ne_p]
            by_cases hci : c = i
            · subst hci
              rw [at_swap_fst hi hp_len]
              exact hedge p hp0 hp_len (Nat.ne_of_lt hp_lt)
            · have hc_ne_p : c ≠ p := by omega
              rw [at_swap_of_ne hi hp_len hci hc_ne_p]
              have h2 := hedge c (by omega) hclen hci
              rw [show (c - 1) / 2 = p by omega] at h2
              exact leDir_trans
                (hedge p hp0 hp_len (Nat.ne_of_lt hp_lt)) h2
          obtain ⟨hheap, hlen, hperm⟩ :=
            siftUp_spec fuel (swap l i p) p
              (by rw [length_swap]; exact hp_len)
              (by omega) hedge' hchild'
          exact ⟨hheap, by rw [hlen, length_swap],
            hperm.trans (perm_swap l i p hi hp_len)⟩
        · have hb' :
              before largest (getAt l i) (getAt l ((i - 1) / 2)) = false := by
            cases h : before largest (getAt l i) (getAt l ((i - 1) / 2)) with
            | false => rfl
            | true => exact absurd h hb
          have hstep : siftUp largest (fuel + 1) l i = l := by
            simp [siftUp, hi0, hb']
          rw [hstep]
          refine ⟨?_, rfl, List.Perm.refl l⟩
          apply heapArr_of_edge
          intro j hj0 hjlen
          by_cases hji : j = i
          · subst hji
            exact not_before_leDir hb'
          · exact hedge j hj0 hjlen hji

/-! ## Push (surface `heap_push_dir`) -/

/-- Append `x`, then sift up from the last index. -/
def pushArr (largest : Bool) (l : List Int) (x : Int) : List Int :=
  siftUp largest (l.length + 2) (l ++ [x]) l.length

theorem pushArr_spec {largest : Bool} {l : List Int} {x : Int}
    (h : HeapArr largest l) :
    HeapArr largest (pushArr largest l x) ∧
      (pushArr largest l x).length = l.length + 1 ∧
      List.Perm (pushArr largest l x) (x :: l) := by
  unfold pushArr
  have hlen_app : (l ++ [x]).length = l.length + 1 := by simp
  obtain ⟨hheap, hlen, hperm⟩ :=
    siftUp_spec (l.length + 2) (l ++ [x]) l.length
      (by rw [hlen_app]; omega) (by omega)
      (by
        intro j hj0 hjlen hjne
        rw [hlen_app] at hjlen
        have hj : j < l.length := by omega
        have hpar : (j - 1) / 2 < l.length := by omega
        rw [at_append_left hpar, at_append_left hj]
        exact edge_of_heapArr h j hj0 hj)
      (by
        intro c hc hclen _
        rw [hlen_app] at hclen
        omega)
  refine ⟨hheap, by rw [hlen, hlen_app], ?_⟩
  exact hperm.trans List.perm_append_comm

theorem pushArr_heap {largest : Bool} {l : List Int} {x : Int}
    (h : HeapArr largest l) : HeapArr largest (pushArr largest l x) :=
  (pushArr_spec h).1



/-! ## Sift down (surface `heap_sift_down_dir`) -/

/-- One surface top-update: `if c < len && heap_before(h[c], h[top])
    then top = c`. -/
def chooseTop (largest : Bool) (l : List Int) (top c : Nat) : Nat :=
  if decide (c < l.length) && before largest (getAt l c) (getAt l top) then
    c
  else top

theorem chooseTop_spec {largest : Bool} {l : List Int} {top c : Nat} :
    (chooseTop largest l top c = top ∨ chooseTop largest l top c = c) ∧
      leDir largest (getAt l (chooseTop largest l top c)) (getAt l top) ∧
      (c < l.length →
        leDir largest (getAt l (chooseTop largest l top c)) (getAt l c)) ∧
      (chooseTop largest l top c ≠ top →
        chooseTop largest l top c < l.length) := by
  by_cases h :
      (decide (c < l.length) &&
        before largest (getAt l c) (getAt l top)) = true
  · have hc_len : c < l.length := by
      have h1 := (Bool.and_eq_true_iff.mp h).1
      simpa using h1
    have hb : before largest (getAt l c) (getAt l top) = true :=
      (Bool.and_eq_true_iff.mp h).2
    have htop : chooseTop largest l top c = c := by
      simp [chooseTop, h]
    rw [htop]
    exact ⟨Or.inr rfl, before_leDir hb,
      fun _ => leDir_refl largest _, fun _ => hc_len⟩
  · have h' :
        (decide (c < l.length) &&
          before largest (getAt l c) (getAt l top)) = false := by
      cases hv : (decide (c < l.length) &&
          before largest (getAt l c) (getAt l top)) with
      | false => rfl
      | true => exact absurd hv h
    have htop : chooseTop largest l top c = top := by
      simp [chooseTop, h']
    rw [htop]
    refine ⟨Or.inl rfl, leDir_refl largest _, ?_, fun hh => absurd rfl hh⟩
    intro hc_len
    have hb : before largest (getAt l c) (getAt l top) = false := by
      cases hv : before largest (getAt l c) (getAt l top) with
      | false => rfl
      | true =>
          have : (decide (c < l.length) &&
              before largest (getAt l c) (getAt l top)) = true := by
            simp [hc_len, hv]
          exact absurd this h
    exact not_before_leDir hb

/-- Surface top selection: start at `i`, challenge with left
    `2*i+1`, then with right `2*i+2`. -/
def topIdx (largest : Bool) (l : List Int) (i : Nat) : Nat :=
  chooseTop largest l
    (chooseTop largest l i (2 * i + 1)) (2 * i + 2)

theorem topIdx_spec {largest : Bool} {l : List Int} {i : Nat} :
    (topIdx largest l i = i ∨ topIdx largest l i = 2 * i + 1 ∨
      topIdx largest l i = 2 * i + 2) ∧
      leDir largest (getAt l (topIdx largest l i)) (getAt l i) ∧
      (∀ c : Nat, (c = 2 * i + 1 ∨ c = 2 * i + 2) → c < l.length →
        leDir largest (getAt l (topIdx largest l i)) (getAt l c)) ∧
      (topIdx largest l i ≠ i → topIdx largest l i < l.length) := by
  obtain ⟨h1_cases, h1_le, h1_child, h1_len⟩ :=
    chooseTop_spec (largest := largest) (l := l) (top := i)
      (c := 2 * i + 1)
  obtain ⟨h2_cases, h2_le, h2_child, h2_len⟩ :=
    chooseTop_spec (largest := largest) (l := l)
      (top := chooseTop largest l i (2 * i + 1)) (c := 2 * i + 2)
  unfold topIdx
  refine ⟨?_, leDir_trans h2_le h1_le, ?_, ?_⟩
  · rcases h2_cases with h2 | h2
    · rw [h2]
      rcases h1_cases with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · intro c hc hc_len
    rcases hc with rfl | rfl
    · exact leDir_trans h2_le (h1_child hc_len)
    · exact h2_child hc_len
  · intro hne
    rcases h2_cases with h2 | h2
    · rw [h2] at hne ⊢
      exact h1_len hne
    · have hlen2 := h2_len (by
        intro hh
        rw [h2] at hh
        rcases h1_cases with h1 | h1 <;> omega)
      rw [h2] at hlen2 ⊢
      exact hlen2

/-- Fuelled sift-down: swap with the chosen top child until
    the top stays at `i`. -/
def siftDown (largest : Bool) : Nat → List Int → Nat → List Int
  | 0, l, _ => l
  | fuel + 1, l, i =>
      if topIdx largest l i = i then l
      else siftDown largest fuel (swap l i (topIdx largest l i))
        (topIdx largest l i)

/-- Sift-down correctness, with the edge into `root` exempted
    (for pop, `root = t = 0`, so nothing is exempt in effect).
    Precondition: every heap edge holds except possibly edges
    from `t` to its children and the edge into `root`; if
    `t ≠ root`, the parent of `t` is already above `t`'s
    children. -/
theorem siftDown_spec {largest : Bool} :
    ∀ (fuel : Nat) (l : List Int) (t root : Nat),
      t < l.length → root ≤ t → l.length - t < fuel →
      (∀ j : Nat, 0 < j → j < l.length → j ≠ root → (j - 1) / 2 ≠ t →
        leDir largest (getAt l ((j - 1) / 2)) (getAt l j)) →
      (t = root ∨ ∀ c : Nat, (c = 2 * t + 1 ∨ c = 2 * t + 2) →
        c < l.length →
        leDir largest (getAt l ((t - 1) / 2)) (getAt l c)) →
      (∀ j : Nat, 0 < j → j < (siftDown largest fuel l t).length →
        j ≠ root →
        leDir largest
          (getAt (siftDown largest fuel l t) ((j - 1) / 2))
          (getAt (siftDown largest fuel l t) j)) ∧
        (siftDown largest fuel l t).length = l.length ∧
        List.Perm (siftDown largest fuel l t) l
  | 0, l, t, _, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, l, t, root, ht, hroot, hf, hedge, hpar => by
      obtain ⟨htop_cases, htop_le, htop_child, htop_len⟩ :=
        topIdx_spec (largest := largest) (l := l) (i := t)
      by_cases htop : topIdx largest l t = t
      · have hstep : siftDown largest (fuel + 1) l t = l := by
          simp [siftDown, htop]
        rw [hstep]
        refine ⟨?_, rfl, List.Perm.refl l⟩
        intro j hj0 hjlen hjroot
        by_cases hpar_t : (j - 1) / 2 = t
        · have hj_child : j = 2 * t + 1 ∨ j = 2 * t + 2 := by omega
          rw [hpar_t, ← htop]
          exact htop_child j hj_child hjlen
        · exact hedge j hj0 hjlen hjroot hpar_t
      · generalize hcdef : topIdx largest l t = c
        rw [hcdef] at htop_cases htop_le htop_child htop_len htop
        have hc_child : c = 2 * t + 1 ∨ c = 2 * t + 2 := by
          rcases htop_cases with h | h | h
          · exact absurd h htop
          · exact Or.inl h
          · exact Or.inr h
        have hc_len : c < l.length := htop_len htop
        have hc_gt : t < c := by omega
        have hstep : siftDown largest (fuel + 1) l t =
            siftDown largest fuel (swap l t c) c := by
          simp [siftDown, hcdef, htop]
        rw [hstep]
        have hedge' : ∀ j : Nat, 0 < j → j < (swap l t c).length →
            j ≠ root → (j - 1) / 2 ≠ c →
            leDir largest (getAt (swap l t c) ((j - 1) / 2))
              (getAt (swap l t c) j) := by
          intro j hj0 hjlen hjroot hpar_c
          rw [length_swap] at hjlen
          by_cases hjt : j = t
          · rw [hjt]
            have ht_root : t ≠ root := by omega
            have hpar_child : ∀ cc : Nat,
                (cc = 2 * t + 1 ∨ cc = 2 * t + 2) → cc < l.length →
                leDir largest (getAt l ((t - 1) / 2)) (getAt l cc) := by
              rcases hpar with h | h
              · exact absurd h ht_root
              · exact h
            rw [at_swap_of_ne ht hc_len (by omega) (by omega),
              at_swap_fst ht hc_len]
            exact hpar_child c hc_child hc_len
          · by_cases hpar_t : (j - 1) / 2 = t
            · have hj_child : j = 2 * t + 1 ∨ j = 2 * t + 2 := by omega
              rw [hpar_t, at_swap_fst ht hc_len]
              by_cases hjc : j = c
              · rw [hjc, at_swap_snd ht hc_len]
                exact htop_le
              · rw [at_swap_of_ne ht hc_len hjt hjc]
                exact htop_child j hj_child hjlen
            · have hjc : j ≠ c := by
                intro hh
                apply hpar_t
                rw [hh]
                omega
              rw [at_swap_of_ne ht hc_len hpar_t hpar_c,
                at_swap_of_ne ht hc_len hjt hjc]
              exact hedge j hj0 hjlen hjroot hpar_t
        have hpar' : c = root ∨ ∀ d : Nat,
            (d = 2 * c + 1 ∨ d = 2 * c + 2) →
            d < (swap l t c).length →
            leDir largest (getAt (swap l t c) ((c - 1) / 2))
              (getAt (swap l t c) d) := by
          refine Or.inr ?_
          intro d hd hdlen
          rw [length_swap] at hdlen
          rw [show (c - 1) / 2 = t by omega, at_swap_fst ht hc_len,
            at_swap_of_ne ht hc_len (by omega) (by omega)]
          have h2 := hedge d (by omega) hdlen (by omega) (by omega)
          rwa [show (d - 1) / 2 = c by omega] at h2
        obtain ⟨hedges, hlen, hperm⟩ :=
          siftDown_spec fuel (swap l t c) c root
            (by rw [length_swap]; exact hc_len)
            (by omega)
            (by rw [length_swap]; omega)
            hedge' hpar'
        exact ⟨hedges, by rw [hlen, length_swap],
          hperm.trans (perm_swap l t c ht hc_len)⟩

/-- Sift-down from the root restores the full heap invariant
    when every edge except those from the root already holds. -/
theorem siftDown_zero_spec {largest : Bool} {l : List Int}
    (hl : 0 < l.length)
    (hedge : ∀ j : Nat, 0 < j → j < l.length → (j - 1) / 2 ≠ 0 →
      leDir largest (getAt l ((j - 1) / 2)) (getAt l j)) :
    HeapArr largest (siftDown largest (l.length + 1) l 0) ∧
      (siftDown largest (l.length + 1) l 0).length = l.length ∧
      List.Perm (siftDown largest (l.length + 1) l 0) l := by
  obtain ⟨hedges, hlen, hperm⟩ :=
    siftDown_spec (l.length + 1) l 0 0 hl (Nat.le_refl 0)
      (by omega)
      (by
        intro j hj0 hjlen _ hpar
        exact hedge j hj0 hjlen hpar)
      (Or.inl rfl)
  refine ⟨?_, hlen, hperm⟩
  apply heapArr_of_edge
  intro j hj0 hjlen
  exact hedges j hj0 hjlen (Nat.ne_of_gt hj0)



/-! ## Root extremum -/

theorem heapArr_root_leDir {largest : Bool} {l : List Int}
    (h : HeapArr largest l) :
    ∀ j : Nat, j < l.length → leDir largest (getAt l 0) (getAt l j) := by
  have key : ∀ n j : Nat, j ≤ n → j < l.length →
      leDir largest (getAt l 0) (getAt l j) := by
    intro n
    induction n with
    | zero =>
        intro j hj _
        have : j = 0 := by omega
        subst this
        exact leDir_refl largest _
    | succ n ih =>
        intro j hj hjlen
        by_cases hj0 : j = 0
        · subst hj0
          exact leDir_refl largest _
        · have hpar_len : (j - 1) / 2 < l.length := by omega
          exact leDir_trans
            (ih ((j - 1) / 2) (by omega) hpar_len)
            (edge_of_heapArr h j (Nat.pos_of_ne_zero hj0) hjlen)
  intro j hjlen
  exact key j j (Nat.le_refl j) hjlen

theorem heapArr_root_extremum {largest : Bool} {l : List Int}
    (h : HeapArr largest l) :
    ∀ y : Int, y ∈ l → leDir largest (getAt l 0) y := by
  intro y hy
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
  have hjlen : j < l.length := by
    have hnot : ¬ l.length ≤ j := by
      intro hle
      have hnone : l[j]? = none := by
        rw [List.getElem?_eq_none_iff]
        exact hle
      rw [hnone] at hj
      simp at hj
    omega
  have hget : getAt l j = y := by
    unfold getAt
    rw [List.getD, hj]
    rfl
  rw [← hget]
  exact heapArr_root_leDir h j hjlen

/-! ## Pop (surface `heap_pop_dir`) -/

theorem perm_cons_append (x : Int) :
    ∀ l : List Int, List.Perm (x :: l) (l ++ [x])
  | [] => List.Perm.refl [x]
  | y :: ys =>
      List.Perm.trans (List.Perm.swap x y ys).symm
        (List.Perm.cons y (perm_cons_append x ys))

theorem perm_set_append_getAt :
    ∀ (l : List Int) (i : Nat) (x : Int), i < l.length →
      List.Perm (l.set i x ++ [getAt l i]) (l ++ [x])
  | [], i, _, hi => by simp at hi
  | y :: ys, 0, x, _ => by
      show List.Perm ((x :: ys) ++ [y]) ((y :: ys) ++ [x])
      exact List.Perm.trans (perm_cons_append x (ys ++ [y]))
        (List.Perm.trans
          (by
            have h1 : (ys ++ [y]) ++ [x] = ys ++ [y, x] := by simp
            have h2 : ys ++ [x, y] = (ys ++ [x]) ++ [y] := by simp
            rw [h1, ← h2]
            exact List.Perm.append_left ys (List.Perm.swap x y []))
          (perm_cons_append y (ys ++ [x])).symm)
  | y :: ys, i + 1, x, hi => by
      have hi' : i < ys.length := by simpa using hi
      show List.Perm (y :: (ys.set i x ++ [getAt ys i]))
        (y :: (ys ++ [x]))
      exact List.Perm.cons y (perm_set_append_getAt ys i x hi')

/-- Take the root, move the last element to the root, sift down.
    `none` on empty, matching surface `Option`. -/
def popArr (largest : Bool) (l : List Int) : Option Int × List Int :=
  if l.length = 0 then (none, [])
  else if l.dropLast.length = 0 then (some (getAt l 0), [])
  else
    (some (getAt l 0),
      siftDown largest (l.dropLast.length + 1)
        (l.dropLast.set 0 (getAt l (l.length - 1))) 0)

theorem popArr_spec {largest : Bool} {l : List Int}
    (hl : 0 < l.length) (h : HeapArr largest l) :
    HeapArr largest (popArr largest l).2 ∧
      (popArr largest l).1 = some (getAt l 0) ∧
      (popArr largest l).2.length + 1 = l.length ∧
      List.Perm ((popArr largest l).2 ++ [getAt l 0]) l ∧
      (∀ y : Int, y ∈ l → leDir largest (getAt l 0) y) := by
  have hext := heapArr_root_extremum h
  have hlne : l ≠ [] := by
    intro hh
    rw [hh] at hl
    simp at hl
  obtain ⟨a, ha⟩ : ∃ a, l.getLast? = some a := by
    cases hv : l.getLast? with
    | none =>
        rw [List.getLast?_eq_none_iff] at hv
        exact absurd hv hlne
    | some a => exact ⟨a, rfl⟩
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp ha
  subst hys
  cases ys with
  | nil =>
      have hpop : popArr largest ([] ++ [a]) = (some a, []) := by
        simp [popArr, getAt]
      rw [hpop]
      refine ⟨heapArr_nil largest, ?_, ?_, ?_, ?_⟩
      · simp [getAt]
      · simp
      · simp [getAt]
      · simpa [getAt] using hext
  | cons y ys' =>
      have hroot : getAt ((y :: ys') ++ [a]) 0 = y := rfl
      have hlast : getAt ((y :: ys') ++ [a])
          (((y :: ys') ++ [a]).length - 1) = a := by
        have hlen : ((y :: ys') ++ [a]).length - 1 = (y :: ys').length := by
          simp
        rw [hlen]
        exact at_append_last (y :: ys') a
      have hpop : popArr largest ((y :: ys') ++ [a]) =
          (some y,
            siftDown largest ((y :: ys').length + 1)
              ((y :: ys').set 0 a) 0) := by
        have hdrop : ((y :: ys') ++ [a]).dropLast = y :: ys' :=
          List.dropLast_concat
        unfold popArr
        rw [ite_eq_right (by simp), hdrop, ite_eq_right (by simp), hroot, hlast]
      rw [hpop]
      have hlen_set : ((y :: ys').set 0 a).length = (y :: ys').length := by
        simp
      obtain ⟨hheap, hlen_sift, hperm_sift⟩ :=
        siftDown_zero_spec (l := (y :: ys').set 0 a)
          (by rw [hlen_set]; simp)
          (by
            intro j hj0 hjlen hpar
            rw [hlen_set] at hjlen
            have hjne : j ≠ 0 := Nat.ne_of_gt hj0
            rw [at_set (by simp : 0 < (y :: ys').length),
              at_set (by simp : 0 < (y :: ys').length)]
            simp only [hpar, hjne, ite_false]
            rw [← at_append_left (l := y :: ys') (x := a)
                (i := (j - 1) / 2)
                (by simp only [List.length_cons] at hjlen ⊢; omega),
              ← at_append_left (l := y :: ys') (x := a) (i := j) hjlen]
            have hlc : (y :: ys').length = ys'.length + 1 := rfl
            exact edge_of_heapArr h j hj0 (by simp; omega))
      rw [hlen_set] at hheap hlen_sift hperm_sift
      refine ⟨hheap, ?_, ?_, ?_, ?_⟩
      · rw [hroot]
      · rw [hlen_sift]
        simp
      · have hperm1 : List.Perm
            (siftDown largest ((y :: ys').length + 1)
              ((y :: ys').set 0 a) 0 ++ [y])
            ((y :: ys').set 0 a ++ [y]) :=
          List.Perm.append_right [y] hperm_sift
        have hperm2 : List.Perm ((y :: ys').set 0 a ++ [y])
            ((y :: ys') ++ [a]) := by
          have := perm_set_append_getAt (y :: ys') 0 a (by simp)
          simpa [getAt] using this
        rw [hroot]
        exact hperm1.trans hperm2
      · rwa [hroot] at hext

theorem popArr_heap {largest : Bool} {l : List Int}
    (hl : 0 < l.length) (h : HeapArr largest l) :
    HeapArr largest (popArr largest l).2 :=
  (popArr_spec hl h).1

theorem popArr_empty (largest : Bool) :
    popArr largest [] = (none, []) := rfl

/-! ## Heapify (insertion fold; see header note) -/

/-- Insertion-fold heapify over `pushArr`: a heap permutation
    by insertion.  The surface bottom-up `heapify_dir` loop
    itself is `heapifyDir` below. -/
def heapifyArr (largest : Bool) (l : List Int) : List Int :=
  l.foldl (pushArr largest) []

theorem heapifyArr_spec {largest : Bool} {l : List Int} :
    HeapArr largest (heapifyArr largest l) ∧
      List.Perm (heapifyArr largest l) l ∧
      (heapifyArr largest l).length = l.length := by
  have key : ∀ (xs acc : List Int), HeapArr largest acc →
      HeapArr largest (xs.foldl (pushArr largest) acc) ∧
        List.Perm (xs.foldl (pushArr largest) acc) (xs ++ acc) := by
    intro xs
    induction xs with
    | nil =>
        intro acc hacc
        exact ⟨hacc, by simp⟩
    | cons x xs ih =>
        intro acc hacc
        have hpush := pushArr_spec (largest := largest) (l := acc)
          (x := x) hacc
        obtain ⟨hheap, hperm⟩ := ih (pushArr largest acc x) hpush.1
        refine ⟨hheap, hperm.trans ?_⟩
        exact List.Perm.trans
          (List.Perm.append_left xs hpush.2.2)
          (List.Perm.trans
            (List.perm_append_comm (l₁ := xs) (l₂ := x :: acc))
            (by
              show List.Perm (x :: (acc ++ xs)) (x :: (xs ++ acc))
              exact List.Perm.cons x
                (List.perm_append_comm (l₁ := acc) (l₂ := xs))))
  obtain ⟨hheap, hperm⟩ := key l [] (heapArr_nil largest)
  unfold heapifyArr
  refine ⟨hheap, by simpa using hperm, ?_⟩
  have hperm' : List.Perm (l.foldl (pushArr largest) []) l := by
    simpa using hperm
  exact hperm'.length_eq

/-! ## Bottom-up heapify (surface `heapify_dir`) -/

/-- Sift-down from `t` touches no position `k` before the
    first child index `2*t+1`, except `t` itself: swaps move
    to a child (`≥ 2*t+1`) and only descend from there.  This
    is what lets the bottom-up loop leave the part of the
    array above the current index alone. -/
theorem getAt_siftDown_of_ne_lt {largest : Bool} :
    ∀ (fuel : Nat) (l : List Int) (t k : Nat),
      k ≠ t → k < 2 * t + 1 →
      getAt (siftDown largest fuel l t) k = getAt l k
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, l, t, k, hkt, hk => by
      obtain ⟨htop_cases, -, -, htop_len⟩ :=
        topIdx_spec (largest := largest) (l := l) (i := t)
      by_cases htop : topIdx largest l t = t
      · have hstep : siftDown largest (fuel + 1) l t = l := by
          simp [siftDown, htop]
        rw [hstep]
      · generalize hcdef : topIdx largest l t = c
        rw [hcdef] at htop_cases htop_len htop
        have hc_child : c = 2 * t + 1 ∨ c = 2 * t + 2 := by
          rcases htop_cases with h | h | h
          · exact absurd h htop
          · exact Or.inl h
          · exact Or.inr h
        have hc_len : c < l.length := htop_len htop
        have hstep : siftDown largest (fuel + 1) l t =
            siftDown largest fuel (swap l t c) c := by
          simp [siftDown, hcdef, htop]
        rw [hstep,
          getAt_siftDown_of_ne_lt fuel (swap l t c) c k
            (by omega) (by omega)]
        exact at_swap_of_ne (by omega) hc_len hkt (by omega)

/-- A bound below the root and its children stays below the
    root after sift-down: the new root is the old root or one
    of its children, and later swaps happen below it. -/
theorem siftDown_root_bound {largest : Bool} {x : Int} :
    ∀ (fuel : Nat) (l : List Int) (t : Nat),
      t < l.length → leDir largest x (getAt l t) →
      (∀ c : Nat, (c = 2 * t + 1 ∨ c = 2 * t + 2) →
        c < l.length → leDir largest x (getAt l c)) →
      leDir largest x (getAt (siftDown largest fuel l t) t)
  | 0, _, _, _, hx, _ => hx
  | fuel + 1, l, t, ht, hx, hchild => by
      obtain ⟨htop_cases, -, -, htop_len⟩ :=
        topIdx_spec (largest := largest) (l := l) (i := t)
      by_cases htop : topIdx largest l t = t
      · have hstep : siftDown largest (fuel + 1) l t = l := by
          simp [siftDown, htop]
        rw [hstep]
        exact hx
      · generalize hcdef : topIdx largest l t = c
        rw [hcdef] at htop_cases htop_len htop
        have hc_child : c = 2 * t + 1 ∨ c = 2 * t + 2 := by
          rcases htop_cases with h | h | h
          · exact absurd h htop
          · exact Or.inl h
          · exact Or.inr h
        have hc_len : c < l.length := htop_len htop
        have hstep : siftDown largest (fuel + 1) l t =
            siftDown largest fuel (swap l t c) c := by
          simp [siftDown, hcdef, htop]
        rw [hstep,
          getAt_siftDown_of_ne_lt fuel (swap l t c) c t
            (by omega) (by omega),
          at_swap_fst ht hc_len]
        exact hchild c hc_child hc_len

/-- Sift-down correctness relative to a parent-index bound,
    the form the bottom-up loop needs: if every heap edge
    whose parent index exceeds `t` already holds (the part
    below `t` is heap-ordered; edges above `t` are not yet
    anyone's business), then after sifting down from `t`
    every edge whose parent index is at least `t` holds,
    preserving length and permutation.  The edge into `t`
    itself is the caller's to fix when it reaches `t`'s
    parent. -/
theorem siftDown_ge_spec {largest : Bool} :
    ∀ (fuel : Nat) (l : List Int) (t : Nat),
      t < l.length → l.length - t < fuel →
      (∀ j : Nat, 0 < j → j < l.length → t < (j - 1) / 2 →
        leDir largest (getAt l ((j - 1) / 2)) (getAt l j)) →
      (∀ j : Nat, 0 < j → j < (siftDown largest fuel l t).length →
        t ≤ (j - 1) / 2 →
        leDir largest
          (getAt (siftDown largest fuel l t) ((j - 1) / 2))
          (getAt (siftDown largest fuel l t) j)) ∧
        (siftDown largest fuel l t).length = l.length ∧
        List.Perm (siftDown largest fuel l t) l
  | 0, l, t, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, l, t, ht, hf, hedge => by
      obtain ⟨htop_cases, htop_le, htop_child, htop_len⟩ :=
        topIdx_spec (largest := largest) (l := l) (i := t)
      by_cases htop : topIdx largest l t = t
      · have hstep : siftDown largest (fuel + 1) l t = l := by
          simp [siftDown, htop]
        rw [hstep]
        refine ⟨?_, rfl, List.Perm.refl l⟩
        intro j hj0 hjlen hjpar
        by_cases hpar_t : (j - 1) / 2 = t
        · have hj_child : j = 2 * t + 1 ∨ j = 2 * t + 2 := by
            omega
          rw [hpar_t, ← htop]
          exact htop_child j hj_child hjlen
        · exact hedge j hj0 hjlen (by omega)
      · generalize hcdef : topIdx largest l t = c
        rw [hcdef] at htop_cases htop_le htop_child htop_len htop
        have hc_child : c = 2 * t + 1 ∨ c = 2 * t + 2 := by
          rcases htop_cases with h | h | h
          · exact absurd h htop
          · exact Or.inl h
          · exact Or.inr h
        have hc_len : c < l.length := htop_len htop
        have hc_gt : t < c := by omega
        have hstep : siftDown largest (fuel + 1) l t =
            siftDown largest fuel (swap l t c) c := by
          simp [siftDown, hcdef, htop]
        rw [hstep]
        have hedge' : ∀ j : Nat, 0 < j →
            j < (swap l t c).length → c < (j - 1) / 2 →
            leDir largest (getAt (swap l t c) ((j - 1) / 2))
              (getAt (swap l t c) j) := by
          intro j hj0 hjlen hjpar
          rw [length_swap] at hjlen
          rw [at_swap_of_ne ht hc_len (by omega) (by omega),
            at_swap_of_ne ht hc_len (by omega) (by omega)]
          exact hedge j hj0 hjlen (by omega)
        obtain ⟨hedges, hlen, hperm⟩ :=
          siftDown_ge_spec fuel (swap l t c) c
            (by rw [length_swap]; exact hc_len)
            (by rw [length_swap]; omega)
            hedge'
        refine ⟨?_, by rw [hlen, length_swap],
          hperm.trans (perm_swap l t c ht hc_len)⟩
        intro j hj0 hjlen hjpar
        have hjlen_l : j < l.length := by
          rwa [hlen, length_swap] at hjlen
        by_cases hpar_t : (j - 1) / 2 = t
        · have hj_child : j = 2 * t + 1 ∨ j = 2 * t + 2 := by
            omega
          have hroot :
              getAt (siftDown largest fuel (swap l t c) c) t =
                getAt l c := by
            rw [getAt_siftDown_of_ne_lt fuel (swap l t c) c t
                  (by omega) (by omega),
              at_swap_fst ht hc_len]
          rw [hpar_t, hroot]
          by_cases hjc : j = c
          · rw [hjc]
            exact siftDown_root_bound fuel (swap l t c) c
              (by rw [length_swap]; exact hc_len)
              (by
                rw [at_swap_snd ht hc_len]
                exact htop_le)
              (by
                intro d hd hdlen
                rw [length_swap] at hdlen
                rw [at_swap_of_ne ht hc_len (by omega) (by omega)]
                have h2 := hedge d (by omega) hdlen (by omega)
                rwa [show (d - 1) / 2 = c by omega] at h2)
          · have hj_pres :
                getAt (siftDown largest fuel (swap l t c) c) j =
                  getAt l j := by
              rw [getAt_siftDown_of_ne_lt fuel (swap l t c) c j
                    hjc (by omega),
                at_swap_of_ne ht hc_len (by omega) hjc]
            rw [hj_pres]
            exact htop_child j hj_child hjlen_l
        · by_cases hpar_c : c ≤ (j - 1) / 2
          · exact hedges j hj0 (by rwa [hlen, length_swap]) hpar_c
          · have hpar_pres :
                getAt (siftDown largest fuel (swap l t c) c)
                    ((j - 1) / 2) =
                  getAt l ((j - 1) / 2) := by
              rw [getAt_siftDown_of_ne_lt fuel (swap l t c) c
                    ((j - 1) / 2) (by omega) (by omega),
                at_swap_of_ne ht hc_len (by omega) (by omega)]
            have hj_pres :
                getAt (siftDown largest fuel (swap l t c) c) j =
                  getAt l j := by
              rw [getAt_siftDown_of_ne_lt fuel (swap l t c) c j
                    (by omega) (by omega),
                at_swap_of_ne ht hc_len (by omega) (by omega)]
            rw [hpar_pres, hj_pres]
            exact hedge j hj0 hjlen_l (by omega)

/-- The bottom-up loop, counted down: `heapifyDown largest k l`
    sifts down from `k - 1`, then `k - 2`, …, then `0` — the
    surface loop variable `i` starting at `k`, decrementing
    before each `heap_sift_down_dir`. -/
def heapifyDown (largest : Bool) : Nat → List Int → List Int
  | 0, l => l
  | k + 1, l =>
      heapifyDown largest k (siftDown largest (l.length + 1) l k)

/-- Loop invariant: if every heap edge whose parent index is
    at least `k` already holds (initially vacuous at
    `k = length / 2`, where such a child would be out of
    bounds; leaves need no work), the remaining countdown
    establishes the full invariant, preserving length and
    permutation. -/
theorem heapifyDown_spec {largest : Bool} :
    ∀ (k : Nat) (l : List Int), k ≤ l.length / 2 →
      (∀ j : Nat, 0 < j → j < l.length → k ≤ (j - 1) / 2 →
        leDir largest (getAt l ((j - 1) / 2)) (getAt l j)) →
      HeapArr largest (heapifyDown largest k l) ∧
        (heapifyDown largest k l).length = l.length ∧
        List.Perm (heapifyDown largest k l) l
  | 0, l, _, hedge =>
      ⟨heapArr_of_edge
        (fun j hj0 hjlen => hedge j hj0 hjlen (Nat.zero_le _)),
        rfl, List.Perm.refl l⟩
  | k + 1, l, hk, hedge => by
      have hk_len : k < l.length := by omega
      obtain ⟨hedges, hlen, hperm⟩ :=
        siftDown_ge_spec (l.length + 1) l k hk_len (by omega)
          (fun j hj0 hjlen hjpar =>
            hedge j hj0 hjlen (by omega))
      have hstep : heapifyDown largest (k + 1) l =
          heapifyDown largest k
            (siftDown largest (l.length + 1) l k) := rfl
      rw [hstep]
      obtain ⟨hheap, hlen2, hperm2⟩ :=
        heapifyDown_spec k (siftDown largest (l.length + 1) l k)
          (by rw [hlen]; omega)
          (fun j hj0 hjlen hjpar => hedges j hj0 hjlen hjpar)
      exact ⟨hheap, by rw [hlen2, hlen], hperm2.trans hperm⟩

/-- Surface `heapify_dir`: `i = len / 2`; while `i > 0`,
    decrement `i` and sift down from `i`.  `heapify` is the
    `false` reading, `heapify_max` the `true` one. -/
def heapifyDir (largest : Bool) (l : List Int) : List Int :=
  heapifyDown largest (l.length / 2) l

/-- Bottom-up heapify correctness, for every list and both
    directions: the result satisfies the array-layout heap
    invariant, is a permutation of the input, and preserves
    length.  (Correctness only; the linear-time bound of
    the bottom-up construction is not mechanized here.) -/
theorem heapifyDir_spec {largest : Bool} {l : List Int} :
    HeapArr largest (heapifyDir largest l) ∧
      List.Perm (heapifyDir largest l) l ∧
      (heapifyDir largest l).length = l.length := by
  obtain ⟨hheap, hlen, hperm⟩ :=
    heapifyDown_spec (l.length / 2) l (Nat.le_refl _)
      (by
        intro j hj0 hjlen hjpar
        omega)
  exact ⟨hheap, hperm, hlen⟩

theorem heapifyDir_heap {largest : Bool} {l : List Int} :
    HeapArr largest (heapifyDir largest l) :=
  heapifyDir_spec.1

example : heapifyDir false [5, 3, 8, 1, 9, 2] = [1, 3, 2, 5, 9, 8] := by
  decide
example : heapifyDir true [5, 3, 8, 1, 9, 2] = [9, 5, 8, 1, 3, 2] := by
  decide
example :
    heapifyDir false [9, 8, 7, 6, 5, 4, 3, 2, 1] =
      [1, 2, 3, 6, 5, 4, 7, 8, 9] := by
  decide
example :
    heapifyDir true [9, 8, 7, 6, 5, 4, 3, 2, 1] =
      [9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  decide
example : heapifyDir false ([] : List Int) = [] := by decide
example : heapifyDir true [5] = [5] := by decide
example : heapifyDir false [2, 1] = [1, 2] := by decide
example : heapifyDir true [1, 2] = [2, 1] := by decide
example : HeapArr false (heapifyDir false [5, 3, 8, 1, 9, 2]) :=
  heapifyDir_spec.1
example : HeapArr true (heapifyDir true [5, 3, 8, 1, 9, 2]) :=
  heapifyDir_spec.1


/-! ## Decidable check (for golden examples) -/

/-- Decidable heap check: no in-bounds child is strictly
    before its parent. -/
def heapCheck (largest : Bool) (l : List Int) : Bool :=
  (List.range l.length).all fun i =>
    (!decide (2 * i + 1 < l.length) ||
      !before largest (getAt l (2 * i + 1)) (getAt l i)) &&
    (!decide (2 * i + 2 < l.length) ||
      !before largest (getAt l (2 * i + 2)) (getAt l i))

theorem heapCheck_heap {largest : Bool} {l : List Int}
    (h : heapCheck largest l = true) : HeapArr largest l := by
  intro i c hc hclen
  unfold heapCheck at h
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true_iff] at hi
  rcases hc with rfl | rfl
  · have h1 := hi.1
    simp [hclen] at h1
    exact not_before_leDir h1
  · have h2 := hi.2
    simp [hclen] at h2
    exact not_before_leDir h2

/-! ## Golden checks (min and max) -/

example : pushArr false [2, 5, 3] 1 = [1, 2, 3, 5] := by decide
example : pushArr true [5, 2, 3] 6 = [6, 5, 3, 2] := by decide
example : heapCheck false (pushArr false [2, 5, 3] 1) = true := by decide
example : heapCheck true (pushArr true [5, 2, 3] 6) = true := by decide

example : popArr false [1, 2, 3, 5] = (some 1, [2, 5, 3]) := by decide
example : popArr false [2, 5, 3] = (some 2, [3, 5]) := by decide
example : popArr false [3, 5] = (some 3, [5]) := by decide
example : popArr false [5] = (some 5, []) := by decide
example : popArr true [6, 5, 3, 2] = (some 6, [5, 2, 3]) := by decide
example : popArr true [5, 2, 3] = (some 5, [3, 2]) := by decide
example : popArr true [3, 2] = (some 3, [2]) := by decide
example : popArr true [2] = (some 2, []) := by decide
example : heapCheck false (popArr false [1, 2, 3, 5]).2 = true := by decide
example : heapCheck true (popArr true [6, 5, 3, 2]).2 = true := by decide

example : heapifyArr false [3, 1, 2] = [1, 3, 2] := by decide
example : heapifyArr true [3, 1, 2] = [3, 1, 2] := by decide
example : heapCheck false (heapifyArr false [5, 3, 8, 1, 9, 2]) = true := by
  decide
example : heapCheck true (heapifyArr true [5, 3, 8, 1, 9, 2]) = true := by
  decide
example : HeapArr false (heapifyArr false [5, 3, 8, 1, 9, 2]) :=
  heapifyArr_spec.1
example : HeapArr true (heapifyArr true [5, 3, 8, 1, 9, 2]) :=
  heapifyArr_spec.1
example : heapCheck false (heapifyDir false [5, 3, 8, 1, 9, 2]) = true := by
  decide
example : heapCheck true (heapifyDir true [5, 3, 8, 1, 9, 2]) = true := by
  decide


end AlgoHeapArr

/- Union-find model: a partition of elements into blocks
    (list of blocks).  This abstracts the parent-array layout
    of `library/algo/algo.xh` (`uf_new`/`uf_union`/
    `uf_connected`/`uf_components`, path compression + union
    by size — Tarjan, JACM 1975) to the equivalence relation
    it maintains: two elements are connected exactly when
    they share a block.  The array layout and index
    arithmetic are not modelled; the surface is tied by the
    golden `algo` union-find lines. -/
namespace AlgoUF
abbrev UF := List (List Nat)
def ufNew (n : Nat) : UF := (List.range n).map (fun x => [x])
def blockOf (u : UF) (x : Nat) : List Nat :=
  match u.find? (fun b => x ∈ b) with
  | some b => b
  | none => []
def Connected (u : UF) (a b : Nat) : Prop :=
  ∃ blk ∈ u, a ∈ blk ∧ b ∈ blk
def ufUnion (u : UF) (a b : Nat) : UF :=
  let ba := blockOf u a
  let bb := blockOf u b
  if ba = bb then u
  else (u.filter (fun blk => blk ≠ ba ∧ blk ≠ bb)) ++ [ba ++ bb]

theorem connected_symm {u : UF} {a b : Nat} :
    Connected u a b → Connected u b a := by
  rintro ⟨blk, hblk, ha, hb⟩
  exact ⟨blk, hblk, hb, ha⟩

theorem connected_refl {u : UF} {a : Nat} {blk : List Nat}
    (hblk : blk ∈ u) (ha : a ∈ blk) : Connected u a a :=
  ⟨blk, hblk, ha, ha⟩

theorem blockOf_mem {u : UF} {x : Nat} (h : blockOf u x ≠ []) :
    blockOf u x ∈ u ∧ x ∈ blockOf u x := by
  unfold blockOf at h ⊢
  match hf : u.find? (fun b => x ∈ b) with
  | none => simp [hf] at h
  | some b =>
      simp only [hf]
      have := List.find?_some hf
      simp at this
      exact ⟨List.mem_of_find?_eq_some hf, this⟩

theorem mem_blockOf {u : UF} {x : Nat} {blk : List Nat}
    (hblk : blk ∈ u) (hx : x ∈ blk) : x ∈ blockOf u x := by
  unfold blockOf
  match hf : u.find? (fun b => x ∈ b) with
  | none =>
      have := List.find?_eq_none.mp hf blk hblk
      simp at this
      exact absurd hx this
  | some b =>
      have := List.find?_some hf
      simp only [hf]
      simpa using this

theorem blockOf_ne_empty {u : UF} {x : Nat} {blk : List Nat}
    (hblk : blk ∈ u) (hx : x ∈ blk) : blockOf u x ≠ [] := by
  intro h
  have := mem_blockOf hblk hx
  rw [h] at this
  exact List.not_mem_nil this

theorem union_connected {u : UF} {a b : Nat}
    {ba bb : List Nat} (hba : ba ∈ u) (ha : a ∈ ba)
    (hbb : bb ∈ u) (hb : b ∈ bb) :
    Connected (ufUnion u a b) a b := by
  unfold ufUnion
  by_cases h : blockOf u a = blockOf u b
  · simp only [h, if_true]
    exact ⟨blockOf u a, (blockOf_mem (blockOf_ne_empty hba ha)).1,
      mem_blockOf hba ha, h ▸ mem_blockOf hbb hb⟩
  · simp only [h, if_false]
    refine ⟨blockOf u a ++ blockOf u b, ?_, ?_, ?_⟩
    · simp
    · exact List.mem_append_left _ (mem_blockOf hba ha)
    · exact List.mem_append_right _ (mem_blockOf hbb hb)

theorem union_preserves {u : UF} {a b x y : Nat}
    (h : Connected u x y) : Connected (ufUnion u a b) x y := by
  obtain ⟨blk, hblk, hx, hy⟩ := h
  unfold ufUnion
  by_cases heq : blockOf u a = blockOf u b
  · simp only [heq, if_true]
    exact ⟨blk, hblk, hx, hy⟩
  · simp only [heq, if_false]
    by_cases h1 : blk = blockOf u a
    · refine ⟨blockOf u a ++ blockOf u b, by simp, ?_, ?_⟩
      · exact List.mem_append_left _ (h1 ▸ hx)
      · exact List.mem_append_left _ (h1 ▸ hy)
    · by_cases h2 : blk = blockOf u b
      · refine ⟨blockOf u a ++ blockOf u b, by simp, ?_, ?_⟩
        · exact List.mem_append_right _ (h2 ▸ hx)
        · exact List.mem_append_right _ (h2 ▸ hy)
      · refine ⟨blk, ?_, hx, hy⟩
        simp [List.mem_filter, hblk, h1, h2]

theorem new_connected_iff {n a b : Nat} :
    Connected (ufNew n) a b ↔ a = b ∧ a < n := by
  constructor
  · rintro ⟨blk, hblk, ha, hb⟩
    simp [ufNew] at hblk
    obtain ⟨x, hx, rfl⟩ := hblk
    simp at ha hb
    exact ⟨ha.trans hb.symm, ha ▸ hx⟩
  · rintro ⟨rfl, ha⟩
    refine ⟨[a], ?_, by simp, by simp⟩
    simp [ufNew, ha]

theorem new_components (n : Nat) : (ufNew n).length = n := by
  simp [ufNew]

theorem union_components_le (u : UF) (a b : Nat) :
    (ufUnion u a b).length ≤ u.length + 1 := by
  unfold ufUnion
  by_cases h : blockOf u a = blockOf u b
  · simp only [h, if_true]; omega
  · simp only [h, if_false]
    have := List.length_filter_le (fun blk => blk ≠ blockOf u a ∧ blk ≠ blockOf u b) u
    simp
    omega

-- golden: uf_new 5, union 0-1, union 1-2, union 3-4
theorem uf_golden :
    Connected (ufUnion (ufUnion (ufUnion (ufNew 6) 0 1) 1 2) 3 4) 0 2
    ∧ (ufUnion (ufUnion (ufUnion (ufNew 6) 0 1) 1 2) 3 4).length = 3 := by
  constructor
  · refine ⟨[0, 1, 2], ?_, by simp, by simp⟩
    decide
  · decide
end AlgoUF


/- Graph reachability / BFS model: adjacency as a function,
    reachability as the inductive closure of adjacency steps,
    and BFS as frontier layers with a visited set (Cormen et
    al., Introduction to Algorithms, BFS conventions).  This
    abstracts `graph_bfs` in `library/algo/algo.xh`: every
    node BFS returns is reachable from the start, for every
    graph and fuel (`bfs_sound`, `bfs_start_sound`), every
    reachable node is returned at some fuel
    (`bfs_complete`; together `bfs_mem_iff_reachable`), the
    result grows with fuel (`bfs_mono`), and the golden
    graph's BFS order is pinned (`bfs_golden`), its isolated
    node proved absent at every fuel.  The Vec/queue/seen
    layout and visit order beyond the golden graph are not
    modelled; the surface is tied to the specification by
    tests/formal/check_algo_linkage.py and the golden BFS
    lines.  Sources: Moore, "The shortest path through a
    maze", Proc. Int. Symp. on the Theory of Switching, 1959
    (breadth-first layering); Cormen et al. for the adjacency
    conventions.  The model and proofs are this project's
    own. -/
namespace AlgoGraph
inductive Reachable (adj : Nat → List Nat) : Nat → Nat → Prop where
  | refl (a : Nat) : Reachable adj a a
  | step {a b c : Nat} : Reachable adj a b → c ∈ adj b → Reachable adj a c

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (dedup xs).filter (fun y => y ≠ x)

theorem mem_dedup {x : Nat} {l : List Nat} :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
      simp only [dedup, List.mem_cons, List.mem_filter]
      constructor
      · rintro (rfl | ⟨h, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (ih.mp h)
      · rintro (rfl | h)
        · exact Or.inl rfl
        · by_cases hxy : x = y
          · exact Or.inl hxy
          · exact Or.inr ⟨ih.mpr h, by simp [hxy]⟩

def bfs (adj : Nat → List Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, visited => visited
  | fuel + 1, frontier, visited =>
      bfs adj fuel
        (dedup ((frontier.flatMap adj).filter
          (fun x => x ∉ visited ++ frontier)))
        (visited ++ frontier)

theorem bfs_sound {adj : Nat → List Nat} {s : Nat} :
    ∀ (fuel : Nat) (frontier visited : List Nat),
      (∀ v ∈ visited, Reachable adj s v) →
      (∀ f ∈ frontier, Reachable adj s f) →
      ∀ x ∈ bfs adj fuel frontier visited, Reachable adj s x := by
  intro fuel
  induction fuel with
  | zero =>
      intro frontier visited hv _ x hx
      exact hv x hx
  | succ fuel ih =>
      intro frontier visited hv hf x hx
      apply ih _ _ _ _ x hx
      · intro v hvv
        simp only [List.mem_append] at hvv
        rcases hvv with hvv | hvv
        · exact hv v hvv
        · exact hf v hvv
      · intro y hy
        rw [mem_dedup] at hy
        simp only [List.mem_filter, List.mem_flatMap] at hy
        obtain ⟨⟨f, hfmem, hyadj⟩, _⟩ := hy
        exact Reachable.step (hf f hfmem) hyadj

theorem bfs_start_sound {adj : Nat → List Nat} {s : Nat}
    (fuel : Nat) :
    ∀ x ∈ bfs adj fuel [s] [], Reachable adj s x := by
  apply bfs_sound
  · intro v hv; simp at hv
  · intro f hf
    simp at hf
    rw [hf]
    exact Reachable.refl s

-- The golden `algo` graph: 0→1,2 ; 1→3 ; 2→3 ; 3→4 ; 5 isolated.
def goldenAdj : Nat → List Nat
  | 0 => [1, 2]
  | 1 => [3]
  | 2 => [3]
  | 3 => [4]
  | _ => []
theorem bfs_golden : bfs goldenAdj 6 [0] [] = [0, 1, 2, 3, 4] := by
  decide
theorem bfs_golden_reachable : Reachable goldenAdj 0 4 :=
  bfs_start_sound 6 4 (by decide)

/- ── BFS completeness ──

   Proof idea.  Call a visited set "closed" (w.r.t. the current
   frontier) when every neighbour of a visited node already lies in
   `visited ++ frontier`: such nodes need no further exploration.
   The empty visited set is closed, and one BFS layer preserves
   closedness (`bfs_closed_next`): old visited nodes keep their
   neighbours inside the grown visited set, and a frontier node's
   neighbour is either already seen or lands in the next frontier
   by construction (flatMap + filter + dedup).  Hence from any
   closed configuration, a neighbour of any node BFS ever returns
   is itself returned at some fuel (`bfs_expand`, induction on
   fuel).  Completeness then follows by induction on the
   reachability derivation, one `bfs_expand` per step. -/

/-- Visited nodes are always in the result, at every fuel. -/
theorem bfs_visited_mem {adj : Nat → List Nat} :
    ∀ (fuel : Nat) (frontier visited : List Nat) {x : Nat},
      x ∈ visited → x ∈ bfs adj fuel frontier visited := by
  intro fuel
  induction fuel with
  | zero =>
      intro frontier visited x hx
      exact hx
  | succ fuel ih =>
      intro frontier visited x hx
      exact ih _ _ (List.mem_append_left frontier hx)

/-- Frontier nodes enter the visited set after one more layer. -/
theorem bfs_frontier_mem_succ {adj : Nat → List Nat}
    (fuel : Nat) (frontier visited : List Nat) {x : Nat}
    (hx : x ∈ frontier) :
    x ∈ bfs adj (fuel + 1) frontier visited :=
  bfs_visited_mem fuel _ _ (List.mem_append_right visited hx)

/-- One BFS layer preserves closedness of the visited set: after
    the step, every neighbour of a node in the new visited set
    (`visited ++ frontier`) lies in the new visited set or the
    next frontier. -/
theorem bfs_closed_next {adj : Nat → List Nat}
    {frontier visited : List Nat}
    (hclosed : ∀ v ∈ visited, ∀ c ∈ adj v, c ∈ visited ++ frontier) :
    ∀ v ∈ visited ++ frontier, ∀ c ∈ adj v,
      c ∈ (visited ++ frontier) ++
        dedup ((frontier.flatMap adj).filter
          (fun x => x ∉ visited ++ frontier)) := by
  intro v hv c hc
  rw [List.mem_append] at hv
  rcases hv with hv | hv
  · exact List.mem_append_left _ (hclosed v hv c hc)
  · by_cases hseen : c ∈ visited ++ frontier
    · exact List.mem_append_left _ hseen
    · apply List.mem_append_right
      rw [mem_dedup]
      simp only [List.mem_filter, List.mem_flatMap]
      exact ⟨⟨v, hv, hc⟩, by simp [hseen]⟩

/-- Expansion: from a closed configuration, a neighbour of any
    node BFS returns (at the given fuel) is itself returned at
    some fuel.  The closedness hypothesis is what rules out
    pre-seeded visited nodes whose neighbours were never
    explored; it holds vacuously for the usual empty start. -/
theorem bfs_expand {adj : Nat → List Nat} :
    ∀ (fuel : Nat) (frontier visited : List Nat),
      (∀ v ∈ visited, ∀ c ∈ adj v, c ∈ visited ++ frontier) →
      ∀ b c : Nat, b ∈ bfs adj fuel frontier visited →
        c ∈ adj b →
        ∃ fuel', c ∈ bfs adj fuel' frontier visited := by
  intro fuel
  induction fuel with
  | zero =>
      intro frontier visited hclosed b c hb hc
      -- `b` is already visited, so closedness puts `c` in
      -- `visited ++ frontier`, which is the fuel-1 result.
      exact ⟨1, hclosed b hb c hc⟩
  | succ fuel ih =>
      intro frontier visited hclosed b c hb hc
      obtain ⟨fuel', hf'⟩ :=
        ih _ _ (bfs_closed_next hclosed) b c hb hc
      exact ⟨fuel' + 1, hf'⟩

/-- Completeness: every node reachable from the start is returned
    by BFS at some fuel.  Induction on the reachability
    derivation; each step is one `bfs_expand` from the empty
    (vacuously closed) visited set. -/
theorem bfs_complete {adj : Nat → List Nat} {s x : Nat}
    (h : Reachable adj s x) :
    ∃ fuel, x ∈ bfs adj fuel [s] [] := by
  induction h with
  | refl =>
      exact ⟨1, by simp [bfs]⟩
  | step hb hc ih =>
      obtain ⟨fuel, hfuel⟩ := ih
      exact bfs_expand fuel [s] []
        (fun v hv => by simp at hv) _ _ hfuel hc

/-- Combined characterisation: BFS returns `x` at some fuel iff
    `x` is reachable from the start.  Forward is the existing
    `bfs_start_sound`; backward is `bfs_complete`. -/
theorem bfs_mem_iff_reachable {adj : Nat → List Nat} {s x : Nat} :
    (∃ fuel, x ∈ bfs adj fuel [s] []) ↔ Reachable adj s x := by
  constructor
  · rintro ⟨fuel, hfuel⟩
    exact bfs_start_sound fuel x hfuel
  · intro h
    exact bfs_complete h

/-- Bonus (fuel monotonicity, one step): one more layer never
    drops a returned node. -/
theorem bfs_mono_succ {adj : Nat → List Nat} :
    ∀ (fuel : Nat) (frontier visited : List Nat) {x : Nat},
      x ∈ bfs adj fuel frontier visited →
      x ∈ bfs adj (fuel + 1) frontier visited := by
  intro fuel
  induction fuel with
  | zero =>
      intro frontier visited x hx
      exact List.mem_append_left frontier hx
  | succ fuel ih =>
      intro frontier visited x hx
      exact ih _ _ hx

/-- Bonus (fuel monotonicity): more fuel returns a superset. -/
theorem bfs_mono {adj : Nat → List Nat}
    {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (frontier visited : List Nat) {x : Nat}
    (hx : x ∈ bfs adj fuel frontier visited) :
    x ∈ bfs adj fuel' frontier visited := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hle
  clear hle
  induction k with
  | zero => simpa using hx
  | succ k ih =>
      rw [show fuel + (k + 1) = (fuel + k) + 1 from by omega]
      exact bfs_mono_succ _ _ _ ih

/-- Golden graph: everything reachable from 0 is one of 0–4
    (node 5 is isolated).  Induction on the derivation; the
    finitely many cases for the predecessor are checked against
    `goldenAdj` directly. -/
theorem golden_reachable_mem {x : Nat}
    (h : Reachable goldenAdj 0 x) : x ∈ [0, 1, 2, 3, 4] := by
  induction h with
  | refl => simp
  | step hb hc ih =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
      rcases ih with rfl | rfl | rfl | rfl | rfl <;>
        simp [goldenAdj] at hc <;>
        omega

/-- Golden graph: the isolated node 5 is returned at no fuel.
    Via soundness (`bfs_start_sound`) plus `golden_reachable_mem`;
    completeness gives the converse direction for 0–4, e.g.
    `bfs_golden_complete_4` below. -/
theorem bfs_golden_isolated :
    ¬ ∃ fuel, 5 ∈ bfs goldenAdj fuel [0] [] := by
  rintro ⟨fuel, hfuel⟩
  have hmem := golden_reachable_mem (bfs_start_sound fuel 5 hfuel)
  simp at hmem

theorem bfs_golden_complete_4 :
    ∃ fuel, 4 ∈ bfs goldenAdj fuel [0] [] :=
  bfs_complete bfs_golden_reachable

end AlgoGraph

/- ── Algo stdlib model: topological sort (Kahn) ─────────────

   Correspondence with `graph_topo_sort` in
   library/algo/algo.xh.  The surface counts indegrees
   (duplicate edges counted with multiplicity), seeds a FIFO
   queue with the indegree-0 nodes in ascending id order,
   emits the queue head, decrements each out-neighbour's
   indegree and enqueues a neighbour exactly when its count
   reaches 0; it returns `Option.Some order` iff every node
   was emitted, else `Option.None`, and panics by name on an
   out-of-range neighbour.  This model abstracts the
   indegree table and the queue to the condition they
   implement -- a node is ready exactly when no
   still-remaining node has an edge to it (multiplicity is
   irrelevant to readiness, so duplicate edges change
   nothing here either) -- and emits the smallest-id ready
   node at each step (`kahn`, fuel = node count, remaining
   set starting as `List.range n`).  The emission order
   therefore differs from the surface FIFO order in general
   (golden graph: model [0, 1, 2, 3, 4, 5], surface
   [0, 5, 1, 2, 3, 4]); both are topological orders, and the
   exact surface order is pinned by
   tests/formal/check_algo_linkage.py (independent queue
   oracle) and the golden topo lines, not by this model.
   Out-of-range neighbours are the surface panic case and
   are excluded by the validity hypothesis
   (`∀ u < n, ∀ v ∈ adj u, v < n`) on the specification
   theorems; adjacency of nodes ≥ n is never consulted.

   Proved for every graph: a returned order is a permutation
   of `0..n-1` with every edge pointing forward in it
   (`topoSort_some_spec`, position read by `pos`), a
   returned order implies no directed cycle among the nodes
   (`topoSort_some_acyclic`), an acyclic graph always
   returns an order (`topoSort_some_of_acyclic`, via
   `source_exists`: every nonempty acyclic remaining set has
   a ready node), and together `topoSort_none_iff_cycle`:
   `none` iff a directed cycle exists -- the surface
   contract, both directions.  `hasCycle` mirrors
   `graph_has_cycle`.  Source: Kahn, "Topological sorting
   of large networks", CACM 5(11), 1962 (indegree queue);
   the model and proofs are this project's own. -/
namespace AlgoTopo

/-- A nonempty directed path: one or more adjacency steps. -/
inductive Path (adj : Nat → List Nat) : Nat → Nat → Prop where
  | single {a b : Nat} : b ∈ adj a → Path adj a b
  | step {a b c : Nat} : Path adj a b → c ∈ adj b → Path adj a c

/-- A directed cycle among the nodes `0..n-1`. -/
def HasCycleIn (adj : Nat → List Nat) (n : Nat) : Prop :=
  ∃ v, v < n ∧ Path adj v v

/-- First index of `v` in `l` (`l.length` when absent). -/
def pos : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, v => if x = v then 0 else pos xs v + 1

theorem pos_cons_self (v : Nat) (xs : List Nat) :
    pos (v :: xs) v = 0 := by simp [pos]

theorem pos_cons_ne {x v : Nat} (h : x ≠ v) (xs : List Nat) :
    pos (x :: xs) v = pos xs v + 1 := by simp [pos, h]

/-- Kahn emission over a remaining list: repeatedly emit the
    first remaining node with no incoming edge from a
    remaining node (the abstracted indegree-0 condition),
    removing it from the remaining set.  Fuel bounds the
    number of emissions; `topoSort` passes the node count. -/
def kahn (adj : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | fuel + 1, rem =>
      match rem.find? (fun v => decide (∀ u ∈ rem, v ∉ adj u)) with
      | none => []
      | some v => v :: kahn adj fuel (rem.erase v)

/-- The modelled `graph_topo_sort`: emit from `0..n-1` with
    fuel `n`; `some order` iff every node was emitted. -/
def topoSort (adj : Nat → List Nat) (n : Nat) : Option (List Nat) :=
  let order := kahn adj n (List.range n)
  if order.length = n then some order else none

/-- The modelled `graph_has_cycle`. -/
def hasCycle (adj : Nat → List Nat) (n : Nat) : Bool :=
  (topoSort adj n).isNone

theorem not_mem_erase_of_nodup {a : Nat} {l : List Nat}
    (h : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      rw [List.nodup_cons] at h
      by_cases hb : b = a
      · subst hb; rw [List.erase_cons_head]; exact h.1
      · rw [List.erase_cons_tail (by simp [hb])]
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hb e.symm, ih h.2⟩

theorem mem_erase_of_ne {x a : Nat} {l : List Nat}
    (hxa : x ≠ a) (hx : x ∈ l) : x ∈ l.erase a := by
  induction l with
  | nil => simp at hx
  | cons b bs ih =>
      simp only [List.mem_cons] at hx
      by_cases hb : b = a
      · subst hb; rw [List.erase_cons_head]
        rcases hx with rfl | hx
        · exact absurd rfl hxa
        · exact hx
      · rw [List.erase_cons_tail (by simp [hb])]
        simp only [List.mem_cons]
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (ih hx)

/-- Everything Kahn emits was remaining. -/
theorem kahn_subset {adj : Nat → List Nat} :
    ∀ (fuel : Nat) (rem : List Nat) {x : Nat},
      x ∈ kahn adj fuel rem → x ∈ rem := by
  intro fuel
  induction fuel with
  | zero => intro rem x hx; simp [kahn] at hx
  | succ fuel ih =>
      intro rem x hx
      simp only [kahn] at hx
      cases hf : rem.find? (fun v => decide (∀ u ∈ rem, v ∉ adj u)) with
      | none => simp [hf] at hx
      | some v =>
          simp only [hf, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact List.mem_of_find?_eq_some hf
          · exact List.mem_of_mem_erase (ih _ hx)

/-- Kahn emits no node twice (from a duplicate-free
    remaining set, as `List.range n` is). -/
theorem kahn_nodup {adj : Nat → List Nat} :
    ∀ (fuel : Nat) (rem : List Nat), rem.Nodup →
      (kahn adj fuel rem).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro rem _; simp [kahn]
  | succ fuel ih =>
      intro rem hnd
      simp only [kahn]
      cases hf : rem.find? (fun v => decide (∀ u ∈ rem, v ∉ adj u)) with
      | none => simp
      | some v =>
          rw [List.nodup_cons]
          exact ⟨fun hv => not_mem_erase_of_nodup hnd
                   (kahn_subset fuel _ hv),
                 ih _ (hnd.erase v)⟩

/-- Kahn emits at most the remaining nodes. -/
theorem kahn_length_le {adj : Nat → List Nat} :
    ∀ (fuel : Nat) (rem : List Nat),
      (kahn adj fuel rem).length ≤ rem.length := by
  intro fuel
  induction fuel with
  | zero => intro rem; simp [kahn]
  | succ fuel ih =>
      intro rem
      simp only [kahn]
      cases hf : rem.find? (fun v => decide (∀ u ∈ rem, v ∉ adj u)) with
      | none => simp
      | some v =>
          simp only [List.length_cons]
          have hv := List.mem_of_find?_eq_some hf
          have h1 := ih (rem.erase v)
          rw [List.length_erase_of_mem hv] at h1
          have h2 : 0 < rem.length := List.length_pos_of_mem hv
          omega

/-- Edge order, the heart of soundness: in the emitted
    sequence, every edge between two emitted nodes points
    forward.  The head emitted node was ready, so nothing
    remaining -- in particular no later-emitted node and not
    itself -- has an edge to it; the rest is induction. -/
theorem kahn_edge_before {adj : Nat → List Nat} :
    ∀ (fuel : Nat) (rem : List Nat) {u w : Nat},
      u ∈ kahn adj fuel rem → w ∈ kahn adj fuel rem →
      w ∈ adj u →
      pos (kahn adj fuel rem) u < pos (kahn adj fuel rem) w := by
  intro fuel
  induction fuel with
  | zero => intro rem u w hu; simp [kahn] at hu
  | succ fuel ih =>
      intro rem u w hu hw hedge
      simp only [kahn] at hu hw ⊢
      cases hf : rem.find? (fun v => decide (∀ u ∈ rem, v ∉ adj u)) with
      | none => simp [hf] at hu
      | some v =>
          have hvrem : v ∈ rem := List.mem_of_find?_eq_some hf
          have hvready : ∀ x ∈ rem, v ∉ adj x := by
            have h := List.find?_some hf
            simp only [decide_eq_true_eq] at h
            exact h
          simp only [hf, List.mem_cons] at hu hw
          by_cases huv : u = v
          · subst huv
            rw [pos_cons_self]
            have hwv : w ≠ u := by
              rintro rfl
              exact hvready w hvrem hedge
            rw [pos_cons_ne (fun e => hwv e.symm)]
            omega
          · have hu' : u ∈ kahn adj fuel (rem.erase v) := by
              rcases hu with rfl | hu
              · exact absurd rfl huv
              · exact hu
            have hwv : w ≠ v := by
              rintro rfl
              exact hvready u
                (List.mem_of_mem_erase (kahn_subset fuel _ hu')) hedge
            have hw' : w ∈ kahn adj fuel (rem.erase v) := by
              rcases hw with rfl | hw
              · exact absurd rfl hwv
              · exact hw
            rw [pos_cons_ne (fun e => huv e.symm),
                pos_cons_ne (fun e => hwv e.symm)]
            have := ih _ hu' hw' hedge
            omega

/-- A duplicate-free list of length `n` drawn from `0..n-1`
    is a permutation of `0..n-1`: every `a < n` occurs
    (else the list fits in the `n - 1` others), and counts
    then agree everywhere. -/
theorem perm_range_of_nodup_subset_length {l : List Nat} {n : Nat}
    (hnd : l.Nodup) (hsub : ∀ x ∈ l, x < n)
    (hlen : l.length = n) : l.Perm (List.range n) := by
  rw [List.perm_iff_count]
  intro a
  rw [hnd.count, List.count_range]
  by_cases ha : a < n
  · simp only [ha, ite_true]
    by_cases hmem : a ∈ l
    · simp [hmem]
    · exfalso
      have hsub' : l ⊆ (List.range n).erase a := by
        intro x hx
        exact mem_erase_of_ne
          (fun e => hmem (e ▸ hx))
          (List.mem_range.mpr (hsub x hx))
      have hle := hnd.length_le_of_subset hsub'
      rw [List.length_erase_of_mem (List.mem_range.mpr ha),
          List.length_range] at hle
      omega
  · have hna : a ∉ l := fun hmem => ha (hsub a hmem)
    simp [ha, hna]

theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hy; subst hxy
      simp at hx

/-- Soundness of a returned order: a permutation of the
    nodes, every edge pointing forward.  Validity excludes
    the surface panic case (out-of-range neighbour). -/
theorem topoSort_some_spec {adj : Nat → List Nat} {n : Nat}
    {order : List Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (h : topoSort adj n = some order) :
    order.Perm (List.range n) ∧
    ∀ u, u < n → ∀ v ∈ adj u, pos order u < pos order v := by
  have hlen : (kahn adj n (List.range n)).length = n := by
    unfold topoSort at h
    by_cases hl : (kahn adj n (List.range n)).length = n
    · exact hl
    · simp [hl] at h
  have horder : order = kahn adj n (List.range n) := by
    unfold topoSort at h
    simp [hlen] at h
    exact h.symm
  subst horder
  have hmem : ∀ x, x < n → x ∈ kahn adj n (List.range n) := by
    intro x hx
    by_cases hxm : x ∈ kahn adj n (List.range n)
    · exact hxm
    · exfalso
      have hnd := kahn_nodup (adj := adj) n (List.range n) (range_nodup n)
      have hsub' : kahn adj n (List.range n) ⊆
          (List.range n).erase x := by
        intro y hy
        exact mem_erase_of_ne
          (fun e => hxm (e ▸ hy))
          (List.mem_range.mpr (by
            have := kahn_subset n (List.range n) hy
            exact List.mem_range.mp this))
      have hle := hnd.length_le_of_subset hsub'
      rw [List.length_erase_of_mem (List.mem_range.mpr hx),
          List.length_range] at hle
      omega
  constructor
  · exact perm_range_of_nodup_subset_length
      (kahn_nodup (adj := adj) n _ (range_nodup n))
      (fun x hx => List.mem_range.mp (kahn_subset n _ hx))
      hlen
  · intro u hu v hv
    exact kahn_edge_before n _ (hmem u hu)
      (hmem v (hvalid u hu v hv)) hv

/-- Positions increase along any directed path starting
    inside the node set (validity keeps the path inside),
    and the path ends inside too. -/
theorem path_pos_lt {adj : Nat → List Nat} {n : Nat}
    {order : List Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (hedge : ∀ u, u < n → ∀ v ∈ adj u, pos order u < pos order v)
    {a b : Nat} (ha : a < n) (hpath : Path adj a b) :
    pos order a < pos order b ∧ b < n := by
  revert ha
  induction hpath with
  | single h => intro ha; exact ⟨hedge _ ha _ h, hvalid _ ha _ h⟩
  | step _ h ih =>
      intro ha
      obtain ⟨hpos, hy⟩ := ih ha
      exact ⟨Nat.lt_trans hpos (hedge _ hy _ h), hvalid _ hy _ h⟩

/-- A returned order implies acyclicity: a cycle would give
    `pos order v < pos order v`. -/
theorem topoSort_some_acyclic {adj : Nat → List Nat} {n : Nat}
    {order : List Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (h : topoSort adj n = some order) :
    ¬ HasCycleIn adj n := by
  rintro ⟨v, hv, hpath⟩
  obtain ⟨_, hedge⟩ := topoSort_some_spec hvalid h
  obtain ⟨hlt, _⟩ := path_pos_lt hvalid hedge hv hpath
  omega

/- ── Completeness: acyclic implies an order is returned ──

   The one real lemma is `source_exists`: a nonempty
   remaining set with no directed cycle through any of its
   nodes has a ready node.  Otherwise every remaining node
   has a remaining predecessor; iterating predecessors
   `rem.length + 1` times (`predChain`) yields a list longer
   than `rem` drawn from `rem`, so it repeats a node, and
   the segment between the two occurrences is a directed
   cycle (`PredChain` records the consecutive predecessor
   edges; `path_of_chain_mem` reads a path back along it).
   Kahn then never gets stuck before the remaining set is
   empty (`kahn_complete`). -/

/-- A predecessor chain: consecutive entries `v, w` satisfy
    `v ∈ adj w` (w is a predecessor of v). -/
inductive PredChain (adj : Nat → List Nat) : List Nat → Prop where
  | nil : PredChain adj []
  | single (v : Nat) : PredChain adj [v]
  | cons {v w : Nat} {rest : List Nat} :
      v ∈ adj w → PredChain adj (w :: rest) →
      PredChain adj (v :: w :: rest)

theorem predChain_suffix {adj : Nat → List Nat} :
    ∀ (pre l : List Nat), PredChain adj (pre ++ l) →
      PredChain adj l := by
  intro pre
  induction pre with
  | nil => intro l h; exact h
  | cons x xs ih =>
      intro l h
      apply ih
      cases xs with
      | nil =>
          cases l with
          | nil => exact PredChain.nil
          | cons y ys =>
              cases h with
              | cons _ hrest => exact hrest
      | cons y ys =>
          cases h with
          | cons _ hrest => exact hrest

/-- Reading a predecessor chain backwards: a later entry
    reaches the head by a directed path. -/
theorem path_of_chain_mem {adj : Nat → List Nat} :
    ∀ {v : Nat} {rest : List Nat},
      PredChain adj (v :: rest) → ∀ {w : Nat}, w ∈ rest →
      Path adj w v := by
  intro v rest
  induction rest generalizing v with
  | nil => intro _ w hw; simp at hw
  | cons x xs ih =>
      intro hchain w hw
      cases hchain with
      | cons hedge hrest =>
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact Path.single hedge
          · exact Path.step (ih hrest hw) hedge

/-- A non-duplicate-free list splits at a repeated entry:
    `pre ++ a :: mid` with `a` occurring again in `mid`. -/
theorem exists_split_of_not_nodup {l : List Nat}
    (h : ¬ l.Nodup) :
    ∃ (pre : List Nat) (a : Nat) (mid : List Nat),
      l = pre ++ a :: mid ∧ a ∈ mid := by
  induction l with
  | nil => exact absurd (by simp) h
  | cons x xs ih =>
      by_cases hx : x ∈ xs
      · exact ⟨[], x, xs, rfl, hx⟩
      · have hxs : ¬ xs.Nodup := by
          intro hnd
          exact h (List.nodup_cons.mpr ⟨hx, hnd⟩)
        obtain ⟨pre, a, mid, hsplit, hmem⟩ := ih hxs
        exact ⟨x :: pre, a, mid, by simp [hsplit], hmem⟩

/-- Iterate a predecessor choice `k` times from `v`:
    `[v, f v, f (f v), ...]`, length `k + 1`. -/
def predChain (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, v => [v]
  | k + 1, v => v :: predChain f k (f v)

theorem predChain_length (f : Nat → Nat) :
    ∀ (k v : Nat), (predChain f k v).length = k + 1 := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih => intro v; simp [predChain, ih]

theorem predChain_mem {f : Nat → Nat} {rem : List Nat}
    (hf : ∀ v ∈ rem, f v ∈ rem) :
    ∀ (k : Nat) {v : Nat}, v ∈ rem →
      ∀ x ∈ predChain f k v, x ∈ rem := by
  intro k
  induction k with
  | zero =>
      intro v hv x hx
      simp [predChain] at hx
      rwa [hx]
  | succ k ih =>
      intro v hv x hx
      simp only [predChain, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hv
      · exact ih (hf v hv) x hx

theorem predChain_chain {adj : Nat → List Nat} {f : Nat → Nat}
    {rem : List Nat}
    (hfmem : ∀ v ∈ rem, f v ∈ rem)
    (hfedge : ∀ v ∈ rem, v ∈ adj (f v)) :
    ∀ (k : Nat) {v : Nat}, v ∈ rem →
      PredChain adj (predChain f k v) := by
  intro k
  induction k with
  | zero => intro v _; exact PredChain.single v
  | succ k ih =>
      intro v hv
      cases k with
      | zero =>
          exact PredChain.cons (hfedge v hv)
            (PredChain.single (f v))
      | succ k =>
          exact PredChain.cons (hfedge v hv)
            (ih (hfmem v hv))

/-- Source existence: a nonempty remaining set through
    whose nodes no directed cycle runs has a ready node --
    one with no incoming edge from the remaining set. -/
theorem source_exists {adj : Nat → List Nat} {rem : List Nat}
    (hne : rem ≠ [])
    (hacyc : ∀ v ∈ rem, ¬ Path adj v v) :
    ∃ v ∈ rem, ∀ u ∈ rem, v ∉ adj u := by
  by_cases hready : ∃ v ∈ rem, ∀ u ∈ rem, v ∉ adj u
  · exact hready
  · exfalso
    -- Every remaining node has a remaining predecessor.
    have hpred : ∀ v ∈ rem, ∃ u ∈ rem, v ∈ adj u := by
      intro v hv
      by_cases h : ∃ u ∈ rem, v ∈ adj u
      · exact h
      · exact absurd ⟨v, hv, fun u hu hedge =>
          h ⟨u, hu, hedge⟩⟩ hready
    -- Choose predecessors computably by search, as the
    -- surface indegree table would witness them.
    let f : Nat → Nat := fun v =>
      (rem.find? (fun u => decide (v ∈ adj u))).getD v
    have hf : ∀ v ∈ rem, f v ∈ rem ∧ v ∈ adj (f v) := by
      intro v hv
      obtain ⟨u, hu, hedge⟩ := hpred v hv
      have hsome : (rem.find?
          (fun u => decide (v ∈ adj u))).isSome := by
        rw [List.find?_isSome]
        exact ⟨u, hu, by simp [hedge]⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      have hwmem : w ∈ rem := List.mem_of_find?_eq_some hw
      have hwedge : v ∈ adj w := by
        have h := List.find?_some hw
        simp only [decide_eq_true_eq] at h
        exact h
      have hfw : f v = w := by simp [f, hw]
      exact ⟨hfw ▸ hwmem, hfw ▸ hwedge⟩
    obtain ⟨v₀, hv₀⟩ : ∃ v, v ∈ rem := by
      cases rem with
      | nil => exact absurd rfl hne
      | cons x xs => exact ⟨x, by simp⟩
    -- The predecessor chain outgrows `rem`, so it repeats.
    have hlen : (predChain f rem.length v₀).length =
        rem.length + 1 :=
      predChain_length f rem.length v₀
    have hsub : ∀ x ∈ predChain f rem.length v₀, x ∈ rem :=
      predChain_mem (fun v hv => (hf v hv).1) _ hv₀
    have hnotnd : ¬ (predChain f rem.length v₀).Nodup := by
      intro hnd
      have hle := hnd.length_le_of_subset hsub
      omega
    obtain ⟨pre, a, mid, hsplit, hamem⟩ :=
      exists_split_of_not_nodup hnotnd
    have hchain : PredChain adj (predChain f rem.length v₀) :=
      predChain_chain (fun v hv => (hf v hv).1)
        (fun v hv => (hf v hv).2) _ hv₀
    have hsuffix : PredChain adj (a :: mid) := by
      have := predChain_suffix (adj := adj) pre (a :: mid)
      rw [← hsplit] at this
      exact this hchain
    have hpath : Path adj a a := path_of_chain_mem hsuffix hamem
    have hamem_rem : a ∈ rem := hsub a (by
      rw [hsplit]
      exact List.mem_append_right pre (by simp))
    exact hacyc a hamem_rem hpath

/-- Kahn never gets stuck on an acyclic remaining set:
    with at least as much fuel as remaining nodes, it emits
    all of them. -/
theorem kahn_complete {adj : Nat → List Nat} :
    ∀ (fuel : Nat) (rem : List Nat), rem.Nodup →
      (∀ v ∈ rem, ¬ Path adj v v) → rem.length ≤ fuel →
      (kahn adj fuel rem).length = rem.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro rem _ _ hlen
      have : rem = [] := List.length_eq_zero_iff.mp (by omega)
      simp [kahn, this]
  | succ fuel ih =>
      intro rem hnd hacyc hlen
      cases rem with
      | nil => simp [kahn]
      | cons x xs =>
          obtain ⟨v, hvrem, hvready⟩ :=
            source_exists (by simp) hacyc
          simp only [kahn]
          cases hf : (x :: xs).find?
              (fun v => decide (∀ u ∈ x :: xs, v ∉ adj u)) with
          | none =>
              exfalso
              rw [List.find?_eq_none] at hf
              exact hf v hvrem (by rw [decide_eq_true_eq]; exact hvready)
          | some w =>
              have hwrem : w ∈ x :: xs :=
                List.mem_of_find?_eq_some hf
              simp only [List.length_cons]
              have hrest := ih ((x :: xs).erase w) (hnd.erase w)
                (fun y hy => hacyc y (List.mem_of_mem_erase hy))
                (by
                  rw [List.length_erase_of_mem hwrem]
                  simp at hlen ⊢; omega)
              rw [hrest, List.length_erase_of_mem hwrem]
              have hpos : 0 < (x :: xs).length :=
                List.length_pos_of_mem hwrem
              simp only [List.length_cons] at hpos ⊢
              omega

/-- Completeness: an acyclic graph returns an order. -/
theorem topoSort_some_of_acyclic {adj : Nat → List Nat}
    {n : Nat} (hacyc : ¬ HasCycleIn adj n) :
    ∃ order, topoSort adj n = some order := by
  have hlen : (kahn adj n (List.range n)).length = n := by
    have h := kahn_complete n (List.range n) (range_nodup n)
      (fun v hv hpath =>
        hacyc ⟨v, List.mem_range.mp hv, hpath⟩)
      (by simp)
    rwa [List.length_range] at h
  exact ⟨kahn adj n (List.range n), by
    unfold topoSort; simp [hlen]⟩

/-- The surface contract, both directions: `none` iff a
    directed cycle exists among the nodes.  Validity
    excludes the out-of-range-neighbour panic case. -/
theorem topoSort_none_iff_cycle {adj : Nat → List Nat}
    {n : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n) :
    topoSort adj n = none ↔ HasCycleIn adj n := by
  constructor
  · intro hnone
    by_cases hcyc : HasCycleIn adj n
    · exact hcyc
    · obtain ⟨order, hsome⟩ := topoSort_some_of_acyclic hcyc
      rw [hnone] at hsome
      simp at hsome
  · intro hcyc
    cases h : topoSort adj n with
    | none => rfl
    | some order =>
        exact absurd hcyc (topoSort_some_acyclic hvalid h)

/-- `graph_has_cycle` correspondence. -/
theorem hasCycle_iff {adj : Nat → List Nat} {n : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n) :
    hasCycle adj n = true ↔ HasCycleIn adj n := by
  unfold hasCycle
  rw [Option.isNone_iff_eq_none]
  exact topoSort_none_iff_cycle hvalid

/-- The full specification in one statement: under
    validity, either an order is returned -- a permutation
    of the nodes with every edge pointing forward -- or
    `none` is returned and a directed cycle exists. -/
theorem topoSort_spec {adj : Nat → List Nat} {n : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n) :
    (∃ order, topoSort adj n = some order ∧
      order.Perm (List.range n) ∧
      ∀ u, u < n → ∀ v ∈ adj u, pos order u < pos order v) ∨
    (topoSort adj n = none ∧ HasCycleIn adj n) := by
  by_cases hcyc : HasCycleIn adj n
  · exact Or.inr ⟨(topoSort_none_iff_cycle hvalid).mpr hcyc,
      hcyc⟩
  · obtain ⟨order, hsome⟩ := topoSort_some_of_acyclic hcyc
    obtain ⟨hperm, hedge⟩ := topoSort_some_spec hvalid hsome
    exact Or.inl ⟨order, hsome, hperm, hedge⟩

-- Golden graph (0→1,2 ; 1→3 ; 2→3 ; 3→4 ; 5 isolated):
-- the model's smallest-ready order.  The surface FIFO queue
-- returns [0, 5, 1, 2, 3, 4] for the same graph (golden
-- topo line); both are topological orders, and the exact
-- surface order is pinned by the linkage check.
example : topoSort AlgoGraph.goldenAdj 6 =
    some [0, 1, 2, 3, 4, 5] := by decide
example : hasCycle AlgoGraph.goldenAdj 6 = false := by decide
-- A 2-cycle, a self-loop, and a cycle behind an acyclic
-- prefix all return none; duplicate edges change nothing;
-- the empty graph returns the empty order.
example : topoSort (fun u => match u with
    | 0 => [1] | 1 => [0] | _ => []) 2 = none := by decide
example : topoSort (fun u => match u with
    | 0 => [0] | _ => []) 1 = none := by decide
example : topoSort (fun u => match u with
    | 0 => [1] | 1 => [2] | 2 => [1] | _ => []) 3 =
    none := by decide
example : topoSort (fun u => match u with
    | 0 => [1, 1] | _ => []) 2 = some [0, 1] := by decide
example : topoSort (fun _ => []) 0 = some [] := by decide
example : topoSort (fun _ => []) 4 = some [0, 1, 2, 3] := by
  decide

end AlgoTopo

/- ── Algo stdlib model: strongly connected components ───────

   Correspondence with `graph_scc` in library/algo/algo.xh.
   The surface runs Kosaraju's two passes (finish order on
   the graph, assignment on the reversed graph in reverse
   finish order), sorts each component ascending, returns
   components in Kosaraju discovery order, and panics by
   name on an out-of-range neighbour.  This model is the
   specification that algorithm implements, not the
   two-pass procedure itself: `SameSCC` is mutual
   reachability (reusing `AlgoGraph.Reachable`), `classOf`
   is a node's equivalence class inside `0..n-1` in
   ascending order (matching the surface's internal sort),
   and `components` is the deduplicated list of classes.
   Component order is abstracted to first-representative
   order here; the exact surface Kosaraju discovery order
   is deterministic and is pinned by
   tests/formal/check_algo_linkage.py, whose oracle
   validates the proved specification (mutual-reachability
   classes, partition) independently of the order.
   Out-of-range neighbours are the surface panic case and
   are excluded by the validity hypothesis
   (`∀ u < n, ∀ v ∈ adj u, v < n`), as in `AlgoTopo`;
   adjacency of nodes ≥ n is never consulted.

   The class definition reads mutual reachability off a
   bounded closure (`reachIter`, fuel `n`): exact, not an
   approximation, because under validity every reachable
   node appears within `n` expansions
   (`mem_reachIter_of_reachable` -- either expansion stops
   growing, a closed set containing every reachable node,
   or it grows strictly `n` times inside `0..n-1`,
   impossible).

   Proved for every graph under validity: mutual
   reachability is an equivalence (`sameSCC_refl`,
   `sameSCC_symm`, `sameSCC_trans`, via
   `reachable_trans`), class membership is mutual
   reachability (`mem_classOf_iff_sameSCC`), mutually
   reachable nodes have identical classes
   (`classOf_eq_of_sameSCC`), a node lies in its own
   class (`mem_classOf_self`), and the components
   partition the nodes -- duplicate-free, each nonempty,
   duplicate-free and inside `0..n-1`, pairwise disjoint,
   every node in exactly one component, and two nodes
   sharing a component iff mutually reachable
   (`components_partition`, with
   `same_component_iff_sameSCC`,
   `mem_exactly_one_component` and
   `components_pairwise_disjoint` separately).  Sources:
   Kosaraju's algorithm is unpublished (S. Rao Kosaraju,
   lecture notes, c. 1978); the first published account
   is Sharir, "A strong-connectivity algorithm and its
   applications in data flow analysis", Computers &
   Mathematics with Applications 7(1), 1981.  The model
   and proofs are this project's own. -/
namespace AlgoSCC

open AlgoGraph

/-- Mutual reachability: `a` and `b` lie in the same strongly
    connected component. -/
def SameSCC (adj : Nat → List Nat) (a b : Nat) : Prop :=
  Reachable adj a b ∧ Reachable adj b a

theorem reachable_trans {adj : Nat → List Nat} {a b c : Nat}
    (h1 : Reachable adj a b) (h2 : Reachable adj b c) :
    Reachable adj a c := by
  induction h2 with
  | refl => exact h1
  | step _ hc ih => exact Reachable.step ih hc

theorem sameSCC_refl (adj : Nat → List Nat) (a : Nat) :
    SameSCC adj a a :=
  ⟨Reachable.refl a, Reachable.refl a⟩

theorem sameSCC_symm {adj : Nat → List Nat} {a b : Nat}
    (h : SameSCC adj a b) : SameSCC adj b a :=
  ⟨h.2, h.1⟩

theorem sameSCC_trans {adj : Nat → List Nat} {a b c : Nat}
    (h1 : SameSCC adj a b) (h2 : SameSCC adj b c) :
    SameSCC adj a c :=
  ⟨reachable_trans h1.1 h2.1, reachable_trans h2.2 h1.2⟩

/-- One closure-expansion step: the current set plus every
    out-neighbour of a member, deduplicated. -/
def expand (adj : Nat → List Nat) (s : List Nat) : List Nat :=
  dedup (s ++ s.flatMap adj)

theorem mem_expand {adj : Nat → List Nat} {s : List Nat}
    {x : Nat} :
    x ∈ expand adj s ↔
      x ∈ s ∨ ∃ u ∈ s, x ∈ adj u := by
  simp only [expand, mem_dedup, List.mem_append,
    List.mem_flatMap]

theorem subset_expand (adj : Nat → List Nat) (s : List Nat) :
    ∀ x ∈ s, x ∈ expand adj s :=
  fun _ hx => mem_expand.mpr (Or.inl hx)

/-- Iterated expansion: `reachIter adj k s` is everything
    reachable from `s` in at most `k` adjacency steps. -/
def reachIter (adj : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => expand adj (reachIter adj k s)

theorem mem_reachIter_succ {adj : Nat → List Nat}
    {k : Nat} {s : List Nat} {x : Nat} :
    x ∈ reachIter adj (k + 1) s ↔
      x ∈ reachIter adj k s ∨
        ∃ u ∈ reachIter adj k s, x ∈ adj u :=
  mem_expand

theorem subset_reachIter_succ (adj : Nat → List Nat)
    (k : Nat) (s : List Nat) :
    ∀ x ∈ reachIter adj k s, x ∈ reachIter adj (k + 1) s :=
  subset_expand adj _

theorem reachIter_mono {adj : Nat → List Nat}
    {k m : Nat} (h : k ≤ m) (s : List Nat) :
    ∀ x ∈ reachIter adj k s, x ∈ reachIter adj m s := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  clear h
  induction d with
  | zero => intro x hx; simpa using hx
  | succ d ih =>
      intro x hx
      rw [show k + (d + 1) = (k + d) + 1 from by omega]
      exact subset_reachIter_succ adj _ s x (ih x hx)

theorem mem_reachIter_of_mem {adj : Nat → List Nat}
    {s : List Nat} {x : Nat} (hx : x ∈ s) (k : Nat) :
    x ∈ reachIter adj k s :=
  reachIter_mono (Nat.zero_le k) s x hx

/-- Soundness of iterated expansion: everything it returns
    from `[a]` is reachable from `a`. -/
theorem reachIter_sound {adj : Nat → List Nat} {a : Nat} :
    ∀ (k : Nat) {x : Nat},
      x ∈ reachIter adj k [a] → Reachable adj a x := by
  intro k
  induction k with
  | zero =>
      intro x hx
      simp [reachIter] at hx
      rw [hx]
      exact Reachable.refl a
  | succ k ih =>
      intro x hx
      rw [mem_reachIter_succ] at hx
      rcases hx with hx | ⟨u, hu, hedge⟩
      · exact ih hx
      · exact Reachable.step (ih hu) hedge

/-- Unbounded completeness: every reachable node appears at
    some iteration. -/
theorem reachable_mem_reachIter {adj : Nat → List Nat}
    {a b : Nat} (h : Reachable adj a b) :
    ∃ k, b ∈ reachIter adj k [a] := by
  induction h with
  | refl => exact ⟨0, by simp [reachIter]⟩
  | step _ hc ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, mem_reachIter_succ.mpr
        (Or.inr ⟨_, hk, hc⟩)⟩

/-- Validity keeps reachability inside the node set. -/
theorem reachable_lt {adj : Nat → List Nat} {n a b : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (ha : a < n) (h : Reachable adj a b) : b < n := by
  induction h with
  | refl => exact ha
  | step _ hc ih => exact hvalid _ ih _ hc

theorem nodup_dedup : ∀ l : List Nat, (dedup l).Nodup := by
  intro l
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
      rw [dedup, List.nodup_cons]
      constructor
      · simp only [List.mem_filter, decide_eq_true_eq, not_and]
        intro _ hne
        exact hne rfl
      · exact ih.filter _

theorem reachIter_nodup {adj : Nat → List Nat} {a : Nat} :
    ∀ k : Nat, (reachIter adj k [a]).Nodup := by
  intro k
  cases k with
  | zero => simp [reachIter]
  | succ k => exact nodup_dedup _

theorem reachIter_subset_range {adj : Nat → List Nat}
    {n a : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (ha : a < n) (k : Nat) :
    ∀ x ∈ reachIter adj k [a], x ∈ List.range n := by
  intro x hx
  rw [List.mem_range]
  exact reachable_lt hvalid ha (reachIter_sound k hx)

/-- If expansion stops growing at iteration `i`, every later
    iteration stays inside iteration `i` (a closed set). -/
theorem reachIter_subset_of_closed {adj : Nat → List Nat}
    {a i : Nat}
    (hclosed : ∀ x ∈ reachIter adj (i + 1) [a],
      x ∈ reachIter adj i [a]) :
    ∀ m : Nat, ∀ x ∈ reachIter adj m [a],
      x ∈ reachIter adj i [a] := by
  intro m
  by_cases hm : m ≤ i
  · intro x hx
    exact reachIter_mono hm [a] x hx
  · obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.le_of_not_le hm)
    clear hm
    induction d with
    | zero => intro x hx; simpa using hx
    | succ d ih =>
        intro x hx
        rw [show i + (d + 1) = (i + d) + 1 from by omega] at hx
        rw [mem_reachIter_succ] at hx
        rcases hx with hx | ⟨u, hu, hedge⟩
        · exact ih x hx
        · -- u is in iteration i, so x is in iteration i+1,
          -- hence in iteration i by closedness
          have hui : u ∈ reachIter adj i [a] := ih u hu
          exact hclosed x (mem_reachIter_succ.mpr
            (Or.inr ⟨u, hui, hedge⟩))

/-- Strict growth accounting: if expansion grows at every
    iteration below `k`, iteration `k` holds at least
    `k + 1` nodes (it starts from the singleton `[a]`). -/
theorem reachIter_length_ge {adj : Nat → List Nat} {a : Nat} :
    ∀ k : Nat,
      (∀ i, i < k → ∃ x, x ∈ reachIter adj (i + 1) [a] ∧
        x ∉ reachIter adj i [a]) →
      k + 1 ≤ (reachIter adj k [a]).length := by
  intro k
  induction k with
  | zero => intro _; simp [reachIter]
  | succ k ih =>
      intro hgrows
      have hprev := ih (fun i hi => hgrows i (by omega))
      obtain ⟨x, hxnew, hxold⟩ := hgrows k (by omega)
      have hsub : reachIter adj k [a] ⊆
          (reachIter adj (k + 1) [a]).erase x := by
        intro y hy
        exact AlgoTopo.mem_erase_of_ne
          (fun e => hxold (e ▸ hy))
          (subset_reachIter_succ adj k [a] y hy)
      have hle := (reachIter_nodup k).length_le_of_subset hsub
      rw [List.length_erase_of_mem hxnew] at hle
      omega

/-- Bounded completeness: under validity, every node
    reachable from `a < n` appears within `n` expansions.
    Either expansion stops growing at some iteration
    `i < n` -- a closed set, which then contains every
    reachable node -- or it grows strictly at each of the
    first `n` iterations, giving at least `n + 1` distinct
    nodes inside `0..n-1`, impossible.  This is what makes
    the class definition below (fuel `n`) exact rather
    than an approximation. -/
theorem mem_reachIter_of_reachable {adj : Nat → List Nat}
    {n a b : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (ha : a < n) (h : Reachable adj a b) :
    b ∈ reachIter adj n [a] := by
  by_cases hclosed : ∃ i, i < n ∧
      ∀ x ∈ reachIter adj (i + 1) [a],
        x ∈ reachIter adj i [a]
  · obtain ⟨i, hi, hci⟩ := hclosed
    obtain ⟨m, hm⟩ := reachable_mem_reachIter h
    exact reachIter_mono (Nat.le_of_lt hi) [a] b
      (reachIter_subset_of_closed hci m b hm)
  · exfalso
    have hgrows : ∀ i, i < n → ∃ x,
        x ∈ reachIter adj (i + 1) [a] ∧
        x ∉ reachIter adj i [a] := by
      intro i hi
      by_cases hg : ∃ x, x ∈ reachIter adj (i + 1) [a] ∧
          x ∉ reachIter adj i [a]
      · exact hg
      · exact absurd ⟨i, hi, fun x hx => by
          by_cases hxi : x ∈ reachIter adj i [a]
          · exact hxi
          · exact absurd ⟨x, hx, hxi⟩ hg⟩ hclosed
    have hge := reachIter_length_ge n hgrows
    have hle := (reachIter_nodup (adj := adj) (a := a) n).length_le_of_subset
      (reachIter_subset_range hvalid ha n)
    rw [List.length_range] at hle
    omega

theorem mem_reachIter_iff_reachable {adj : Nat → List Nat}
    {n a b : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (ha : a < n) :
    b ∈ reachIter adj n [a] ↔ Reachable adj a b :=
  ⟨fun h => reachIter_sound n h,
   fun h => mem_reachIter_of_reachable hvalid ha h⟩

/-- The equivalence class of `a`: every node in `0..n-1`
    mutually reachable with `a`, read off the bounded
    closure (`reachIter` with fuel `n`, exact under
    validity by `mem_reachIter_of_reachable`).  Ascending
    order, as the surface sorts each component. -/
def classOf (adj : Nat → List Nat) (n a : Nat) : List Nat :=
  (List.range n).filter (fun b =>
    decide (b ∈ reachIter adj n [a] ∧
      a ∈ reachIter adj n [b]))

theorem mem_classOf {adj : Nat → List Nat} {n a b : Nat} :
    b ∈ classOf adj n a ↔
      b < n ∧ b ∈ reachIter adj n [a] ∧
        a ∈ reachIter adj n [b] := by
  simp [classOf]

/-- Class membership is mutual reachability. -/
theorem mem_classOf_iff_sameSCC {adj : Nat → List Nat}
    {n a b : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (ha : a < n) (hb : b < n) :
    b ∈ classOf adj n a ↔ SameSCC adj a b := by
  rw [mem_classOf]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨reachIter_sound n h1, reachIter_sound n h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hb,
      mem_reachIter_of_reachable hvalid ha h1,
      mem_reachIter_of_reachable hvalid hb h2⟩

/-- A node lies in its own class (no validity needed:
    the closure always contains its seed). -/
theorem mem_classOf_self {adj : Nat → List Nat} {n a : Nat}
    (ha : a < n) : a ∈ classOf adj n a :=
  mem_classOf.mpr ⟨ha,
    mem_reachIter_of_mem (by simp) n,
    mem_reachIter_of_mem (by simp) n⟩

theorem classOf_nodup (adj : Nat → List Nat) (n a : Nat) :
    (classOf adj n a).Nodup :=
  (AlgoTopo.range_nodup n).filter _

/-- Mutually reachable nodes have the same class, as a
    list, not only as a set. -/
theorem classOf_eq_of_sameSCC {adj : Nat → List Nat}
    {n a b : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (ha : a < n) (hb : b < n) (h : SameSCC adj a b) :
    classOf adj n a = classOf adj n b := by
  unfold classOf
  apply List.filter_congr
  intro x hx
  rw [List.mem_range] at hx
  rw [decide_eq_decide,
    mem_reachIter_iff_reachable hvalid ha,
    mem_reachIter_iff_reachable hvalid hx,
    mem_reachIter_iff_reachable hvalid hb,
    mem_reachIter_iff_reachable hvalid hx]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨reachable_trans h.2 h1, reachable_trans h2 h.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨reachable_trans h.1 h1, reachable_trans h2 h.2⟩

/-- Deduplicate a list of components, keeping first
    occurrences. -/
def dedupComp : List (List Nat) → List (List Nat)
  | [] => []
  | c :: cs => c :: (dedupComp cs).filter (fun d => d ≠ c)

theorem mem_dedupComp {c : List Nat} {l : List (List Nat)} :
    c ∈ dedupComp l ↔ c ∈ l := by
  induction l with
  | nil => simp [dedupComp]
  | cons d ds ih =>
      simp only [dedupComp, List.mem_cons, List.mem_filter]
      constructor
      · rintro (rfl | ⟨h, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (ih.mp h)
      · rintro (rfl | h)
        · exact Or.inl rfl
        · by_cases hcd : c = d
          · exact Or.inl hcd
          · exact Or.inr ⟨ih.mpr h, by simp [hcd]⟩

theorem nodup_dedupComp :
    ∀ l : List (List Nat), (dedupComp l).Nodup := by
  intro l
  induction l with
  | nil => simp [dedupComp]
  | cons d ds ih =>
      rw [dedupComp, List.nodup_cons]
      constructor
      · simp only [List.mem_filter, decide_eq_true_eq, not_and]
        intro _ hne
        exact hne rfl
      · exact ih.filter _

/-- The components of the graph on `0..n-1`: the
    equivalence classes of mutual reachability, each
    ascending, deduplicated.  Component order here is
    first-representative order; the surface Kosaraju
    discovery order is abstracted away and pinned by the
    linkage check instead. -/
def components (adj : Nat → List Nat) (n : Nat) :
    List (List Nat) :=
  dedupComp ((List.range n).map (classOf adj n))

theorem mem_components_iff {adj : Nat → List Nat}
    {n : Nat} {c : List Nat} :
    c ∈ components adj n ↔
      ∃ a, a < n ∧ c = classOf adj n a := by
  simp only [components, mem_dedupComp, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem components_nodup (adj : Nat → List Nat) (n : Nat) :
    (components adj n).Nodup :=
  nodup_dedupComp _

/-- Every component is nonempty: it contains its
    representative. -/
theorem component_nonempty {adj : Nat → List Nat}
    {n : Nat} {c : List Nat}
    (hc : c ∈ components adj n) : ∃ x, x ∈ c := by
  obtain ⟨a, ha, rfl⟩ := mem_components_iff.mp hc
  exact ⟨a, mem_classOf_self ha⟩

/-- Every member of a component is a node. -/
theorem mem_component_lt {adj : Nat → List Nat}
    {n : Nat} {c : List Nat} {x : Nat}
    (hc : c ∈ components adj n) (hx : x ∈ c) : x < n := by
  obtain ⟨a, _, rfl⟩ := mem_components_iff.mp hc
  exact (mem_classOf.mp hx).1

theorem component_nodup {adj : Nat → List Nat}
    {n : Nat} {c : List Nat}
    (hc : c ∈ components adj n) : c.Nodup := by
  obtain ⟨a, _, rfl⟩ := mem_components_iff.mp hc
  exact classOf_nodup adj n a

/-- Cover: every node lies in some component. -/
theorem components_cover {adj : Nat → List Nat}
    {n a : Nat} (ha : a < n) :
    ∃ c, c ∈ components adj n ∧ a ∈ c :=
  ⟨classOf adj n a,
   mem_components_iff.mpr ⟨a, ha, rfl⟩,
   mem_classOf_self ha⟩

/-- Same component iff mutually reachable. -/
theorem same_component_iff_sameSCC {adj : Nat → List Nat}
    {n a b : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (ha : a < n) (hb : b < n) :
    (∃ c, c ∈ components adj n ∧ a ∈ c ∧ b ∈ c) ↔
      SameSCC adj a b := by
  constructor
  · rintro ⟨c, hc, hac, hbc⟩
    obtain ⟨u, hu, rfl⟩ := mem_components_iff.mp hc
    have hua : SameSCC adj u a :=
      (mem_classOf_iff_sameSCC hvalid hu ha).mp hac
    have hub : SameSCC adj u b :=
      (mem_classOf_iff_sameSCC hvalid hu hb).mp hbc
    exact sameSCC_trans (sameSCC_symm hua) hub
  · intro h
    exact ⟨classOf adj n a,
      mem_components_iff.mpr ⟨a, ha, rfl⟩,
      mem_classOf_self ha,
      (mem_classOf_iff_sameSCC hvalid ha hb).mpr h⟩

/-- Partition, uniqueness half: every node lies in
    exactly one component. -/
theorem mem_exactly_one_component {adj : Nat → List Nat}
    {n a : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    (ha : a < n) :
    ∃ c, (c ∈ components adj n ∧ a ∈ c) ∧
      ∀ d, d ∈ components adj n ∧ a ∈ d → d = c := by
  refine ⟨classOf adj n a,
    ⟨mem_components_iff.mpr ⟨a, ha, rfl⟩,
     mem_classOf_self ha⟩, ?_⟩
  rintro c ⟨hc, hac⟩
  obtain ⟨u, hu, rfl⟩ := mem_components_iff.mp hc
  have hua : SameSCC adj u a :=
    (mem_classOf_iff_sameSCC hvalid hu ha).mp hac
  exact classOf_eq_of_sameSCC hvalid hu ha hua

/-- Partition, disjointness half: distinct components
    share no node. -/
theorem components_pairwise_disjoint {adj : Nat → List Nat}
    {n : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n)
    {c d : List Nat}
    (hc : c ∈ components adj n)
    (hd : d ∈ components adj n) (hne : c ≠ d) :
    ∀ x ∈ c, x ∉ d := by
  intro x hxc hxd
  obtain ⟨u, hu, rfl⟩ := mem_components_iff.mp hc
  obtain ⟨v, hv, hdeq⟩ := mem_components_iff.mp hd
  subst hdeq
  have hx : x < n := (mem_classOf.mp hxc).1
  have hux : SameSCC adj u x :=
    (mem_classOf_iff_sameSCC hvalid hu hx).mp hxc
  have hvx : SameSCC adj v x :=
    (mem_classOf_iff_sameSCC hvalid hv hx).mp hxd
  exact hne (classOf_eq_of_sameSCC hvalid hu hv
    (sameSCC_trans hux (sameSCC_symm hvx)))

/-- The partition specification in one statement: under
    validity, the components are nonempty, duplicate-free
    lists of nodes, pairwise disjoint, covering `0..n-1`
    exactly once, and two nodes share a component iff
    they are mutually reachable. -/
theorem components_partition {adj : Nat → List Nat}
    {n : Nat}
    (hvalid : ∀ u, u < n → ∀ v ∈ adj u, v < n) :
    (components adj n).Nodup ∧
    (∀ c ∈ components adj n, c.Nodup ∧
      (∃ x, x ∈ c) ∧ ∀ x ∈ c, x < n) ∧
    (∀ a, a < n → ∃ c, (c ∈ components adj n ∧ a ∈ c) ∧
      ∀ d, d ∈ components adj n ∧ a ∈ d → d = c) ∧
    (∀ c ∈ components adj n, ∀ d ∈ components adj n,
      c ≠ d → ∀ x ∈ c, x ∉ d) ∧
    (∀ a, a < n → ∀ b, b < n →
      ((∃ c, c ∈ components adj n ∧ a ∈ c ∧ b ∈ c) ↔
        SameSCC adj a b)) :=
  ⟨components_nodup adj n,
   fun _c hc => ⟨component_nodup hc, component_nonempty hc,
     fun _x hx => mem_component_lt hc hx⟩,
   fun _a ha => mem_exactly_one_component hvalid ha,
   fun _c hc _d hd hne =>
     components_pairwise_disjoint hvalid hc hd hne,
   fun _a ha _b hb =>
     same_component_iff_sameSCC hvalid ha hb⟩

-- Golden graph (0→1,2 ; 1→3 ; 2→3 ; 3→4 ; 5 isolated):
-- a DAG, so every component is a singleton.  The surface
-- returns these in Kosaraju discovery order
-- [[5], [0], [2], [1], [3], [4]] (linkage check); the
-- model lists them in first-representative order.
example : components AlgoGraph.goldenAdj 6 =
    [[0], [1], [2], [3], [4], [5]] := by decide
-- A 2-cycle feeding a singleton, a self-loop, a 3-cycle,
-- and the empty graph.
example : components (fun u => match u with
    | 0 => [1] | 1 => [0, 2] | _ => []) 3 =
    [[0, 1], [2]] := by decide
example : components (fun u => match u with
    | 0 => [0, 1] | _ => []) 2 = [[0], [1]] := by decide
example : components (fun u => match u with
    | 0 => [1] | 1 => [2] | 2 => [0] | _ => []) 3 =
    [[0, 1, 2]] := by decide
example : components (fun _ => []) 0 = [] := by decide

end AlgoSCC

/- ── Algo stdlib model: Knuth-Morris-Pratt string search ─────

   Correspondence with library/algo/algo.xh.  Bytes are
   modelled as Nat, strings as List Nat (the surface matches
   bytes, so offsets line up with str.len()/slice indices).
   `piTable` is defined by the longest-proper-border
   specification -- entry i is the longest proper border of
   pattern[0..=i], exactly what `algo_kmp_table` documents --
   and the surface recurrence is recovered as a theorem:
   `piTable_succ_trans` says pi[i] is the automaton transition
   from pi[i-1] on pattern[i], which is what the surface
   fallback loop `k = pi[k-1]` computes, and `piTable_last`
   identifies the after-match fallback pi[m-1] with the
   longest proper border of the whole pattern.  The search
   step `trans` is the longest prefix of the pattern that is
   a suffix of the matched prefix plus the new byte, abstracting
   the surface fallback while-loop into one
   longest-prefix-suffix computation; `lps_step` proves that
   step, started from the stored state for the processed text,
   equals the longest-prefix-suffix of the whole processed
   text plus the new byte -- the fallback loop's result.
   `scan` mirrors the surface loop shape: one byte at a time,
   report the offset on reaching the full pattern, then fall
   back to pi[m-1] so overlapping matches are all reported.

   Proved for every text and pattern: pi entries are proper
   borders and longest (`piTable_entry_spec`), pi[0] = 0,
   search soundness and completeness (`kmpSearch_mem_iff`:
   an offset is reported iff the pattern occurs there, for a
   nonempty pattern; empty pattern reports nowhere, as on
   the surface), and reported offsets strictly ascending.
   The Vec/str layout, byte_at indexing and the while-loop
   mechanics themselves are not modelled; the surface is tied
   to this specification by tests/formal/check_algo_linkage.py
   (generated program vs a specification oracle, mismatch
   self-test) and the golden algo KMP lines.

   Source: Knuth, Morris & Pratt, "Fast pattern matching in
   strings", SIAM Journal on Computing 6(2), 1977 -- the
   failure function; the scan never moves backwards in the
   text.  The model and proofs are this project's own. -/

namespace AlgoKMP

open List

/-! ## Longest candidate satisfying a boolean predicate, up to a bound -/

/-- The largest `l ≤ n` with `p l = true`, searching downward; `0` if none
    (or if `0` itself is the largest). -/
def longestAux (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else longestAux p n

theorem longestAux_le (p : Nat → Bool) (n : Nat) : longestAux p n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      unfold longestAux
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le ih

theorem longestAux_spec (p : Nat → Bool) (n : Nat) :
    p (longestAux p n) = true ∨ longestAux p n = 0 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
      unfold longestAux
      split
      · exact Or.inl ‹_›
      · exact ih

theorem longestAux_spec_of_zero (p : Nat → Bool) (n : Nat) (h0 : p 0 = true) :
    p (longestAux p n) = true := by
  rcases longestAux_spec p n with h | h
  · exact h
  · rw [h]; exact h0

theorem longestAux_max (p : Nat → Bool) {n l : Nat} (hl : l ≤ n)
    (hpl : p l = true) : l ≤ longestAux p n := by
  induction n with
  | zero =>
      have : l = 0 := Nat.eq_zero_of_le_zero hl
      rw [this]; exact Nat.zero_le _
  | succ n ih =>
      unfold longestAux
      split
      · rename_i h
        exact hl
      · rename_i h
        apply ih
        · rcases Nat.lt_or_ge l (n + 1) with hlt | hge
          · exact Nat.lt_succ_iff.mp hlt
          · have : l = n + 1 := by omega
            rw [this] at hpl
            rw [hpl] at h
            exact absurd h (by simp)

/-! ## Suffix helpers (core `List.IsSuffix`, notation `<:+`) -/

/-- A suffix is what remains after dropping the complementary prefix. -/
theorem suffix_drop_eq {x s : List Nat} (h : x <:+ s) :
    drop (s.length - x.length) s = x := by
  obtain ⟨t, ht⟩ := h
  have hlen : s.length = t.length + x.length := by
    rw [← ht]; simp [length_append]
  have : s.length - x.length = t.length := by omega
  rw [this, ← ht, drop_left]

theorem suffix_length_le {x s : List Nat} (h : x <:+ s) :
    x.length ≤ s.length := h.length_le

/-- Two suffixes of the same list are comparable: the shorter is a suffix
    of the longer. -/
theorem suffix_of_suffix_le {x y s : List Nat} (hx : x <:+ s) (hy : y <:+ s)
    (hle : x.length ≤ y.length) : x <:+ y := by
  refine ⟨take (y.length - x.length) y, ?_⟩
  have hdrop : drop (y.length - x.length) y = x := by
    have hy' : y = drop (s.length - y.length) s := (suffix_drop_eq hy).symm
    have hx' : drop (s.length - x.length) s = x := suffix_drop_eq hx
    have hys : y.length ≤ s.length := suffix_length_le hy
    have e1 : drop (y.length - x.length) y
        = drop (y.length - x.length) (drop (s.length - y.length) s) := by
      rw [← hy']
    rw [e1, drop_drop]
    have e2 : s.length - y.length + (y.length - x.length)
        = s.length - x.length := by omega
    rw [e2, hx']
  calc take (y.length - x.length) y ++ x
      = take (y.length - x.length) y ++ drop (y.length - x.length) y := by
        rw [hdrop]
    _ = y := take_append_drop _ _

theorem suffix_trans {x y s : List Nat} (h1 : x <:+ y) (h2 : y <:+ s) :
    x <:+ s :=
  List.IsSuffix.trans h1 h2

/-- Dropping the last element of a nonempty suffix of `s ++ [c]` gives a
    suffix of `s`. -/
theorem suffix_dropLast_of_append_singleton {x s : List Nat} {c : Nat}
    (h : x <:+ s ++ [c]) (hx : x ≠ []) : x.dropLast <:+ s := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  have h1 : (s ++ [c]).dropLast = s := dropLast_concat
  have h2 : (t ++ x).dropLast = t ++ x.dropLast := by
    rw [dropLast_append]
    have : x.isEmpty = false := by
      cases x with
      | nil => exact absurd rfl hx
      | cons a x' => rfl
    simp [this]
  rw [← ht] at h1
  rw [h2] at h1
  exact h1

/-- If `A ++ [x]` is a suffix of `s ++ [c]`, then `x = c`. -/
theorem suffix_append_singleton_last {A s : List Nat} {x c : Nat}
    (h : A ++ [x] <:+ s ++ [c]) : x = c := by
  obtain ⟨t, ht⟩ := h
  have ht' : (t ++ A) ++ [x] = s ++ [c] := by
    rw [append_assoc]; exact ht
  have hlen : (t ++ A).length = s.length := by
    have := congrArg length ht'
    simp only [length_append, length_singleton] at this
    simp only [length_append]
    omega
  have h2 := (append_inj ht' hlen).2
  exact List.cons.inj h2 |>.1

/-! ## Longest prefix of the pattern that is a suffix of a text -/

/-- `l` is a candidate state for pattern `pat` after seeing text `s`:
    the length-`l` prefix of `pat` is a suffix of `s`. -/
def Cand (pat s : List Nat) (l : Nat) : Prop :=
  l ≤ pat.length ∧ take l pat <:+ s

def candBool (pat s : List Nat) (l : Nat) : Bool :=
  decide (l ≤ pat.length ∧ take l pat = drop (s.length - l) s)

theorem candBool_iff {pat s : List Nat} {l : Nat} :
    candBool pat s l = true ↔ Cand pat s l := by
  unfold candBool Cand
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hdrop⟩
    refine ⟨hle, ?_⟩
    have hlen_take : (take l pat).length = l := by
      rw [length_take]; omega
    have hls : l ≤ s.length := by
      have := congrArg length hdrop
      rw [hlen_take, length_drop] at this
      omega
    refine ⟨take (s.length - l) s, ?_⟩
    calc take (s.length - l) s ++ take l pat
        = take (s.length - l) s ++ drop (s.length - l) s := by rw [hdrop]
      _ = s := take_append_drop _ _
  · rintro ⟨hle, hsuf⟩
    refine ⟨hle, ?_⟩
    have hlen_take : (take l pat).length = l := by
      rw [length_take]; omega
    have := suffix_drop_eq hsuf
    rw [hlen_take] at this
    exact this.symm

/-- Longest prefix of `pat` that is a suffix of `s` (the KMP automaton
    state for processed text `s`, before any after-match fallback). -/
def lps (pat s : List Nat) : Nat :=
  longestAux (candBool pat s) pat.length

theorem lps_le (pat s : List Nat) : lps pat s ≤ pat.length :=
  longestAux_le _ _

theorem cand_zero (pat s : List Nat) : Cand pat s 0 :=
  ⟨Nat.zero_le _, ⟨s, by simp⟩⟩

theorem lps_cand (pat s : List Nat) : Cand pat s (lps pat s) := by
  have h0 : candBool pat s 0 = true := candBool_iff.mpr (cand_zero pat s)
  exact candBool_iff.mp (longestAux_spec_of_zero _ _ h0)

theorem lps_max {pat s : List Nat} {l : Nat} (h : Cand pat s l) :
    l ≤ lps pat s :=
  longestAux_max _ h.1 (candBool_iff.mpr h)

theorem lps_eq_length_iff {pat s : List Nat} :
    lps pat s = pat.length ↔ pat <:+ s := by
  constructor
  · intro h
    have hc := lps_cand pat s
    rw [h] at hc
    obtain ⟨-, hsuf⟩ := hc
    have htake : take pat.length pat = pat := take_of_length_le (Nat.le_refl _)
    rwa [htake] at hsuf
  · intro h
    apply Nat.le_antisymm (lps_le pat s)
    apply lps_max
    refine ⟨Nat.le_refl _, ?_⟩
    rwa [take_of_length_le (Nat.le_refl _)]

theorem lps_nil (pat : List Nat) : lps pat [] = 0 := by
  have hc := lps_cand pat []
  obtain ⟨hle, t, ht⟩ := hc
  have htake : take (lps pat []) pat = [] := by
    cases t with
    | nil => simpa using ht.symm
    | cons a t' => simp at ht
  have hlen := congrArg length htake
  rw [length_take] at hlen
  simp at hlen
  rcases hlen with h | h
  · exact h
  · subst h
    exact Nat.eq_zero_of_le_zero (lps_le [] [])

/-! ## Longest proper border and the pi table -/

def borderBool (l : List Nat) (j : Nat) : Bool :=
  decide (j < l.length ∧ take j l = drop (l.length - j) l)

/-- Length of the longest proper border of `l` (0 for `l = []`). -/
def longestBorder (l : List Nat) : Nat :=
  longestAux (borderBool l) l.length

theorem borderBool_iff {l : List Nat} {j : Nat} :
    borderBool l j = true ↔ j < l.length ∧ take j l <:+ l := by
  unfold borderBool
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hdrop⟩
    refine ⟨hlt, ?_⟩
    have hlen_take : (take j l).length = j := by
      rw [length_take]; omega
    refine ⟨take (l.length - j) l, ?_⟩
    calc take (l.length - j) l ++ take j l
        = take (l.length - j) l ++ drop (l.length - j) l := by rw [hdrop]
      _ = l := take_append_drop _ _
  · rintro ⟨hlt, hsuf⟩
    refine ⟨hlt, ?_⟩
    have hlen_take : (take j l).length = j := by
      rw [length_take]; omega
    have := suffix_drop_eq hsuf
    rw [hlen_take] at this
    exact this.symm

theorem longestBorder_spec {l : List Nat} (hl : l ≠ []) :
    longestBorder l < l.length ∧ take (longestBorder l) l <:+ l := by
  have h0 : borderBool l 0 = true := by
    apply borderBool_iff.mpr
    constructor
    · cases l with
      | nil => exact absurd rfl hl
      | cons a l' => simp
    · exact ⟨l, by simp⟩
  exact borderBool_iff.mp (longestAux_spec_of_zero _ _ h0)

theorem longestBorder_max {l : List Nat} {j : Nat} (hj : j < l.length)
    (hsuf : take j l <:+ l) : j ≤ longestBorder l :=
  longestAux_max _ (Nat.le_of_lt hj) (borderBool_iff.mpr ⟨hj, hsuf⟩)

theorem longestBorder_nil : longestBorder [] = 0 := rfl

/-- The KMP failure table: entry `i` is the longest proper border of
    `pattern[0..=i]`. -/
def piTable (pat : List Nat) : List Nat :=
  (range pat.length).map (fun i => longestBorder (take (i + 1) pat))

theorem piTable_length (pat : List Nat) :
    (piTable pat).length = pat.length := by
  simp [piTable]

theorem piTable_get {pat : List Nat} {i : Nat} (hi : i < pat.length) :
    (piTable pat)[i]'(by rw [piTable_length]; exact hi)
      = longestBorder (take (i + 1) pat) := by
  simp [piTable]

theorem piTable_empty : piTable [] = [] := rfl

/-- Entry specification: pi[i] is a proper border of `pattern[0..=i]`
    (its length-`pi[i]` prefix of the pattern is a suffix of the prefix
    ending at `i`), and it is the longest such. -/
theorem piTable_entry_spec {pat : List Nat} {i : Nat} (hi : i < pat.length) :
    let pi := (piTable pat)[i]'(by rw [piTable_length]; exact hi)
    pi < i + 1
      ∧ take pi pat <:+ take (i + 1) pat
      ∧ ∀ j, j < i + 1 → take j pat <:+ take (i + 1) pat → j ≤ pi := by
  intro pi
  have hpi : pi = longestBorder (take (i + 1) pat) := piTable_get hi
  have hlen : (take (i + 1) pat).length = i + 1 := by
    rw [length_take]; omega
  have hne : take (i + 1) pat ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  obtain ⟨hlt, hsuf⟩ := longestBorder_spec hne
  rw [hlen] at hlt
  refine ⟨?_, ?_, ?_⟩
  · rw [hpi]; exact hlt
  · have htake : take pi pat = take pi (take (i + 1) pat) := by
      rw [take_take]
      have : pi ≤ i + 1 := by rw [hpi]; omega
      rw [Nat.min_eq_left this]
    rw [htake, hpi]
    exact hsuf
  · intro j hj hjsuf
    rw [hpi]
    apply longestBorder_max
    · rw [hlen]; exact hj
    · have htake : take j (take (i + 1) pat) = take j pat := by
        rw [take_take, Nat.min_eq_left (Nat.le_of_lt hj)]
      rw [htake]
      exact hjsuf

theorem piTable_zero {pat : List Nat} (hpat : pat ≠ []) :
    (piTable pat)[0]'(by
      rw [piTable_length]
      cases pat with
      | nil => exact absurd rfl hpat
      | cons a pat' => simp) = 0 := by
  have hlen : 0 < pat.length := by
    cases pat with
    | nil => exact absurd rfl hpat
    | cons a pat' => simp
  have hspec := piTable_entry_spec hlen
  simp only [] at hspec
  omega

/-- The after-match fallback `pi[m-1]` is the longest proper border of the
    whole pattern. -/
theorem piTable_last {pat : List Nat} (hpat : pat ≠ []) :
    (piTable pat)[pat.length - 1]'(by
      rw [piTable_length]
      cases pat with
      | nil => exact absurd rfl hpat
      | cons a pat' => simp) = longestBorder pat := by
  have hlen : pat.length - 1 < pat.length := by
    cases pat with
    | nil => exact absurd rfl hpat
    | cons a pat' => simp
  rw [piTable_get hlen]
  have h1 : pat.length - 1 + 1 = pat.length := by
    cases pat with
    | nil => exact absurd rfl hpat
    | cons a pat' => simp
  rw [h1, take_of_length_le (Nat.le_refl _)]

/-! ## Automaton transition and stored state -/

/-- One automaton step: from state `k` (the length-`k` prefix of `pat` is
    the longest prefix that is a suffix of the processed text), on byte `c`,
    move to the longest prefix of `pat` that is a suffix of
    `take k pat ++ [c]`.  This is the result of the surface fallback loop
    `while k > 0 && c != pattern[k] { k = pi[k-1] }` followed by the
    possible increment. -/
def trans (pat : List Nat) (k c : Nat) : Nat :=
  lps pat (take k pat ++ [c])

/-- The state stored between bytes: the longest-prefix-suffix length,
    except that a full match (state `pat.length`) immediately falls back
    to the longest proper border, i.e. `pi[m-1]` in the surface code. -/
def stored (pat s : List Nat) : Nat :=
  if lps pat s = pat.length then longestBorder pat else lps pat s

theorem stored_le {pat : List Nat} (hpat : pat ≠ []) (s : List Nat) :
    stored pat s ≤ pat.length := by
  unfold stored
  split
  · exact Nat.le_of_lt (longestBorder_spec hpat).1
  · exact lps_le pat s

theorem stored_suffix {pat : List Nat} (hpat : pat ≠ []) (s : List Nat) :
    take (stored pat s) pat <:+ s := by
  unfold stored
  split
  · rename_i h
    exact suffix_trans (longestBorder_spec hpat).2 (lps_eq_length_iff.mp h)
  · exact (lps_cand pat s).2

/-- Any candidate state below the full length is at most the stored state.
    (The full-length candidate is exactly the one replaced by the
    fallback.) -/
theorem stored_max_of_lt {pat s : List Nat}
    {j : Nat} (hcand : Cand pat s j) (hj : j < pat.length) :
    j ≤ stored pat s := by
  unfold stored
  split
  · rename_i h
    have hpat_suf : pat <:+ s := lps_eq_length_iff.mp h
    have hlen : (take j pat).length ≤ pat.length := by
      rw [length_take]; omega
    exact longestBorder_max hj (suffix_of_suffix_le hcand.2 hpat_suf hlen)
  · exact lps_max hcand

theorem stored_nil (pat : List Nat) : stored pat [] = 0 := by
  cases pat with
  | nil => rfl
  | cons a pat' => simp [stored, lps_nil]

theorem take_pred_append_singleton {pat : List Nat} {j : Nat}
    (hj : 1 ≤ j) (hjle : j ≤ pat.length) :
    ∃ x, take j pat = take (j - 1) pat ++ [x] := by
  have hdrop_ne : drop (j - 1) pat ≠ [] := by
    intro h
    have := congrArg length h
    rw [length_drop] at this
    simp at this
    omega
  obtain ⟨x, rest, hdrop⟩ := exists_cons_of_ne_nil hdrop_ne
  refine ⟨x, ?_⟩
  have hpat : pat = take (j - 1) pat ++ x :: rest := by
    rw [← hdrop]
    exact (take_append_drop (j - 1) pat).symm
  calc take j pat = take j (take (j - 1) pat ++ x :: rest) :=
          congrArg (take j) hpat
    _ = take (j - 1) pat ++ [x] := by
        rw [take_append, take_take]
        have hlen : (take (j - 1) pat).length = j - 1 := by
          rw [length_take]; omega
        rw [hlen]
        have hmin : min j (j - 1) = j - 1 := by omega
        have hsub : j - (j - 1) = 1 := by omega
        rw [hmin, hsub]
        simp

/-- The candidate states after appending `c` depend only on the stored
    state `k`, provided `k` dominates every candidate below the bound `B`
    for the old text `s`.  This is the heart of KMP correctness: the
    fallback loop never needs to look further back than `k`. -/
theorem cand_step_equiv {pat s : List Nat} {k B c j : Nat}
    (hk_le : k ≤ pat.length) (hk_suf : take k pat <:+ s)
    (hmax : ∀ j', j' < B → Cand pat s j' → j' ≤ k) (hjB : j ≤ B) :
    Cand pat (s ++ [c]) j ↔ Cand pat (take k pat ++ [c]) j := by
  constructor
  · intro hj
    obtain ⟨hjle, hjsuf⟩ := hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact cand_zero _ _
    obtain ⟨x, hx⟩ := take_pred_append_singleton hjpos hjle
    have hjsuf' : take (j - 1) pat ++ [x] <:+ s ++ [c] := by
      rwa [← hx]
    have hxc : x = c := suffix_append_singleton_last hjsuf'
    have hlast : take j pat = take (j - 1) pat ++ [c] := by rw [hx, hxc]
    have hpred_suf : take (j - 1) pat <:+ s := by
      have hne : take j pat ≠ [] := by
        have hlen : (take j pat).length = j := by
          rw [length_take]; omega
        intro h
        rw [h] at hlen
        simp at hlen
        omega
      have h := suffix_dropLast_of_append_singleton hjsuf hne
      rwa [hlast, dropLast_concat] at h
    have hj1_le_k : j - 1 ≤ k :=
      hmax (j - 1) (by omega) ⟨by omega, hpred_suf⟩
    have hpred_suf_k : take (j - 1) pat <:+ take k pat := by
      apply suffix_of_suffix_le hpred_suf hk_suf
      rw [length_take, length_take]
      omega
    obtain ⟨u, hu⟩ := hpred_suf_k
    exact ⟨hjle, ⟨u, by rw [hlast, ← append_assoc, hu]⟩⟩
  · intro hj
    obtain ⟨hjle, hjsuf⟩ := hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact cand_zero _ _
    obtain ⟨x, hx⟩ := take_pred_append_singleton hjpos hjle
    have hjsuf' : take (j - 1) pat ++ [x] <:+ take k pat ++ [c] := by
      rwa [← hx]
    have hxc : x = c := suffix_append_singleton_last hjsuf'
    have hlast : take j pat = take (j - 1) pat ++ [c] := by rw [hx, hxc]
    have hpred_suf_k : take (j - 1) pat <:+ take k pat := by
      have hne : take j pat ≠ [] := by
        have hlen : (take j pat).length = j := by
          rw [length_take]; omega
        intro h
        rw [h] at hlen
        simp at hlen
        omega
      have h := suffix_dropLast_of_append_singleton hjsuf hne
      rwa [hlast, dropLast_concat] at h
    obtain ⟨u, hu⟩ := suffix_trans hpred_suf_k hk_suf
    exact ⟨hjle, ⟨u, by rw [hlast, ← append_assoc, hu]⟩⟩

/-- The automaton step from the stored state computes the
    longest-prefix-suffix of the whole processed text plus the new byte. -/
theorem lps_step {pat : List Nat} (hpat : pat ≠ []) (s : List Nat) (c : Nat) :
    lps pat (s ++ [c]) = trans pat (stored pat s) c := by
  unfold trans
  apply Nat.le_antisymm
  · apply lps_max
    exact (cand_step_equiv (stored_le hpat s) (stored_suffix hpat s)
      (fun j' hj' hc => stored_max_of_lt hc hj')
      (lps_le pat (s ++ [c]))).mp (lps_cand pat (s ++ [c]))
  · apply lps_max
    exact (cand_step_equiv (stored_le hpat s) (stored_suffix hpat s)
      (fun j' hj' hc => stored_max_of_lt hc hj')
      (lps_le pat (take (stored pat s) pat ++ [c]))).mpr
      (lps_cand pat (take (stored pat s) pat ++ [c]))

/-- Surface recurrence for the pi table: for `i ≥ 1`,
    `pi[i] = trans pat pi[i-1] pattern[i]`, i.e. the value the surface
    fallback loop computes.  (Here `c` is `pattern[i]`, given by the
    hypothesis `hc`.) -/
theorem piTable_succ_trans {pat : List Nat} {i c : Nat}
    (hi1 : 1 ≤ i) (hi : i < pat.length)
    (hc : take (i + 1) pat = take i pat ++ [c]) :
    (piTable pat)[i]'(by rw [piTable_length]; exact hi)
      = trans pat ((piTable pat)[i - 1]'(by
          rw [piTable_length]; omega)) c := by
  have hpi_i := piTable_get hi
  have hpi_pred := piTable_get (pat := pat) (i := i - 1) (by omega)
  rw [hpi_i, hpi_pred]
  have hsucc : i - 1 + 1 = i := by omega
  rw [hsucc]
  -- Now: longestBorder (take (i+1) pat) = trans pat (longestBorder (take i pat)) c
  have hs_len : (take i pat).length = i := by
    rw [length_take]; omega
  have hs_ne : take i pat ≠ [] := by
    intro h
    rw [h] at hs_len
    simp at hs_len
    omega
  have hk_lt : longestBorder (take i pat) < i := by
    have h := (longestBorder_spec hs_ne).1
    rwa [hs_len] at h
  have hk_suf : take (longestBorder (take i pat)) pat <:+ take i pat := by
    have h := (longestBorder_spec hs_ne).2
    have htake : take (longestBorder (take i pat)) (take i pat)
        = take (longestBorder (take i pat)) pat := by
      rw [take_take, Nat.min_eq_left (Nat.le_of_lt hk_lt)]
    rwa [htake] at h
  have hequiv : ∀ j, j ≤ i →
      (Cand pat (take i pat ++ [c]) j
        ↔ Cand pat (take (longestBorder (take i pat)) pat ++ [c]) j) := by
    intro j hj
    apply cand_step_equiv (by omega : longestBorder (take i pat) ≤ pat.length)
      hk_suf _ hj
    intro j' hj' hcand
    apply longestBorder_max
    · rw [hs_len]; exact hj'
    · have htake : take j' (take i pat) = take j' pat := by
        rw [take_take, Nat.min_eq_left (Nat.le_of_lt hj')]
      rw [htake]
      exact hcand.2
  unfold trans
  apply Nat.le_antisymm
  · -- longest border of take (i+1) is a candidate for the transition
    apply lps_max
    have hlen1 : (take (i + 1) pat).length = i + 1 := by
      rw [length_take]; omega
    have hne1 : take (i + 1) pat ≠ [] := by
      intro h
      rw [h] at hlen1
      simp at hlen1
    obtain ⟨hj_lt, hj_suf⟩ := longestBorder_spec hne1
    rw [hlen1] at hj_lt
    apply (hequiv _ (by omega)).mp
    refine ⟨by omega, ?_⟩
    have htake : take (longestBorder (take (i + 1) pat)) (take (i + 1) pat)
        = take (longestBorder (take (i + 1) pat)) pat := by
      rw [take_take, Nat.min_eq_left (by omega)]
    rw [htake] at hj_suf
    rw [← hc]
    exact hj_suf
  · -- the transition result is a proper border of take (i+1)
    have hcand := lps_cand pat (take (longestBorder (take i pat)) pat ++ [c])
    have hj_le_i : lps pat (take (longestBorder (take i pat)) pat ++ [c]) ≤ i := by
      have hlen_take : (take (lps pat (take (longestBorder (take i pat)) pat ++ [c])) pat).length
          = lps pat (take (longestBorder (take i pat)) pat ++ [c]) := by
        rw [length_take]
        have := lps_le pat (take (longestBorder (take i pat)) pat ++ [c])
        omega
      have hle := suffix_length_le hcand.2
      rw [hlen_take] at hle
      simp [length_append] at hle
      omega
    have hcand' := (hequiv _ hj_le_i).mpr hcand
    apply longestBorder_max
    · have hlen1 : (take (i + 1) pat).length = i + 1 := by
        rw [length_take]; omega
      rw [hlen1]
      omega
    · have htake : take (lps pat (take (longestBorder (take i pat)) pat ++ [c]))
            (take (i + 1) pat)
          = take (lps pat (take (longestBorder (take i pat)) pat ++ [c])) pat := by
        rw [take_take, Nat.min_eq_left (by omega)]
      rw [htake, hc]
      exact hcand'.2


/-! ## Search scan -/

/-- Scan the remaining text from index `i` in state `k`, reporting the
    start offset `i + 1 - m` whenever the transition reaches the full
    pattern length `m`, then falling back to the longest proper border
    (`pi[m-1]`).  Mirrors the surface `algo_kmp_search` loop. -/
def scan (pat : List Nat) : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | c :: rest, i, k =>
      let k' := trans pat k c
      if k' = pat.length then
        (i + 1 - pat.length) :: scan pat rest (i + 1) (longestBorder pat)
      else
        scan pat rest (i + 1) k'

/-- Every offset where `pat` occurs in `text`, overlapping matches
    included; an empty pattern matches nowhere. -/
def kmpSearch (text pat : List Nat) : List Nat :=
  if pat = [] then [] else scan pat text 0 0

/-- `pat` occurs in `text` at offset `off`. -/
def Occurs (text pat : List Nat) (off : Nat) : Prop :=
  ∃ pre post, text = pre ++ pat ++ post ∧ pre.length = off

theorem occurs_iff_slice {text pat : List Nat} {off : Nat} :
    Occurs text pat off
      ↔ pat = take pat.length (drop off text)
        ∧ off + pat.length ≤ text.length := by
  constructor
  · rintro ⟨pre, post, htext, hpre⟩
    constructor
    · have hdrop : drop off text = pat ++ post := by
        rw [htext, ← hpre, append_assoc, drop_left]
      rw [hdrop, take_left]
    · have := congrArg length htext
      simp [length_append] at this
      omega
  · rintro ⟨hslice, hbound⟩
    refine ⟨take off text, drop (off + pat.length) text, ?_, ?_⟩
    · have h2 : drop off text = pat ++ drop (off + pat.length) text := by
        calc drop off text
            = take pat.length (drop off text)
              ++ drop pat.length (drop off text) :=
              (take_append_drop _ _).symm
          _ = pat ++ drop (off + pat.length) text := by
              rw [← hslice, drop_drop]
      calc text = take off text ++ drop off text :=
            (take_append_drop _ _).symm
        _ = take off text ++ pat ++ drop (off + pat.length) text := by
            rw [h2, append_assoc]
    · rw [length_take]
      omega

/-- An occurrence ending exactly at the end of `s ++ [c]` makes `pat` a
    suffix of `s ++ [c]`. -/
theorem occurs_end_suffix {pat s rest : List Nat} {c off : Nat}
    (hocc : Occurs (s ++ c :: rest) pat off)
    (hend : off + pat.length = s.length + 1) : pat <:+ s ++ [c] := by
  obtain ⟨pre, post, htext, hpre⟩ := hocc
  have h1 : (s ++ [c]) ++ rest = (pre ++ pat) ++ post := by
    calc (s ++ [c]) ++ rest = s ++ c :: rest := by
          rw [append_assoc]
          rfl
      _ = pre ++ pat ++ post := htext
      _ = (pre ++ pat) ++ post := by rw [append_assoc]
  have hlen : (s ++ [c]).length = (pre ++ pat).length := by
    simp only [length_append, length_singleton]
    omega
  have h2 := (append_inj h1 hlen).1
  exact ⟨pre, h2.symm⟩

/-- Scan correctness invariant: starting in the stored state for the
    already-processed prefix `s`, the scan of the remaining text reports
    exactly the occurrence offsets in `s ++ rest` whose occurrence ends
    after `s` (earlier ones were already reported). -/
theorem scan_spec {pat : List Nat} (hpat : pat ≠ []) :
    ∀ (rest s : List Nat) (off : Nat),
      off ∈ scan pat rest s.length (stored pat s)
        ↔ Occurs (s ++ rest) pat off ∧ s.length < off + pat.length := by
  intro rest
  induction rest with
  | nil =>
      intro s off
      constructor
      · intro h
        cases h
      · rintro ⟨⟨pre, post, htext, hpre⟩, hlt⟩
        have := congrArg length htext
        simp [length_append] at this
        omega
  | cons c rest ih =>
      intro s off
      have htotal : s ++ c :: rest = (s ++ [c]) ++ rest := by
        rw [append_assoc]
        rfl
      have hlen_succ : (s ++ [c]).length = s.length + 1 := by simp
      have hk' : trans pat (stored pat s) c = lps pat (s ++ [c]) :=
        (lps_step hpat s c).symm
      have hmpos : 0 < pat.length := by
        cases pat with
        | nil => exact absurd rfl hpat
        | cons a pat' => simp
      show off ∈ (if trans pat (stored pat s) c = pat.length then
            (s.length + 1 - pat.length)
              :: scan pat rest (s.length + 1) (longestBorder pat)
          else scan pat rest (s.length + 1) (trans pat (stored pat s) c))
        ↔ _
      by_cases hm : trans pat (stored pat s) c = pat.length
      · rw [ite_eq_left hm]
        have hstored_succ : stored pat (s ++ [c]) = longestBorder pat := by
          unfold stored
          rw [← hk', hm]
          exact ite_eq_left rfl
        have ih' := ih (s ++ [c]) off
        rw [hlen_succ, hstored_succ, ← htotal] at ih'
        constructor
        · intro h
          rcases mem_cons.mp h with rfl | htail
          · have hsuf : pat <:+ s ++ [c] :=
              lps_eq_length_iff.mp (by rw [← hk']; exact hm)
            obtain ⟨pre, hpre⟩ := hsuf
            have hpre_len : pre.length = s.length + 1 - pat.length := by
              have := congrArg length hpre
              simp [length_append] at this
              omega
            have hm_le : pat.length ≤ s.length + 1 := by
              have := congrArg length hpre
              simp [length_append] at this
              omega
            refine ⟨⟨pre, rest, ?_, hpre_len⟩, by omega⟩
            rw [htotal, ← hpre, append_assoc]
          · obtain ⟨hocc, hlt⟩ := ih'.mp htail
            exact ⟨hocc, by omega⟩
        · rintro ⟨hocc, hlt⟩
          by_cases hlt2 : s.length + 1 < off + pat.length
          · exact mem_cons_of_mem _ (ih'.mpr ⟨hocc, hlt2⟩)
          · have hoff : off = s.length + 1 - pat.length := by omega
            rw [hoff]
            exact mem_cons_self
      · rw [ite_eq_right hm]
        have hstored_succ : stored pat (s ++ [c])
            = trans pat (stored pat s) c := by
          unfold stored
          rw [← hk']
          exact ite_eq_right hm
        have ih' := ih (s ++ [c]) off
        rw [hlen_succ, hstored_succ, ← htotal] at ih'
        constructor
        · intro h
          obtain ⟨hocc, hlt⟩ := ih'.mp h
          exact ⟨hocc, by omega⟩
        · rintro ⟨hocc, hlt⟩
          apply ih'.mpr
          refine ⟨hocc, ?_⟩
          by_cases hlt2 : s.length + 1 < off + pat.length
          · exact hlt2
          · exfalso
            have hend : off + pat.length = s.length + 1 := by omega
            have hsuf := occurs_end_suffix hocc hend
            exact hm (by rw [hk']; exact lps_eq_length_iff.mpr hsuf)

theorem kmpSearch_empty_pattern (text : List Nat) :
    kmpSearch text [] = [] := by
  simp [kmpSearch]

/-- Soundness: every reported offset is a genuine occurrence. -/
theorem kmpSearch_sound {text pat : List Nat} {off : Nat}
    (h : off ∈ kmpSearch text pat) :
    pat = take pat.length (drop off text)
      ∧ off + pat.length ≤ text.length := by
  by_cases hpat : pat = []
  · subst hpat
    simp [kmpSearch] at h
  · have hscan : off ∈ scan pat text 0 0 := by
      simpa [kmpSearch, hpat] using h
    have hspec := (scan_spec hpat text [] off).mp (by
      simpa [stored_nil] using hscan)
    exact occurs_iff_slice.mp (by simpa using hspec.1)

/-- Completeness: every occurrence offset of a nonempty pattern is
    reported. -/
theorem kmpSearch_complete {text pat : List Nat} {off : Nat}
    (hpat : pat ≠ [])
    (hslice : pat = take pat.length (drop off text))
    (hbound : off + pat.length ≤ text.length) :
    off ∈ kmpSearch text pat := by
  have hmpos : 0 < pat.length := by
    cases pat with
    | nil => exact absurd rfl hpat
    | cons a pat' => simp
  have hocc : Occurs text pat off :=
    occurs_iff_slice.mpr ⟨hslice, hbound⟩
  have hscan := (scan_spec hpat text [] off).mpr
    ⟨by simpa using hocc, by simp; omega⟩
  simpa [kmpSearch, hpat, stored_nil] using hscan

theorem kmpSearch_mem_iff {text pat : List Nat} {off : Nat}
    (hpat : pat ≠ []) :
    off ∈ kmpSearch text pat
      ↔ pat = take pat.length (drop off text)
        ∧ off + pat.length ≤ text.length :=
  ⟨kmpSearch_sound, fun h => kmpSearch_complete hpat h.1 h.2⟩

/-- Reported offsets are strictly ascending (hence duplicate-free),
    matching the surface search. -/
theorem scan_pairwise {pat : List Nat} (hpat : pat ≠ []) :
    ∀ (rest s : List Nat),
      (scan pat rest s.length (stored pat s)).Pairwise (· < ·) := by
  intro rest
  induction rest with
  | nil =>
      intro s
      exact List.Pairwise.nil
  | cons c rest ih =>
      intro s
      have hlen_succ : (s ++ [c]).length = s.length + 1 := by simp
      have hk' : trans pat (stored pat s) c = lps pat (s ++ [c]) :=
        (lps_step hpat s c).symm
      show (if trans pat (stored pat s) c = pat.length then
            (s.length + 1 - pat.length)
              :: scan pat rest (s.length + 1) (longestBorder pat)
          else scan pat rest (s.length + 1)
            (trans pat (stored pat s) c)).Pairwise (· < ·)
      by_cases hm : trans pat (stored pat s) c = pat.length
      · rw [ite_eq_left hm]
        have hstored_succ : stored pat (s ++ [c]) = longestBorder pat := by
          unfold stored
          rw [← hk', hm]
          exact ite_eq_left rfl
        have hm_le : pat.length ≤ s.length + 1 := by
          have hsuf : pat <:+ s ++ [c] :=
            lps_eq_length_iff.mp (by rw [← hk']; exact hm)
          have := suffix_length_le hsuf
          simp at this
          omega
        rw [pairwise_cons]
        constructor
        · intro b hb
          have hb' : b ∈ scan pat rest (s ++ [c]).length
              (stored pat (s ++ [c])) := by
            rw [hlen_succ, hstored_succ]
            exact hb
          have hspec := (scan_spec hpat rest (s ++ [c]) b).mp hb'
          rw [hlen_succ] at hspec
          omega
        · have := ih (s ++ [c])
          rwa [hlen_succ, hstored_succ] at this
      · rw [ite_eq_right hm]
        have hstored_succ : stored pat (s ++ [c])
            = trans pat (stored pat s) c := by
          unfold stored
          rw [← hk']
          exact ite_eq_right hm
        have := ih (s ++ [c])
        rwa [hlen_succ, hstored_succ] at this

theorem kmpSearch_pairwise (text pat : List Nat) :
    (kmpSearch text pat).Pairwise (· < ·) := by
  by_cases hpat : pat = []
  · subst hpat
    simp [kmpSearch]
  · have := scan_pairwise hpat text []
    simpa [kmpSearch, hpat, stored_nil] using this

/-! ## Golden checks (byte values; 97 = 'a', 98 = 'b', 99 = 'c') -/

-- "ababaca" pi table, matching `algo_kmp_table`
example : piTable [97, 98, 97, 98, 97, 99, 97] = [0, 0, 1, 2, 3, 0, 1] := by
  decide

-- "aaaa" pi table
example : piTable [97, 97, 97, 97] = [0, 1, 2, 3] := by
  decide

-- "abcab" pi table
example : piTable [97, 98, 99, 97, 98] = [0, 0, 0, 1, 2] := by
  decide

-- Overlapping occurrences: "aaaa" in "aaaaaa"
example : kmpSearch [97, 97, 97, 97, 97, 97] [97, 97, 97, 97] = [0, 1, 2] := by
  decide

-- Overlapping occurrences: "abab" in "ababab"
example : kmpSearch [97, 98, 97, 98, 97, 98] [97, 98, 97, 98] = [0, 2] := by
  decide

-- "ababaca" in "abababaca": single occurrence at offset 2
example : kmpSearch [97, 98, 97, 98, 97, 98, 97, 99, 97]
    [97, 98, 97, 98, 97, 99, 97] = [2] := by
  decide

-- No match
example : kmpSearch [97, 98, 99] [98, 99, 100] = [] := by
  decide

-- Empty pattern matches nowhere
example : kmpSearch [97, 98, 99] [] = [] := by
  decide

-- Empty text, pattern longer than text
example : kmpSearch [] [97] = [] := by
  decide

example : kmpSearch [97, 98] [97, 98, 99] = [] := by
  decide


end AlgoKMP


end XPhageCore
