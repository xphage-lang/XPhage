/- XPhage formal core — AlgoPaths: algo stdlib models: shortest paths, MST, bounds, prefix, extremum.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.Linkage

namespace XPhageCore

/- ── Algo stdlib model: shortest paths ───────────────────────

   Correspondence with `graph_dijkstra`, `graph_bellman_ford`,
   `graph_floyd_warshall` and `graph_astar` in
   library/algo/algo.xh.  The weighted adjacency rows
   `wadj[u] = [(neighbour, weight), ...]` are flattened
   row-major into one edge list `E`; `WPath E a b c k` is a
   walk of `k` edges with total cost `c`, and `bf E s k` is
   the distance table after `k` Bellman-Ford relaxation
   rounds over `E` (`none` = not reached yet), each round a
   left fold of single-edge relaxations -- the surface's
   in-place row-by-row updates within a round, in the same
   order.  The surface Bellman-Ford runs at most `n - 1`
   rounds with an early stop on an unchanged round, so its
   table is `bf E s k` for some `k ≤ n - 1`, and its
   detection pass is exactly `Relaxable` below.  Proved for
   every edge list: a finite entry is always the cost of a
   real walk (`bf_achievable`); a walk of `k` edges bounds
   the entry from round `k` on (`bf_le_of_path_rounds`); some
   round reaches `v` iff a walk does (`bf_some_iff_path`,
   `bf_none_of_no_path`); once no edge can improve the table
   (`Stable`, the detection pass finding nothing) the table
   is the shortest-distance specification -- achievable and
   at most every walk's cost (`bf_stable_spec`); a reachable
   negative cycle makes the entries unbounded below
   (`bf_unbounded_of_negCycle`) and keeps the table relaxable
   after every round count, so the surface detection pass
   returns `none` (`relaxable_of_negCycle`).  The converse
   detection direction (relaxable after `n - 1` rounds
   implies a negative cycle) is mechanized in
   `AlgoBFConverse` below via the simple-path length bound.
   A* parent reconstruction is unmodelled
   (the Dijkstra frontier process is modelled in
   `AlgoDijkstra` below, the Floyd-Warshall
   intermediate-node loop in `AlgoFloyd`, and the A*
   frontier under a consistent heuristic in `AlgoAStar`).
   Those parts are pinned by
   tests/formal/check_algo_linkage.py against an independent
   specification oracle.  Dijkstra/A*/Floyd enter as
   specification corollaries of the same table: non-negative
   weights make every finite distance non-negative, so
   Dijkstra's `-1` unreachable sentinel cannot collide with
   a real distance (`dijkstra_spec`; the surface panics by
   name on a negative weight, on an out-of-range node, and
   A* on a wrong-length heuristic -- those panics are
   validity hypotheses here, not modelled); all-pairs is the
   per-source specification row by row
   (`allPairs_stable_spec`, negative cycle anywhere via
   `relaxable_of_negCycle_anywhere`; the surface returns
   `none` iff some diagonal entry goes negative); under an
   admissible heuristic the start heuristic lower-bounds the
   optimal goal distance and the goal entry is an achievable
   cost no walk beats (`astar_spec`), heuristic `0`
   everywhere being admissible under non-negative weights
   (`admissible_zero_of_nonneg`) -- Dijkstra with path
   reconstruction, as documented on the surface.  Sources:
   Dijkstra, "A note on two problems in connexion with
   graphs", Numerische Mathematik 1, 1959; Bellman, "On a
   routing problem", Quarterly of Applied Mathematics
   16(1), 1958, and Ford, "Network Flow Theory", RAND
   P-923, 1956; Floyd, "Algorithm 97: Shortest path", CACM
   5(6), 1962, and Warshall, "A theorem on boolean matrices",
   JACM 9(1), 1962; Hart, Nilsson & Raphael, "A formal basis
   for the heuristic determination of minimum cost paths",
   IEEE Transactions on Systems Science and Cybernetics
   4(2), 1968.  The model and proofs are this project's
   own. -/

namespace AlgoSP

abbrev Edge := Nat × Nat × Int

/-- Weighted path over an edge list: `WPath E a b c k` is a walk
    from `a` to `b` using `k` edges of `E` with total cost `c`. -/
inductive WPath (E : List Edge) : Nat → Nat → Int → Nat → Prop where
  | refl (a : Nat) : WPath E a a 0 0
  | step {a b c : Nat} {cost : Int} {k : Nat} {w : Int} :
      WPath E a b cost k → (b, c, w) ∈ E →
      WPath E a c (cost + w) (k + 1)

theorem WPath.append {E : List Edge} {a b d : Nat}
    {c₁ c₂ : Int} {k₁ k₂ : Nat}
    (h₁ : WPath E a b c₁ k₁) (h₂ : WPath E b d c₂ k₂) :
    WPath E a d (c₁ + c₂) (k₁ + k₂) := by
  induction h₂ with
  | refl => simpa using h₁
  | step _ he ih =>
      have h := WPath.step ih he
      have hcost : ∀ x y : Int, c₁ + x + y = c₁ + (x + y) :=
        fun x y => by omega
      have hlen : ∀ x : Nat, k₁ + x + 1 = k₁ + (x + 1) :=
        fun x => by omega
      exact (hlen _) ▸ (hcost _ _) ▸ h

def minOpt : Option Int → Option Int → Option Int
  | none, b => b
  | some x, none => some x
  | some x, some y => some (min x y)

theorem minOpt_eq_some {a b : Option Int} {z : Int}
    (h : minOpt a b = some z) : a = some z ∨ b = some z := by
  cases a with
  | none => exact Or.inr h
  | some x =>
      cases b with
      | none => exact Or.inl h
      | some y =>
          simp only [minOpt, Option.some.injEq] at h
          rcases Int.le_total x y with hle | hle
          · rw [Int.min_eq_left hle] at h; exact Or.inl (by rw [h])
          · rw [Int.min_eq_right hle] at h; exact Or.inr (by rw [h])

theorem minOpt_le_left {b : Option Int} {x : Int} :
    ∃ z, minOpt (some x) b = some z ∧ z ≤ x := by
  cases b with
  | none => exact ⟨x, rfl, Int.le_refl x⟩
  | some y =>
      exact ⟨min x y, rfl, by omega⟩

theorem minOpt_le_right {a : Option Int} {y : Int} :
    ∃ z, minOpt a (some y) = some z ∧ z ≤ y := by
  cases a with
  | none => exact ⟨y, rfl, Int.le_refl y⟩
  | some x =>
      exact ⟨min x y, rfl, by omega⟩

/-- One Bellman-Ford relaxation of a single edge against a
    distance table `d` (`none` = not reached yet). -/
def relaxEdge (d : Nat → Option Int) (e : Edge) : Nat → Option Int :=
  fun v => if v = e.2.1 then
    minOpt (d v) ((d e.1).map (· + e.2.2)) else d v

/-- One full relaxation round over the edge list, in list order
    (the surface relaxes row by row; order within a round does
    not affect the specification proved below). -/
def round (E : List Edge) (d : Nat → Option Int) : Nat → Option Int :=
  E.foldl relaxEdge d

def init (s : Nat) : Nat → Option Int :=
  fun v => if v = s then some 0 else none

/-- `bf E s k`: distances after `k` relaxation rounds. -/
def bf (E : List Edge) (s : Nat) : Nat → Nat → Option Int
  | 0 => init s
  | k + 1 => round E (bf E s k)

theorem relaxEdge_some {d : Nat → Option Int} {e : Edge}
    {v : Nat} {z : Int} (h : relaxEdge d e v = some z) :
    d v = some z ∨
      (v = e.2.1 ∧ ∃ x, d e.1 = some x ∧ z = x + e.2.2) := by
  unfold relaxEdge at h
  by_cases hv : v = e.2.1
  · rw [ite_eq_left hv] at h
    rcases minOpt_eq_some h with h' | h'
    · exact Or.inl h'
    · refine Or.inr ⟨hv, ?_⟩
      cases hd : d e.1 with
      | none => simp [hd] at h'
      | some x =>
          simp [hd] at h'
          exact ⟨x, rfl, h'.symm⟩
  · rw [ite_eq_right hv] at h
    exact Or.inl h

theorem relaxEdge_le_of_some {d : Nat → Option Int} {e : Edge}
    {v : Nat} {x : Int} (h : d v = some x) :
    ∃ z, relaxEdge d e v = some z ∧ z ≤ x := by
  unfold relaxEdge
  by_cases hv : v = e.2.1
  · rw [ite_eq_left hv, h]
    exact minOpt_le_left
  · rw [ite_eq_right hv]
    exact ⟨x, h, Int.le_refl x⟩

theorem relaxEdge_target_le {d : Nat → Option Int} {e : Edge}
    {x : Int} (h : d e.1 = some x) :
    ∃ z, relaxEdge d e e.2.1 = some z ∧ z ≤ x + e.2.2 := by
  unfold relaxEdge
  rw [ite_eq_left rfl]
  have : (d e.1).map (· + e.2.2) = some (x + e.2.2) := by simp [h]
  rw [this]
  exact minOpt_le_right

/-- A distance table is achievable when every finite entry is
    the cost of an actual walk from `s`. -/
def Achievable (E : List Edge) (s : Nat) (d : Nat → Option Int) : Prop :=
  ∀ v z, d v = some z → ∃ k, WPath E s v z k

theorem foldl_relax_achievable {E : List Edge} {s : Nat} :
    ∀ (L : List Edge) (d : Nat → Option Int),
      (∀ e ∈ L, e ∈ E) → Achievable E s d →
      Achievable E s (L.foldl relaxEdge d) := by
  intro L
  induction L with
  | nil => intro d _ h; exact h
  | cons e L ih =>
      intro d hL hach
      apply ih _ (fun f hf => hL f (List.mem_cons_of_mem e hf))
      intro v z hz
      rcases relaxEdge_some hz with h' | ⟨rfl, x, hx, rfl⟩
      · exact hach v z h'
      · obtain ⟨k, hk⟩ := hach e.1 x hx
        exact ⟨k + 1, WPath.step hk (hL e List.mem_cons_self)⟩

theorem foldl_relax_le {v : Nat} :
    ∀ (L : List Edge) (d : Nat → Option Int) (x : Int),
      d v = some x →
      ∃ z, (L.foldl relaxEdge d) v = some z ∧ z ≤ x := by
  intro L
  induction L with
  | nil => intro d x h; exact ⟨x, h, Int.le_refl x⟩
  | cons e L ih =>
      intro d x h
      obtain ⟨z, hz, hle⟩ := relaxEdge_le_of_some (e := e) h
      obtain ⟨z', hz', hle'⟩ := ih (relaxEdge d e) z hz
      exact ⟨z', hz', Int.le_trans hle' hle⟩

theorem foldl_relax_edge_le {e : Edge} :
    ∀ (L : List Edge) (d : Nat → Option Int) (x : Int),
      e ∈ L → d e.1 = some x →
      ∃ z, (L.foldl relaxEdge d) e.2.1 = some z ∧ z ≤ x + e.2.2 := by
  intro L
  induction L with
  | nil => intro d x hmem; simp at hmem
  | cons f L ih =>
      intro d x hmem h
      rcases List.mem_cons.mp hmem with rfl | hmem
      · obtain ⟨z, hz, hle⟩ := relaxEdge_target_le h
        obtain ⟨z', hz', hle'⟩ := foldl_relax_le L (relaxEdge d e) z hz
        exact ⟨z', hz', Int.le_trans hle' hle⟩
      · obtain ⟨z, hz, hle⟩ := relaxEdge_le_of_some (e := f) h
        obtain ⟨z', hz', hle'⟩ := ih (relaxEdge d f) z hmem hz
        exact ⟨z', hz', by omega⟩

theorem bf_achievable (E : List Edge) (s : Nat) :
    ∀ k, Achievable E s (bf E s k) := by
  intro k
  induction k with
  | zero =>
      intro v z hz
      simp only [bf, init] at hz
      by_cases hv : v = s
      · rw [ite_eq_left hv] at hz
        injection hz with hz
        exact ⟨0, by rw [hv, ← hz]; exact WPath.refl s⟩
      · rw [ite_eq_right hv] at hz
        simp at hz
  | succ k ih =>
      exact foldl_relax_achievable E (bf E s k)
        (fun e he => he) ih

theorem bf_le_of_path {E : List Edge} {s v : Nat} {c : Int} {k : Nat}
    (h : WPath E s v c k) :
    ∃ z, bf E s k v = some z ∧ z ≤ c := by
  induction h with
  | refl =>
      exact ⟨0, by simp [bf, init], Int.le_refl 0⟩
  | step _ he ih =>
      obtain ⟨z, hz, hle⟩ := ih
      obtain ⟨z', hz', hle'⟩ :=
        foldl_relax_edge_le E (bf E s _) z he hz
      exact ⟨z', hz', by dsimp only at hle'; omega⟩

theorem bf_mono_le {E : List Edge} {s v : Nat} {x : Int} {k m : Nat}
    (h : bf E s k v = some x) (hkm : k ≤ m) :
    ∃ z, bf E s m v = some z ∧ z ≤ x := by
  obtain ⟨t, rfl⟩ := Nat.le.dest hkm
  clear hkm
  induction t with
  | zero => simpa using ⟨x, h, Int.le_refl x⟩
  | succ t ih =>
      obtain ⟨z, hz, hle⟩ := ih
      have hstep : bf E s (k + (t + 1)) =
          round E (bf E s (k + t)) := by
        rw [show k + (t + 1) = (k + t) + 1 from by omega]
        rfl
      rw [hstep]
      obtain ⟨z', hz', hle'⟩ := foldl_relax_le E (bf E s (k + t)) z hz
      exact ⟨z', hz', Int.le_trans hle' hle⟩

theorem bf_le_of_path_rounds {E : List Edge} {s v : Nat}
    {c : Int} {k m : Nat} (h : WPath E s v c k) (hkm : k ≤ m) :
    ∃ z, bf E s m v = some z ∧ z ≤ c := by
  obtain ⟨z, hz, hle⟩ := bf_le_of_path h
  obtain ⟨z', hz', hle'⟩ := bf_mono_le hz hkm
  exact ⟨z', hz', Int.le_trans hle' hle⟩

/-- Reachability characterisation: some round count reaches `v`
    iff a walk from `s` to `v` exists.  In particular a `none`
    at every round count means unreachable, and a finite entry
    is always the cost of a real walk (`bf_achievable`). -/
theorem bf_some_iff_path {E : List Edge} {s v : Nat} :
    (∃ m z, bf E s m v = some z) ↔ ∃ c k, WPath E s v c k := by
  constructor
  · rintro ⟨m, z, hz⟩
    obtain ⟨k, hk⟩ := bf_achievable E s m v z hz
    exact ⟨z, k, hk⟩
  · rintro ⟨c, k, hk⟩
    obtain ⟨z, hz, _⟩ := bf_le_of_path hk
    exact ⟨k, z, hz⟩

theorem bf_none_of_no_path {E : List Edge} {s v : Nat}
    (h : ∀ c k, ¬ WPath E s v c k) (m : Nat) :
    bf E s m v = none := by
  cases hbf : bf E s m v with
  | none => rfl
  | some z =>
      obtain ⟨k, hk⟩ := bf_achievable E s m v z hbf
      exact absurd hk (h z k)

/-- No edge can improve the table: the surface's early-stop /
    detection-pass condition, as a specification. -/
def Stable (E : List Edge) (d : Nat → Option Int) : Prop :=
  ∀ e ∈ E, ∀ x, d e.1 = some x →
    ∃ z, d e.2.1 = some z ∧ z ≤ x + e.2.2

/-- Some edge can still improve the table (target unreached, or
    strictly cheaper via this edge): exactly what the surface
    detection pass looks for after its rounds. -/
def Relaxable (E : List Edge) (d : Nat → Option Int) : Prop :=
  ∃ e ∈ E, ∃ x, d e.1 = some x ∧
    ∀ z, d e.2.1 = some z → x + e.2.2 < z

theorem stable_of_not_relaxable {E : List Edge} {d : Nat → Option Int}
    (h : ¬ Relaxable E d) : Stable E d := by
  intro e he x hx
  cases hd : d e.2.1 with
  | none =>
      exfalso
      apply h
      exact ⟨e, he, x, hx, fun z hz => by rw [hd] at hz; simp at hz⟩
  | some z =>
      by_cases hle : z ≤ x + e.2.2
      · exact ⟨z, rfl, hle⟩
      · exfalso
        apply h
        refine ⟨e, he, x, hx, fun z' hz' => ?_⟩
        rw [hd] at hz'
        injection hz' with hz'
        omega

theorem stable_le_path {E : List Edge} {d : Nat → Option Int}
    {s v : Nat} {c : Int} {k : Nat} {ds : Int}
    (hstable : Stable E d) (hs : d s = some ds)
    (h : WPath E s v c k) :
    ∃ z, d v = some z ∧ z ≤ ds + c := by
  induction h with
  | refl => exact ⟨ds, hs, by simp⟩
  | step _ he ih =>
      obtain ⟨z, hz, hle⟩ := ih
      obtain ⟨z', hz', hle'⟩ := hstable _ he z hz
      exact ⟨z', hz', by dsimp only at hle'; omega⟩

/-- The shortest-distance specification, once the table is
    stable: every finite entry is the cost of a real walk, and
    it is at most the cost of every walk to that node.  This is
    the optimality statement for Bellman-Ford (and, under
    non-negative weights, for Dijkstra; see below). -/
theorem bf_stable_spec {E : List Edge} {s : Nat} {k : Nat}
    (hstable : Stable E (bf E s k)) :
    (∀ v z, bf E s k v = some z → ∃ len, WPath E s v z len) ∧
    (∀ v c len, WPath E s v c len →
      ∃ z, bf E s k v = some z ∧ z ≤ c) := by
  refine ⟨fun v z hz => bf_achievable E s k v z hz, ?_⟩
  intro v c len hpath
  obtain ⟨ds, hds, hdsle⟩ :=
    bf_le_of_path_rounds (E := E) (WPath.refl s) (Nat.zero_le k)
  obtain ⟨z, hz, hle⟩ := stable_le_path hstable hds hpath
  exact ⟨z, hz, by omega⟩

/-- A negative-weight cycle reachable from `s`: a walk from `s`
    to some `u` on a negative closed walk. -/
def NegCycleFrom (E : List Edge) (s : Nat) : Prop :=
  ∃ u c₁ k₁ cyc k₂,
    WPath E s u c₁ k₁ ∧ WPath E u u cyc k₂ ∧ cyc < 0

theorem path_iter_cycle {E : List Edge} {s u : Nat}
    {c₁ cyc : Int} {k₁ k₂ : Nat}
    (h₁ : WPath E s u c₁ k₁) (h₂ : WPath E u u cyc k₂) :
    ∀ m : Nat, WPath E s u (c₁ + (m : Int) * cyc) (k₁ + m * k₂) := by
  intro m
  induction m with
  | zero => simpa using h₁
  | succ m ih =>
      have h := ih.append h₂
      have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by simp
      have hcost : c₁ + (m : Int) * cyc + cyc =
          c₁ + ((m + 1 : Nat) : Int) * cyc := by
        rw [hcast, Int.add_mul, Int.one_mul]; omega
      have hlen : k₁ + m * k₂ + k₂ = k₁ + (m + 1) * k₂ := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact hlen ▸ hcost ▸ h

theorem exists_iter_lt {c₁ cyc B : Int} (hcyc : cyc < 0) :
    ∃ m : Nat, c₁ + (m : Int) * cyc < B := by
  refine ⟨Int.toNat (c₁ - B + 1), ?_⟩
  have hm : (Int.toNat (c₁ - B + 1) : Int) ≥ c₁ - B + 1 := by omega
  have hm0 : (0 : Int) ≤ (Int.toNat (c₁ - B + 1) : Int) := by omega
  have hmul : (Int.toNat (c₁ - B + 1) : Int) * cyc ≤
      (Int.toNat (c₁ - B + 1) : Int) * (-1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hm0
  omega

/-- With a reachable negative cycle the model distances are
    unbounded below: enough rounds beat any bound. -/
theorem bf_unbounded_of_negCycle {E : List Edge} {s : Nat}
    (h : NegCycleFrom E s) :
    ∃ u, ∀ B : Int, ∃ m z, bf E s m u = some z ∧ z < B := by
  obtain ⟨u, c₁, k₁, cyc, k₂, h₁, h₂, hcyc⟩ := h
  refine ⟨u, fun B => ?_⟩
  obtain ⟨m, hm⟩ := exists_iter_lt (c₁ := c₁) (B := B) hcyc
  obtain ⟨z, hz, hle⟩ := bf_le_of_path (path_iter_cycle h₁ h₂ m)
  exact ⟨k₁ + m * k₂, z, hz, by omega⟩

/-- Detection completeness: with a reachable negative cycle the
    table is still relaxable after *every* round count, in
    particular after the surface's `n - 1` rounds (and its
    early stop can never fire), so the surface detection pass
    returns `none`.  The converse -- relaxable after `n - 1`
    rounds implies a negative cycle -- needs the simple-path
    length bound and is not mechanized here; it is pinned by
    the linkage cases instead. -/
theorem relaxable_of_negCycle {E : List Edge} {s : Nat}
    (h : NegCycleFrom E s) (k : Nat) :
    Relaxable E (bf E s k) := by
  obtain ⟨u, c₁, k₁, cyc, k₂, h₁, h₂, hcyc⟩ := h
  by_cases hnot : Relaxable E (bf E s k)
  · exact hnot
  exfalso
  have hstable := stable_of_not_relaxable hnot
  obtain ⟨z, hz, -⟩ := (bf_stable_spec hstable).2 u c₁ k₁ h₁
  obtain ⟨m, hm⟩ := exists_iter_lt (c₁ := c₁) (B := z) hcyc
  obtain ⟨z', hz', hle'⟩ :=
    (bf_stable_spec hstable).2 u _ _ (path_iter_cycle h₁ h₂ m)
  rw [hz] at hz'
  injection hz' with hz'
  omega

theorem path_cost_nonneg {E : List Edge}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2) {a b : Nat} {c : Int} {k : Nat}
    (h : WPath E a b c k) : 0 ≤ c := by
  induction h with
  | refl => exact Int.le_refl 0
  | step _ he ih =>
      have hw := hnn _ he
      dsimp only at hw
      omega

/-- Dijkstra corollary: under non-negative weights (the surface
    panics on a negative weight instead of answering) every
    finite model distance is non-negative -- so the surface's
    `-1` unreachable sentinel can never collide with a real
    distance -- and stability gives the same achievable +
    optimal specification as Bellman-Ford. -/
theorem dijkstra_spec {E : List Edge} {s : Nat} {k : Nat}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2)
    (hstable : Stable E (bf E s k)) :
    (∀ v z, bf E s k v = some z →
      (∃ len, WPath E s v z len) ∧ 0 ≤ z) ∧
    (∀ v c len, WPath E s v c len →
      ∃ z, bf E s k v = some z ∧ z ≤ c) ∧
    (∀ v, (∀ c len, ¬ WPath E s v c len) → bf E s k v = none) := by
  obtain ⟨hach, hopt⟩ := bf_stable_spec hstable
  refine ⟨fun v z hz => ⟨hach v z hz, ?_⟩, hopt,
    fun v hv => bf_none_of_no_path hv k⟩
  obtain ⟨len, hlen⟩ := hach v z hz
  exact path_cost_nonneg hnn hlen

/-- All-pairs as per-source specification: the Floyd-Warshall
    surface result must agree, entry by entry, with the
    single-source specification from each row's source.  The
    surface `k`-loop itself is not modelled; the linkage cases
    pin the agreement (including `none` on a negative cycle
    anywhere, whose model side is `relaxable_of_negCycle`
    applied at a node on the cycle). -/
def allPairs (E : List Edge) (k i j : Nat) : Option Int :=
  bf E i k j

theorem allPairs_stable_spec {E : List Edge} {k : Nat}
    (hstable : ∀ i, Stable E (bf E i k)) (i : Nat) :
    (∀ j z, allPairs E k i j = some z →
      ∃ len, WPath E i j z len) ∧
    (∀ j c len, WPath E i j c len →
      ∃ z, allPairs E k i j = some z ∧ z ≤ c) :=
  bf_stable_spec (hstable i)

theorem relaxable_of_negCycle_anywhere {E : List Edge} {u : Nat}
    {cyc : Int} {k₂ : Nat}
    (h₂ : WPath E u u cyc k₂) (hcyc : cyc < 0) (k : Nat) :
    Relaxable E (bf E u k) :=
  relaxable_of_negCycle ⟨u, 0, 0, cyc, k₂, WPath.refl u, h₂, hcyc⟩ k

/-- Admissible heuristic: never overestimates the true remaining
    cost to the goal (the caller's responsibility on the
    surface, as in Hart/Nilsson/Raphael). -/
def Admissible (E : List Edge) (h : Nat → Int) (goal : Nat) : Prop :=
  ∀ v c k, WPath E v goal c k → h v ≤ c

theorem admissible_zero_of_nonneg {E : List Edge} {goal : Nat}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2) :
    Admissible E (fun _ => 0) goal :=
  fun _v _c _k hpath => path_cost_nonneg hnn hpath

/-- A* specification corollary: under an admissible heuristic
    the heuristic at the start lower-bounds the optimal
    distance, and a stable table's goal entry is an achievable
    walk cost no walk beats -- so a returned shortest path
    (the surface reconstructs one; path reconstruction and the
    heap frontier are not modelled, linkage-pinned instead)
    has cost exactly that entry.  Heuristic `0` everywhere is
    admissible under non-negative weights
    (`admissible_zero_of_nonneg`): Dijkstra with path
    reconstruction, as documented on the surface. -/
theorem astar_spec {E : List Edge} {s goal : Nat} {k : Nat}
    {h : Nat → Int} (hadm : Admissible E h goal)
    (hstable : Stable E (bf E s k))
    {z : Int} (hz : bf E s k goal = some z) :
    h s ≤ z ∧ (∃ len, WPath E s goal z len) ∧
    (∀ c len, WPath E s goal c len → z ≤ c) := by
  obtain ⟨hach, hopt⟩ := bf_stable_spec hstable
  obtain ⟨len, hlen⟩ := hach goal z hz
  refine ⟨hadm s z len hlen, ⟨len, hlen⟩, fun c len' hpath => ?_⟩
  obtain ⟨z', hz', hle'⟩ := hopt goal c len' hpath
  rw [hz] at hz'
  injection hz' with hz'
  omega

-- Golden graph: 0→1 (4), 0→2 (1), 2→1 (2), 1→3 (1), 2→3 (5);
-- node 4 isolated.  Shortest 0→3 is 0→2→1→3, cost 4.
def goldenEdges : List Edge :=
  [(0, 1, 4), (0, 2, 1), (2, 1, 2), (1, 3, 1), (2, 3, 5)]

example : bf goldenEdges 0 3 3 = some 4 := by decide
example : bf goldenEdges 0 3 1 = some 3 := by decide
example : bf goldenEdges 0 3 4 = none := by decide
example : Stable goldenEdges (bf goldenEdges 0 3) := by
  have d0 : bf goldenEdges 0 3 0 = some 0 := by decide
  have d1 : bf goldenEdges 0 3 1 = some 3 := by decide
  have d2 : bf goldenEdges 0 3 2 = some 1 := by decide
  have d3 : bf goldenEdges 0 3 3 = some 4 := by decide
  intro e he x hx
  simp only [goldenEdges, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    dsimp only at hx ⊢ <;>
    simp only [d0, d1, d2, d3, Option.some.injEq] at hx ⊢ <;>
    exact ⟨_, rfl, by omega⟩

end AlgoSP

/- ── Algo stdlib model: minimum spanning forest ───────────

   Correspondence with `graph_kruskal` and `graph_prim` in
   library/algo/algo.xh.  Kruskal's surface contract: `n`
   nodes (negative `n` or an out-of-range endpoint panics
   by name -- validity hypotheses here, not modelled),
   edges `(u, v, w)` with weights of any sign, sorted by
   `(weight, min endpoint, max endpoint)`, self-loops
   skipped, an edge kept exactly when union-find joins two
   different components, output endpoints normalised
   smaller-first in processing order; a disconnected graph
   yields a minimum spanning forest.  The model input `L`
   is that sorted edge list (`Sorted`: nondecreasing
   weight; the endpoint tie-break and normalisation are
   abstracted away and pinned by the linkage oracle), the
   union-find partition is abstracted to connectivity
   `Conn` of the accepted edges (the `AlgoUF` partition
   maintained by the surface has exactly these components;
   its array layout is not modelled), self-loops are
   rejected by `Conn A a a` (`kruskalFrom_self_loop`), and
   accepted edges accumulate in reverse processing order.
   Proved for every sorted edge list: the accepted edges
   are a subset of the input (`kruskal_subset`), form a
   forest in the path formulation -- no accepted edge's
   endpoints are connected by the other accepted edges
   (`kruskal_forest`) -- span exactly the input's
   connectivity components (`kruskal_spanning`: `u, v`
   connected by accepted edges iff connected by input
   edges), and are minimum: no heavier than any spanning
   forest of the same edge list, with the same edge count
   (`kruskal_minimal`, via the cut-exchange lemma
   `exchange_crossing` -- a crossing edge of any spanning
   forest exchanges for the lightest remaining edge
   preserving forest and connectivity).  Prim's surface
   contract: one tree grown from `start` over weighted
   adjacency (both directions added for undirected), the
   cheapest frontier edge by `(weight, from, to)` taken
   each step, only `start`'s component covered, returned
   in addition order.  The frontier-heap process is
   modelled in the `AlgoPrim` section below; here Prim
   enters as its specification
   (`PrimSpec`: forest of component edges reaching every
   node `start` reaches), and the Kruskal forest of the
   component is proved to meet that specification with
   optimum weight and edge count, so the Prim optimum
   equals the Kruskal optimum on the component
   (`prim_spec_optimal`,
   `kruskal_componentEdges_primSpec`).  The exact surface
   Kruskal/Prim edge order and tie discipline are pinned
   by tests/formal/check_algo_linkage.py against an
   independent oracle that also brute-forces the minimum
   spanning forest weight by subset enumeration.  Sources:
   Kruskal, "On the shortest spanning subtree of a graph
   and the traveling salesman problem", Proc. AMS 7(1),
   1956; Prim, "Shortest connection networks and some
   generalizations", Bell System Technical Journal 36(6),
   1957.  The model and proofs are this project's own. -/

namespace AlgoMST

attribute [local instance] Classical.propDecidable

abbrev Edge := Nat × Nat × Int

def eu (e : Edge) : Nat := e.1
def ev (e : Edge) : Nat := e.2.1
def ew (e : Edge) : Int := e.2.2

/-- Undirected connectivity by a walk of `k` edges of `H`
    (edges usable in either direction). -/
inductive ConnN (H : List Edge) : Nat → Nat → Nat → Prop where
  | refl (a : Nat) : ConnN H a a 0
  | step {a c : Nat} {k : Nat} (b : Nat) (e : Edge) :
      ConnN H a b k → e ∈ H →
      ((eu e = b ∧ ev e = c) ∨ (eu e = c ∧ ev e = b)) →
      ConnN H a c (k + 1)

def Conn (H : List Edge) (a b : Nat) : Prop := ∃ k, ConnN H a b k

theorem conn_refl (H : List Edge) (a : Nat) : Conn H a a :=
  ⟨0, ConnN.refl a⟩

theorem conn_edge {H : List Edge} {e : Edge} (he : e ∈ H) :
    Conn H (eu e) (ev e) :=
  ⟨1, ConnN.step _ _ (ConnN.refl _) he (Or.inl ⟨rfl, rfl⟩)⟩

theorem conn_edge_symm {H : List Edge} {e : Edge} (he : e ∈ H) :
    Conn H (ev e) (eu e) :=
  ⟨1, ConnN.step _ _ (ConnN.refl _) he (Or.inr ⟨rfl, rfl⟩)⟩

theorem conn_trans {H : List Edge} {a b c : Nat} :
    Conn H a b → Conn H b c → Conn H a c := by
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
  induction h₂ generalizing a with
  | refl => exact ⟨k₁, h₁⟩
  | step _ _ h₂ he hor ih =>
      obtain ⟨k, hk⟩ := ih h₁
      exact ⟨k + 1, ConnN.step _ _ hk he hor⟩

theorem conn_symm {H : List Edge} {a b : Nat} :
    Conn H a b → Conn H b a := by
  rintro ⟨k, h⟩
  induction h with
  | refl => exact conn_refl _ _
  | step _ _ _ he hor ih =>
      apply conn_trans _ ih
      cases hor with
      | inl hor => rw [← hor.1, ← hor.2]; exact conn_edge_symm he
      | inr hor => rw [← hor.1, ← hor.2]; exact conn_edge he

theorem conn_mono {H G : List Edge} (hsub : ∀ e ∈ H, e ∈ G)
    {a b : Nat} : Conn H a b → Conn G a b := by
  rintro ⟨k, h⟩
  induction h with
  | refl => exact conn_refl _ _
  | step _ _ _ he hor ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, ConnN.step _ _ hk (hsub _ he) hor⟩

theorem conn_eq_of_mem_eq {H G : List Edge}
    (hmem : ∀ e, e ∈ H ↔ e ∈ G) {a b : Nat} :
    Conn H a b ↔ Conn G a b :=
  ⟨conn_mono (fun e he => (hmem e).mp he),
   conn_mono (fun e he => (hmem e).mpr he)⟩

/-- Path decomposition at one distinguished edge: a walk in
    `e :: G` either avoids `e`, or crosses it in one of the
    two directions (subwalks in `G`). -/
theorem conn_cons_cases {e : Edge} {G : List Edge} {a b : Nat}
    (h : Conn (e :: G) a b) :
    Conn G a b ∨ (Conn G a (eu e) ∧ Conn G (ev e) b) ∨
      (Conn G a (ev e) ∧ Conn G (eu e) b) := by
  obtain ⟨k, hk⟩ := h
  induction hk with
  | refl => exact Or.inl (conn_refl _ _)
  | step _ _ _ hf hor ih =>
      cases hf with
      | head =>
          cases hor with
          | inl hor =>
              obtain ⟨rfl, rfl⟩ := hor
              cases ih with
              | inl ih => exact Or.inr (Or.inl ⟨ih, conn_refl _ _⟩)
              | inr ih =>
                  cases ih with
                  | inl ih => exact Or.inr (Or.inl ⟨ih.1, conn_refl _ _⟩)
                  | inr ih => exact Or.inl ih.1
          | inr hor =>
              obtain ⟨rfl, rfl⟩ := hor
              cases ih with
              | inl ih => exact Or.inr (Or.inr ⟨ih, conn_refl _ _⟩)
              | inr ih =>
                  cases ih with
                  | inl ih => exact Or.inl ih.1
                  | inr ih => exact Or.inr (Or.inr ⟨ih.1, conn_refl _ _⟩)
      | tail _ hf =>
          have hbc := by
            cases hor with
            | inl hor =>
                have h1 := conn_edge hf
                rw [hor.1, hor.2] at h1; exact h1
            | inr hor =>
                have h1 := conn_edge_symm hf
                rw [hor.2, hor.1] at h1; exact h1
          cases ih with
          | inl ih => exact Or.inl (conn_trans ih hbc)
          | inr ih =>
              cases ih with
              | inl ih =>
                  exact Or.inr (Or.inl ⟨ih.1, conn_trans ih.2 hbc⟩)
              | inr ih =>
                  exact Or.inr (Or.inr ⟨ih.1, conn_trans ih.2 hbc⟩)

theorem conn_erase_cases {H : List Edge} {f : Edge} (hf : f ∈ H)
    {a b : Nat} (h : Conn H a b) :
    Conn (H.erase f) a b ∨
      (Conn (H.erase f) a (eu f) ∧ Conn (H.erase f) (ev f) b) ∨
      (Conn (H.erase f) a (ev f) ∧ Conn (H.erase f) (eu f) b) := by
  apply conn_cons_cases (e := f) (G := H.erase f)
  apply conn_mono _ h
  intro x hx
  by_cases hxf : x = f
  · subst hxf; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hxf).mpr hx)

/-- An edge whose endpoints are already connected adds no
    connectivity. -/
theorem conn_redundant {e : Edge} {G : List Edge}
    (hconn : Conn G (eu e) (ev e)) {a b : Nat}
    (h : Conn (e :: G) a b) : Conn G a b := by
  cases conn_cons_cases h with
  | inl h => exact h
  | inr h =>
      cases h with
      | inl h => exact conn_trans (conn_trans h.1 hconn) h.2
      | inr h =>
          exact conn_trans (conn_trans h.1 (conn_symm hconn)) h.2

/-- Acyclicity, path formulation: no edge's endpoints are
    connected by the remaining edges. -/
def Forest (H : List Edge) : Prop :=
  ∀ e ∈ H, ¬ Conn (H.erase e) (eu e) (ev e)

theorem erase_cons_of_ne {g h : Edge} (hne : h ≠ g) (G : List Edge) :
    (g :: G).erase h = g :: G.erase h := by
  rw [List.erase_cons]
  simp [show g ≠ h from fun hh => hne hh.symm]

theorem nodup_not_mem_erase {H : List Edge} (hnd : H.Nodup)
    (a : Edge) : a ∉ H.erase a := by
  induction H with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      by_cases h : x = a
      · subst h; rw [List.erase_cons_head]; exact hnd.1
      · rw [erase_cons_of_ne (fun hh => h hh.symm)]
        simp only [List.mem_cons, not_or]
        exact ⟨fun hh => h hh.symm, ih hnd.2⟩

theorem forest_head {g : Edge} {G : List Edge}
    (hF : Forest (g :: G)) : ¬ Conn G (eu g) (ev g) := by
  have h := hF g List.mem_cons_self
  rwa [List.erase_cons_head] at h

theorem forest_tail {g : Edge} {G : List Edge}
    (hF : Forest (g :: G)) : Forest G := by
  intro h hh
  have hne : h ≠ g := by
    intro rfl
    exact forest_head hF (conn_edge hh)
  have hcon := hF h (List.mem_cons_of_mem _ hh)
  rw [erase_cons_of_ne hne] at hcon
  intro hconn
  exact hcon (conn_mono (fun x hx => List.mem_cons_of_mem _ hx) hconn)

theorem forest_nodup {H : List Edge} : Forest H → H.Nodup := by
  induction H with
  | nil => intro _; exact List.nodup_nil
  | cons g G ih =>
      intro hF
      rw [List.nodup_cons]
      refine ⟨?_, ih (forest_tail hF)⟩
      intro hg
      exact forest_head hF (conn_edge hg)

theorem forest_erase {H : List Edge} (hF : Forest H) (f : Edge) :
    Forest (H.erase f) := by
  intro h hh hconn
  apply hF h (List.mem_of_mem_erase hh)
  apply conn_mono _ hconn
  intro x hx
  have hxH : x ∈ H :=
    List.mem_of_mem_erase (List.mem_of_mem_erase hx)
  have hxh : x ≠ h := by
    intro hxheq
    subst hxheq
    exact nodup_not_mem_erase
      ((forest_nodup hF).erase f) x hx
  exact (List.mem_erase_of_ne hxh).mpr hxH

theorem forest_cons_of_not_conn {e : Edge} {G : List Edge}
    (hF : Forest G) (hconn : ¬ Conn G (eu e) (ev e)) :
    Forest (e :: G) := by
  intro h hh
  cases hh with
  | head => rwa [List.erase_cons_head]
  | tail _ hh =>
      have hne : h ≠ e := by
        intro rfl; exact hconn (conn_edge hh)
      rw [erase_cons_of_ne hne]
      intro hcon
      cases conn_cons_cases hcon with
      | inl hcon => exact hF h hh hcon
      | inr hcon =>
          cases hcon with
          | inl hcon =>
              apply hconn
              have h1 : Conn G (eu e) (eu h) :=
                conn_symm (conn_mono
                  (fun x hx => List.mem_of_mem_erase hx) hcon.1)
              have h2 : Conn G (ev h) (ev e) :=
                conn_symm (conn_mono
                  (fun x hx => List.mem_of_mem_erase hx) hcon.2)
              exact conn_trans (conn_trans h1 (conn_edge hh)) h2
          | inr hcon =>
              apply hconn
              have h1 : Conn G (eu e) (ev h) :=
                conn_mono
                  (fun x hx => List.mem_of_mem_erase hx) hcon.2
              have h2 : Conn G (eu h) (ev e) :=
                conn_mono
                  (fun x hx => List.mem_of_mem_erase hx) hcon.1
              exact conn_trans
                (conn_trans h1 (conn_edge_symm hh)) h2


theorem conn_of_mem_orient {G : List Edge} {e : Edge} {b c : Nat}
    (he : e ∈ G)
    (hor : (eu e = b ∧ ev e = c) ∨ (eu e = c ∧ ev e = b)) :
    Conn G b c := by
  cases hor with
  | inl hor => rw [← hor.1, ← hor.2]; exact conn_edge he
  | inr hor => rw [← hor.2, ← hor.1]; exact conn_edge_symm he

theorem conn_erase_erase_mono {H : List Edge} {e f : Edge}
    {a b : Nat} (h : Conn ((H.erase e).erase f) a b) :
    Conn (H.erase f) a b := by
  rw [List.erase_comm] at h
  exact conn_mono (fun x hx => List.mem_of_mem_erase hx) h

/-- First crossing edge: on any walk from inside `S` to
    outside, some edge crosses the cut, and the walk splits
    at that edge with both halves avoiding it. -/
theorem first_crossing_aux {S : Nat → Prop} :
    ∀ m (H : List Edge), H.length ≤ m → ∀ k u v,
      ConnN H u v k → S u → ¬ S v →
      ∃ f ∈ H,
        (S (eu f) ∧ ¬ S (ev f) ∧ Conn (H.erase f) u (eu f) ∧
          Conn (H.erase f) (ev f) v) ∨
        (S (ev f) ∧ ¬ S (eu f) ∧ Conn (H.erase f) u (ev f) ∧
          Conn (H.erase f) (eu f) v) := by
  intro m
  induction m with
  | zero =>
      intro H hlen k u v hconn hu hv
      cases H with
      | nil =>
          have huv : u = v := by
            induction hconn with
            | refl => rfl
            | step _ _ _ he _ _ => simp at he
          subst huv; exact absurd hu hv
      | cons g G => simp at hlen
  | succ m ih_m =>
      intro H hlen k
      induction k with
      | zero =>
          intro u v hconn hu hv
          cases hconn with
          | refl => exact absurd hu hv
      | succ k ih_k =>
          intro u v hconn hu hv
          cases hconn with
          | step b e hpath hf hor =>
              by_cases hSb : S b
              · -- last edge crosses, or recurse on H.erase e
                have hconn_ub : Conn H u b := ⟨k, hpath⟩
                have choose_e : Conn (H.erase e) u b →
                    ∃ f ∈ H,
                      (S (eu f) ∧ ¬ S (ev f) ∧
                        Conn (H.erase f) u (eu f) ∧
                        Conn (H.erase f) (ev f) v) ∨
                      (S (ev f) ∧ ¬ S (eu f) ∧
                        Conn (H.erase f) u (ev f) ∧
                        Conn (H.erase f) (eu f) v) := by
                  intro hdecomp
                  refine ⟨e, hf, ?_⟩
                  cases hor with
                  | inl hor =>
                      refine Or.inl ⟨?_, ?_, ?_, ?_⟩
                      · rw [hor.1]; exact hSb
                      · rw [hor.2]; exact hv
                      · rw [hor.1]; exact hdecomp
                      · rw [hor.2]; exact conn_refl _ _
                  | inr hor =>
                      refine Or.inr ⟨?_, ?_, ?_, ?_⟩
                      · rw [hor.2]; exact hSb
                      · rw [hor.1]; exact hv
                      · rw [hor.2]; exact hdecomp
                      · rw [hor.1]; exact conn_refl _ _
                cases conn_erase_cases hf hconn_ub with
                | inl hdecomp => exact choose_e hdecomp
                | inr hdecomp =>
                    -- either u..b avoids e after all, or u..v
                    -- avoids e and we recurse on the shorter list
                    have huv_erase : Conn (H.erase e) u b ∨
                        Conn (H.erase e) u v := by
                      cases hor with
                      | inl hor =>
                          cases hdecomp with
                          | inl hdecomp =>
                              refine Or.inl ?_
                              rw [← hor.1]; exact hdecomp.1
                          | inr hdecomp =>
                              refine Or.inr ?_
                              rw [← hor.2]; exact hdecomp.1
                      | inr hor =>
                          cases hdecomp with
                          | inl hdecomp =>
                              refine Or.inr ?_
                              rw [← hor.1]; exact hdecomp.1
                          | inr hdecomp =>
                              refine Or.inl ?_
                              rw [← hor.2]; exact hdecomp.1
                    cases huv_erase with
                    | inl hdecomp => exact choose_e hdecomp
                    | inr huv =>
                        obtain ⟨k', hk'⟩ := huv
                        have hlen' : (H.erase e).length ≤ m := by
                          have h1 := List.length_erase_of_mem hf
                          omega
                        obtain ⟨f, hfH, horient⟩ :=
                          ih_m (H.erase e) hlen' k' u v hk' hu hv
                        refine ⟨f, List.mem_of_mem_erase hfH, ?_⟩
                        cases horient with
                        | inl horient =>
                            exact Or.inl ⟨horient.1, horient.2.1,
                              conn_erase_erase_mono horient.2.2.1,
                              conn_erase_erase_mono horient.2.2.2⟩
                        | inr horient =>
                            exact Or.inr ⟨horient.1, horient.2.1,
                              conn_erase_erase_mono horient.2.2.1,
                              conn_erase_erase_mono horient.2.2.2⟩
              · -- crossing already happens on the prefix walk
                obtain ⟨f, hfH, horient⟩ :=
                  ih_k u b hpath hu hSb
                refine ⟨f, hfH, ?_⟩
                have hedge : Conn (H.erase f) b v := by
                  by_cases hef : e = f
                  · subst hef
                    exfalso
                    cases horient with
                    | inl horient =>
                        cases hor with
                        | inl hor =>
                            rw [hor.1] at horient
                            exact hSb horient.1
                        | inr hor =>
                            rw [hor.1] at horient
                            exact hv horient.1
                    | inr horient =>
                        cases hor with
                        | inl hor =>
                            rw [hor.2] at horient
                            exact hv horient.1
                        | inr hor =>
                            rw [hor.2] at horient
                            exact hSb horient.1
                  · exact conn_of_mem_orient
                      ((List.mem_erase_of_ne hef).mpr hf) hor
                cases horient with
                | inl horient =>
                    exact Or.inl ⟨horient.1, horient.2.1,
                      horient.2.2.1,
                      conn_trans horient.2.2.2 hedge⟩
                | inr horient =>
                    exact Or.inr ⟨horient.1, horient.2.1,
                      horient.2.2.1,
                      conn_trans horient.2.2.2 hedge⟩

theorem first_crossing {S : Nat → Prop} {H : List Edge}
    {u v : Nat} (hconn : Conn H u v) (hu : S u) (hv : ¬ S v) :
    ∃ f ∈ H,
      (S (eu f) ∧ ¬ S (ev f) ∧ Conn (H.erase f) u (eu f) ∧
        Conn (H.erase f) (ev f) v) ∨
      (S (ev f) ∧ ¬ S (eu f) ∧ Conn (H.erase f) u (ev f) ∧
        Conn (H.erase f) (eu f) v) := by
  obtain ⟨k, hk⟩ := hconn
  exact first_crossing_aux H.length H (Nat.le_refl _) k u v hk hu hv

/-- Exchange: replacing a forest edge `f` on the
    `eu e`--`ev e` path (split decomposition given, with
    `a, b` the endpoints of `f` in path order) by the new
    edge `e` keeps a forest with the same connectivity. -/
theorem exchange_of_decomp {H : List Edge} (hF : Forest H)
    {f e : Edge} {a b : Nat} (hf : f ∈ H)
    (hab : (a = eu f ∧ b = ev f) ∨ (a = ev f ∧ b = eu f))
    (h1 : Conn (H.erase f) (eu e) a)
    (h2 : Conn (H.erase f) b (ev e)) :
    Forest (e :: H.erase f) ∧
      ∀ x y, Conn H x y → Conn (e :: H.erase f) x y := by
  have hnd : H.Nodup := forest_nodup hF
  have hnot : ¬ Conn (H.erase f) a b := by
    intro hcon
    apply hF f hf
    cases hab with
    | inl hab => rw [← hab.1, ← hab.2]; exact hcon
    | inr hab => rw [← hab.2, ← hab.1]; exact conn_symm hcon
  constructor
  · intro h hh
    cases hh with
    | head =>
        rw [List.erase_cons_head]
        intro hcon
        apply hnot
        exact conn_trans
          (conn_trans (conn_symm h1) hcon) (conn_symm h2)
    | tail _ hh =>
        have hne : h ≠ e := by
          intro hhee
          subst hhee
          apply hnot
          exact conn_trans
            (conn_trans (conn_symm h1) (conn_edge hh))
            (conn_symm h2)
        rw [erase_cons_of_ne hne]
        intro hcon
        cases conn_cons_cases hcon with
        | inl hcon =>
            exact hF h (List.mem_of_mem_erase hh)
              (conn_mono
                (fun x hx => by
                  have hxH : x ∈ H := List.mem_of_mem_erase
                    (List.mem_of_mem_erase hx)
                  have hxh : x ≠ h := by
                    intro hxheq
                    subst hxheq
                    exact nodup_not_mem_erase
                      (hnd.erase f) x hx
                  exact (List.mem_erase_of_ne hxh).mpr hxH)
                hcon)
        | inr hcon =>
            apply hnot
            have hmono : ∀ {p q : Nat},
                Conn ((H.erase f).erase h) p q →
                Conn (H.erase f) p q :=
              fun hc => conn_mono
                (fun x hx => List.mem_of_mem_erase hx) hc
            have hedge : Conn (H.erase f) (eu h) (ev h) :=
              conn_edge hh
            cases hcon with
            | inl hcon =>
                have ha : Conn (H.erase f) a (eu h) :=
                  conn_trans (conn_symm h1)
                    (conn_symm (hmono hcon.1))
                have hb : Conn (H.erase f) (ev h) b :=
                  conn_trans (conn_symm (hmono hcon.2))
                    (conn_symm h2)
                exact conn_trans (conn_trans ha hedge) hb
            | inr hcon =>
                have ha : Conn (H.erase f) a (ev h) :=
                  conn_trans (conn_symm h1) (hmono hcon.2)
                have hb : Conn (H.erase f) (eu h) b :=
                  conn_trans (hmono hcon.1) (conn_symm h2)
                exact conn_trans
                  (conn_trans ha (conn_edge_symm hh)) hb
  · intro x y hxy
    have hreroute : Conn (H.erase f) x (eu e) →
        Conn (H.erase f) (ev e) y →
        Conn (e :: H.erase f) x y := by
      intro hx hy
      exact conn_trans
        (conn_trans
          (conn_mono (fun z hz => List.mem_cons_of_mem _ hz) hx)
          (conn_edge List.mem_cons_self))
        (conn_mono (fun z hz => List.mem_cons_of_mem _ hz) hy)
    have hreroute' : Conn (H.erase f) x (ev e) →
        Conn (H.erase f) (eu e) y →
        Conn (e :: H.erase f) x y := by
      intro hx hy
      exact conn_trans
        (conn_trans
          (conn_mono (fun z hz => List.mem_cons_of_mem _ hz) hx)
          (conn_edge_symm List.mem_cons_self))
        (conn_mono (fun z hz => List.mem_cons_of_mem _ hz) hy)
    cases conn_erase_cases hf hxy with
    | inl hxy =>
        exact conn_mono (fun z hz => List.mem_cons_of_mem _ hz) hxy
    | inr hxy =>
        cases hab with
        | inl hab =>
            cases hxy with
            | inl hxy =>
                apply hreroute
                · exact conn_trans hxy.1
                    (by rw [hab.1] at h1; exact conn_symm h1)
                · exact conn_trans
                    (by rw [hab.2] at h2; exact conn_symm h2)
                    hxy.2
            | inr hxy =>
                apply hreroute'
                · exact conn_trans hxy.1
                    (by rw [hab.2] at h2; exact h2)
                · exact conn_trans
                    (by rw [hab.1] at h1; exact h1)
                    hxy.2
        | inr hab =>
            cases hxy with
            | inl hxy =>
                apply hreroute'
                · exact conn_trans hxy.1
                    (by rw [hab.2] at h2; exact h2)
                · exact conn_trans
                    (by rw [hab.1] at h1; exact h1)
                    hxy.2
            | inr hxy =>
                apply hreroute
                · exact conn_trans hxy.1
                    (by rw [hab.1] at h1; exact conn_symm h1)
                · exact conn_trans
                    (by rw [hab.2] at h2; exact conn_symm h2)
                    hxy.2

/-- Cut exchange: in a forest `H` connecting `eu e` to
    `ev e` across the cut `S`, some crossing edge can be
    exchanged for `e` preserving forest and connectivity. -/
theorem exchange_crossing {H : List Edge} (hF : Forest H)
    {S : Nat → Prop} {e : Edge}
    (hconn : Conn H (eu e) (ev e))
    (hu : S (eu e)) (hv : ¬ S (ev e)) :
    ∃ f ∈ H,
      ((S (eu f) ∧ ¬ S (ev f)) ∨ (S (ev f) ∧ ¬ S (eu f))) ∧
      Forest (e :: H.erase f) ∧
      ∀ x y, Conn H x y → Conn (e :: H.erase f) x y := by
  obtain ⟨f, hfH, horient⟩ := first_crossing hconn hu hv
  refine ⟨f, hfH, ?_⟩
  cases horient with
  | inl horient =>
      exact ⟨Or.inl ⟨horient.1, horient.2.1⟩,
        exchange_of_decomp hF hfH (Or.inl ⟨rfl, rfl⟩)
          horient.2.2.1 horient.2.2.2⟩
  | inr horient =>
      exact ⟨Or.inr ⟨horient.1, horient.2.1⟩,
        exchange_of_decomp hF hfH (Or.inr ⟨rfl, rfl⟩)
          horient.2.2.1 horient.2.2.2⟩

/-- Nondecreasing weight order (the surface sort also
    breaks ties by endpoints; only the weight order is
    used by the proofs). -/
inductive Sorted : List Edge → Prop where
  | nil : Sorted []
  | cons {e : Edge} {L : List Edge} :
      (∀ f ∈ L, ew e ≤ ew f) → Sorted L → Sorted (e :: L)

def weight : List Edge → Int
  | [] => 0
  | e :: L => ew e + weight L

theorem weight_erase_of_mem {F : List Edge} {f : Edge}
    (hf : f ∈ F) : weight F = ew f + weight (F.erase f) := by
  induction F with
  | nil => simp at hf
  | cons g G ih =>
      by_cases h : g = f
      · subst h
        rw [List.erase_cons_head]
        rfl
      · have hfG : f ∈ G := by
          cases hf with
          | head => exact absurd rfl h
          | tail _ hf => exact hf
        rw [erase_cons_of_ne (fun hh => h hh.symm)]
        have := ih hfG
        simp only [weight]
        omega

theorem sorted_filter (p : Edge → Bool) {L : List Edge} :
    Sorted L → Sorted (L.filter p) := by
  induction L with
  | nil => intro _; exact Sorted.nil
  | cons e L ih =>
      intro hs
      cases hs with
      | cons hw hs =>
          by_cases hp : p e = true
          · rw [List.filter_cons_of_pos hp]
            refine Sorted.cons ?_ (ih hs)
            intro f hf
            exact hw f (List.mem_filter.mp hf).1
          · rw [List.filter_cons_of_neg hp]
            exact ih hs

/-- Kruskal fold over the sorted edge list: accept an edge
    exactly when its endpoints lie in different components
    of the accepted edges so far (the union-find partition
    of the surface, abstracted to connectivity of the
    accepted list; accepted edges accumulate in reverse
    processing order, which the linkage oracle pins to the
    surface order).  Self-loops are rejected automatically
    since `Conn A a a` always holds. -/
noncomputable def kruskalFrom (A : List Edge) :
    List Edge → List Edge
  | [] => A
  | e :: L =>
      if Conn A (eu e) (ev e) then kruskalFrom A L
      else kruskalFrom (e :: A) L

noncomputable def kruskal (L : List Edge) : List Edge :=
  kruskalFrom [] L

theorem kruskalFrom_cons (A : List Edge) (e : Edge)
    (L : List Edge) :
    kruskalFrom A (e :: L) =
      if Conn A (eu e) (ev e) then kruskalFrom A L
      else kruskalFrom (e :: A) L := rfl

theorem kruskalFrom_subset {A L : List Edge} :
    ∀ e ∈ kruskalFrom A L, e ∈ A ++ L := by
  induction L generalizing A with
  | nil => intro e he; simpa [kruskalFrom] using he
  | cons f L ih =>
      intro e he
      rw [kruskalFrom_cons] at he
      by_cases hconn : Conn A (eu f) (ev f)
      · rw [ite_eq_left hconn] at he
        have := ih e he
        rw [List.mem_append] at this ⊢
        cases this with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (List.mem_cons_of_mem _ h)
      · rw [ite_eq_right hconn] at he
        have := ih e he
        rw [List.mem_append] at this ⊢
        cases this with
        | inl h =>
            cases h with
            | head => exact Or.inr List.mem_cons_self
            | tail _ h => exact Or.inl h
        | inr h => exact Or.inr (List.mem_cons_of_mem _ h)

theorem kruskal_subset {L : List Edge} :
    ∀ e ∈ kruskal L, e ∈ L := by
  intro e he
  have := kruskalFrom_subset e he
  simpa using this

theorem kruskalFrom_conn {A L : List Edge} {a b : Nat} :
    Conn (kruskalFrom A L) a b ↔ Conn (A ++ L) a b := by
  induction L generalizing A with
  | nil => simp [kruskalFrom]
  | cons f L ih =>
      rw [kruskalFrom_cons]
      by_cases hconn : Conn A (eu f) (ev f)
      · rw [ite_eq_left hconn, ih]
        constructor
        · intro h
          apply conn_mono _ h
          intro x hx
          rw [List.mem_append] at hx ⊢
          cases hx with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (List.mem_cons_of_mem _ h)
        · intro h
          have h' : Conn (f :: (A ++ L)) a b := by
            apply conn_mono _ h
            intro x hx
            rw [List.mem_append] at hx
            cases hx with
            | inl h =>
                exact List.mem_cons_of_mem _
                  (List.mem_append_left _ h)
            | inr h =>
                cases h with
                | head => exact List.mem_cons_self
                | tail _ h =>
                    exact List.mem_cons_of_mem _
                      (List.mem_append_right _ h)
          apply conn_redundant _ h'
          apply conn_mono _ hconn
          intro x hx
          exact List.mem_append_left _ hx
      · rw [ite_eq_right hconn, ih]
        apply conn_eq_of_mem_eq
        intro x
        simp only [List.mem_append, List.mem_cons]
        exact or_assoc.trans or_left_comm

theorem kruskal_spanning {L : List Edge} {a b : Nat} :
    Conn (kruskal L) a b ↔ Conn L a b := by
  have h := kruskalFrom_conn (A := []) (L := L) (a := a) (b := b)
  simpa [kruskal] using h

theorem kruskalFrom_forest {A L : List Edge} :
    Forest A → Forest (kruskalFrom A L) := by
  induction L generalizing A with
  | nil => intro hF; simpa [kruskalFrom] using hF
  | cons f L ih =>
      intro hF
      rw [kruskalFrom_cons]
      by_cases hconn : Conn A (eu f) (ev f)
      · rw [ite_eq_left hconn]; exact ih hF
      · rw [ite_eq_right hconn]
        exact ih (forest_cons_of_not_conn hF hconn)

theorem kruskal_forest {L : List Edge} : Forest (kruskal L) :=
  kruskalFrom_forest (by intro e he; simp at he)

theorem kruskalFrom_self_loop {A L : List Edge} {e : Edge}
    (h : eu e = ev e) :
    kruskalFrom A (e :: L) = kruskalFrom A L := by
  rw [kruskalFrom_cons, ite_eq_left]
  rw [h]; exact conn_refl _ _

/-- Greedy optimality, relative form: against any spanning
    forest `F` of the remaining edges over the accepted
    forest `A`, Kruskal's completion is no heavier and has
    exactly the same number of edges. -/
theorem kruskalFrom_optimal {A L F : List Edge} :
    Sorted L → Forest (A ++ F) → (∀ e ∈ F, e ∈ L) →
    (∀ x y, Conn (A ++ L) x y → Conn (A ++ F) x y) →
    weight (kruskalFrom A L) ≤ weight A + weight F ∧
      (kruskalFrom A L).length = A.length + F.length := by
  induction L generalizing A F with
  | nil =>
      intro _ _ hFsub _
      cases F with
      | nil => simp [kruskalFrom, weight]
      | cons g G =>
          have := hFsub g List.mem_cons_self
          simp at this
  | cons e L ih =>
      intro hsorted hforest hFsub hspan
      cases hsorted with
      | cons hw hsorted =>
          by_cases hconn : Conn A (eu e) (ev e)
          · -- e rejected: it lies on a cycle over A, so no
            -- spanning forest over A contains it
            have heF : e ∉ F := by
              intro heF
              have hnd : (A ++ F).Nodup := forest_nodup hforest
              have heA : e ∉ A := by
                intro heA
                exact (List.nodup_append.mp hnd).2.2 e heA e heF rfl
              have hnot := hforest e (List.mem_append_right _ heF)
              apply hnot
              apply conn_mono _ hconn
              intro x hx
              have hxne : x ≠ e := by
                intro rfl; exact heA hx
              exact (List.mem_erase_of_ne hxne).mpr
                (List.mem_append_left _ hx)
            have hFsub' : ∀ x ∈ F, x ∈ L := by
              intro x hx
              have hxL := hFsub x hx
              cases hxL with
              | head => exact absurd hx heF
              | tail _ hxL => exact hxL
            have hspan' : ∀ x y, Conn (A ++ L) x y →
                Conn (A ++ F) x y := by
              intro x y hxy
              apply hspan
              apply conn_mono _ hxy
              intro z hz
              rw [List.mem_append] at hz ⊢
              cases hz with
              | inl h => exact Or.inl h
              | inr h => exact Or.inr (List.mem_cons_of_mem _ h)
            rw [kruskalFrom_cons, ite_eq_left hconn]
            exact ih hsorted hforest hFsub' hspan'
          · -- e accepted: exchange it into F across the cut
            -- of e's A-component
            have hconnAF : Conn (A ++ F) (eu e) (ev e) := by
              apply hspan
              exact conn_edge (List.mem_append_right _
                List.mem_cons_self)
            obtain ⟨f, hfAF, hcross, hforest', hspan_ex⟩ :=
              exchange_crossing hforest hconnAF
                (conn_refl A (eu e)) hconn
            have hfA : f ∉ A := by
              intro hfA
              cases hcross with
              | inl hcross =>
                  exact hcross.2
                    (conn_trans hcross.1 (conn_edge hfA))
              | inr hcross =>
                  exact hcross.2
                    (conn_trans hcross.1 (conn_edge_symm hfA))
            have hfF : f ∈ F := by
              rw [List.mem_append] at hfAF
              cases hfAF with
              | inl h => exact absurd h hfA
              | inr h => exact h
            have herase : (A ++ F).erase f = A ++ F.erase f := by
              rw [List.erase_append, ite_eq_right hfA]
            rw [herase] at hforest' hspan_ex
            have hFsub' : ∀ x ∈ F.erase f, x ∈ L := by
              intro x hx
              have hxF : x ∈ F := List.mem_of_mem_erase hx
              have hxL := hFsub x hxF
              cases hxL with
              | head =>
                  -- x = e would duplicate e in (e :: A) ++
                  -- F.erase f, contradicting its forest nodup
                  exfalso
                  have hnd := forest_nodup hforest'
                  exact (List.nodup_append.mp hnd).2.2 e
                    List.mem_cons_self e hx rfl
              | tail _ hxL => exact hxL
            have hspan' : ∀ x y, Conn ((e :: A) ++ L) x y →
                Conn ((e :: A) ++ F.erase f) x y := by
              intro x y hxy
              apply hspan_ex
              apply hspan
              apply conn_mono _ hxy
              intro z hz
              rw [List.mem_append] at hz ⊢
              cases hz with
              | inl h =>
                  cases h with
                  | head =>
                      exact Or.inr List.mem_cons_self
                  | tail _ h => exact Or.inl h
              | inr h => exact Or.inr (List.mem_cons_of_mem _ h)
            obtain ⟨hwI, hlI⟩ :=
              ih hsorted hforest' hFsub' hspan'
            have hwF : weight F = ew f + weight (F.erase f) :=
              weight_erase_of_mem hfF
            have hwe : ew e ≤ ew f := by
              have hfL := hFsub f hfF
              cases hfL with
              | head => exact Int.le_refl _
              | tail _ hfL => exact hw f hfL
            have hlF : (F.erase f).length = F.length - 1 :=
              List.length_erase_of_mem hfF
            have hfpos : 0 < F.length :=
              List.length_pos_of_mem hfF
            rw [kruskalFrom_cons, ite_eq_right hconn]
            constructor
            · simp only [weight] at hwI
              omega
            · simp only [List.length_cons] at hlI
              omega

/-- Kruskal minimality: the accepted edges are a minimum
    spanning forest -- no heavier than any spanning forest
    of the same edge list, with the same edge count. -/
theorem kruskal_minimal {L F : List Edge} (hsorted : Sorted L)
    (hforest : Forest F) (hFsub : ∀ e ∈ F, e ∈ L)
    (hspan : ∀ x y, Conn L x y → Conn F x y) :
    weight (kruskal L) ≤ weight F ∧
      (kruskal L).length = F.length := by
  have h := kruskalFrom_optimal (A := []) hsorted
    (by simpa using hforest) hFsub (by simpa using hspan)
  simpa [kruskal, weight] using h

/-- Edges of `L` inside the connected component of `s`. -/
noncomputable def componentEdges (L : List Edge) (s : Nat) :
    List Edge :=
  L.filter (fun e => decide (Conn L s (eu e)))

theorem mem_componentEdges {L : List Edge} {s : Nat} {e : Edge} :
    e ∈ componentEdges L s ↔ e ∈ L ∧ Conn L s (eu e) := by
  simp [componentEdges, List.mem_filter]

/-- Prim specification: a spanning tree of `s`'s component
    (forest, edges from `L` inside the component, reaching
    every node `s` reaches).  The surface frontier-heap
    process is modelled in `AlgoPrim` below and proved to
    meet this specification; the linkage oracle pins the
    exact surface order to it. -/
def PrimSpec (L : List Edge) (s : Nat) (P : List Edge) : Prop :=
  Forest P ∧ (∀ e ∈ P, e ∈ L) ∧
    (∀ x, Conn L s x → Conn P s x) ∧
    ∀ e ∈ P, Conn L s (eu e)

theorem conn_componentEdges {L : List Edge} {s x y : Nat}
    (h : Conn (componentEdges L s) x y) :
    x = y ∨ (Conn L s x ∧ Conn L s y) := by
  obtain ⟨k, hk⟩ := h
  induction hk with
  | refl => exact Or.inl rfl
  | step b e _ he hor ih =>
      have hecomp := mem_componentEdges.mp he
      have hsb : Conn L s b := by
        cases hor with
        | inl hor => rw [← hor.1]; exact hecomp.2
        | inr hor =>
            rw [← hor.2]
            exact conn_trans hecomp.2 (conn_edge hecomp.1)
      refine Or.inr ⟨?_, ?_⟩
      · cases ih with
        | inl ih => rw [ih]; exact hsb
        | inr ih => exact ih.1
      · cases hor with
        | inl hor =>
            rw [← hor.2]
            exact conn_trans hecomp.2 (conn_edge hecomp.1)
        | inr hor => rw [← hor.1]; exact hecomp.2

theorem conn_componentEdges_of_conn {L : List Edge} {s x : Nat}
    (h : Conn L s x) : Conn (componentEdges L s) s x := by
  obtain ⟨k, hk⟩ := h
  induction hk with
  | refl => exact conn_refl _ _
  | step b e _ he hor ih =>
      have hsb : Conn L s b :=
        conn_mono (fun z hz => (mem_componentEdges.mp hz).1) ih
      have hecomp : e ∈ componentEdges L s := by
        rw [mem_componentEdges]
        refine ⟨he, ?_⟩
        cases hor with
        | inl hor => rw [hor.1]; exact hsb
        | inr hor =>
            rw [hor.1]
            exact conn_trans hsb (conn_of_mem_orient he (Or.inr hor))
      exact conn_trans ih (conn_of_mem_orient hecomp hor)

/-- The Kruskal forest of `s`'s component is a Prim-spec
    tree, and no Prim-spec tree is lighter (or has a
    different edge count): the Prim optimum equals the
    Kruskal optimum on the component. -/
theorem prim_spec_optimal {L P : List Edge} {s : Nat}
    (hsorted : Sorted L) (hP : PrimSpec L s P) :
    weight (kruskal (componentEdges L s)) ≤ weight P ∧
      (kruskal (componentEdges L s)).length = P.length := by
  apply kruskal_minimal (sorted_filter _ hsorted) hP.1
  · intro e he
    show e ∈ componentEdges L s
    rw [mem_componentEdges]
    exact ⟨hP.2.1 e he, hP.2.2.2 e he⟩
  · intro x y hxy
    cases conn_componentEdges hxy with
    | inl hxy => rw [hxy]; exact conn_refl _ _
    | inr hxy =>
        exact conn_trans (conn_symm (hP.2.2.1 x hxy.1))
          (hP.2.2.1 y hxy.2)

theorem kruskal_componentEdges_primSpec {L : List Edge}
    {s : Nat} :
    PrimSpec L s (kruskal (componentEdges L s)) := by
  refine ⟨kruskal_forest, ?_, ?_, ?_⟩
  · intro e he
    exact (mem_componentEdges.mp (kruskal_subset e he)).1
  · intro x hx
    rw [kruskal_spanning]
    exact conn_componentEdges_of_conn hx
  · intro e he
    exact (mem_componentEdges.mp (kruskal_subset e he)).2

end AlgoMST

/- ── Algo stdlib model: Prim frontier process ────────────────

   The `AlgoMST` section above proved the Prim specification
   and that its optimum equals the Kruskal optimum, with the
   frontier-heap process itself unmodelled.  This section
   models that process.  Correspondence with `graph_prim` in
   library/algo/algo.xh: the surface grows one tree from
   `start` over weighted adjacency (both directions added for
   undirected), keeping a parallel-array binary heap of
   frontier edges keyed by `(weight, from, to)`, popping the
   cheapest, skipping stale entries whose target is already
   visited, and pushing the new node's outgoing edges.  The
   model flattens the adjacency to the undirected edge list
   `L` (each surface adjacency pair `(u, v, w)` / `(v, u, w)`
   one undirected edge; parallel edges stay parallel) and
   abstracts the heap to its extract-min contract: each step
   takes a cheapest edge crossing the cut between the visited
   set `V` and its complement (`minEdge` of `crossingEdges`).
   The binary-heap array layout that realises extract-min on
   the surface is the `AlgoHeapArr` invariant proved earlier;
   the exact `(weight, from, to)` tie discipline and the
   stale-entry skipping are pinned by
   tests/formal/check_algo_linkage.py against the surface.
   Self-loops never cross a cut, so they are never taken, as
   on the surface (a self-loop's target is visited when
   pushed, or the push is skipped).  The named panics
   (out-of-range start or neighbour) are validity hypotheses,
   not modelled.

   Proved for every edge list and start node: the process
   invariant (`PrimInv`) -- visited nodes are exactly a
   connected set containing `start`, accepted edges form a
   forest inside it spanning it, and some optimum Prim-spec
   tree extends the accepted edges -- is preserved by every
   cheapest-crossing step (`primInv_step`, via the cut
   exchange `exchange_crossing`: the exchanged-out edge
   crosses the same cut, so it is no cheaper than the edge
   taken), the process stops with no crossing edge within
   `L.length + 1` steps, and the result is a Prim-spec tree
   of minimum weight and the common edge count
   (`prim_process_optimal`).  Sources: Prim, "Shortest
   connection networks and some generalizations", Bell
   System Technical Journal 36(6), 1957 (the fragment /
   nearest-neighbour construction principle); Williams,
   "Algorithm 232: Heapsort", Communications of the ACM
   7(6), 1964 (the binary heap as priority queue).  The
   model and proofs are this project's own. -/

namespace AlgoPrim

open AlgoMST

/-- Key-sortedness in the merge-sort model's pairwise form
    is the MST section's inductive `Sorted`. -/
theorem sorted_of_pairwise {L : List Edge}
    (h : AlgoSortedBy ew L) : Sorted L := by
  induction L with
  | nil => exact Sorted.nil
  | cons e L ih =>
      rw [AlgoSortedBy, List.pairwise_cons] at h
      exact Sorted.cons h.1 (ih h.2)

/-- `PrimSpec` depends only on edge membership, so it
    transfers across a permutation of the edge list. -/
theorem primSpec_transfer {L L' : List Edge} {s : Nat}
    {P : List Edge} (hmem : ∀ e, e ∈ L ↔ e ∈ L')
    (hP : PrimSpec L s P) : PrimSpec L' s P := by
  refine ⟨hP.1, fun e he => (hmem e).mp (hP.2.1 e he), ?_, ?_⟩
  · intro x hx
    exact hP.2.2.1 x ((conn_eq_of_mem_eq hmem).mpr hx)
  · intro e he
    exact (conn_eq_of_mem_eq hmem).mp (hP.2.2.2 e he)

/-- An optimum Prim-spec tree always exists: Kruskal on a
    weight-sorted permutation of the edge list (the merge
    sort model supplies the permutation). -/
theorem exists_optimal_primSpec (L : List Edge) (s : Nat) :
    ∃ P, PrimSpec L s P ∧
      ∀ Q, PrimSpec L s Q →
        weight P ≤ weight Q ∧ P.length = Q.length := by
  obtain ⟨hsorted, hperm, -⟩ := algoMsortBy_spec ew L
  refine ⟨kruskal (componentEdges (algoMsortBy ew L) s), ?_, ?_⟩
  · exact primSpec_transfer
      (fun e => hperm.mem_iff)
      kruskal_componentEdges_primSpec
  · intro Q hQ
    exact prim_spec_optimal (sorted_of_pairwise hsorted)
      (primSpec_transfer (fun e => hperm.mem_iff.symm) hQ)

/-- An edge crosses the cut of the visited set `V` when
    exactly one endpoint is visited. -/
def Crossing (V : List Nat) (e : Edge) : Prop :=
  (eu e ∈ V ∧ ev e ∉ V) ∨ (ev e ∈ V ∧ eu e ∉ V)

instance (V : List Nat) (e : Edge) : Decidable (Crossing V e) := by
  unfold Crossing; infer_instance

/-- The frontier: every edge of `L` crossing the cut.  The
    surface heap holds a sub-multiset of these (edges pushed
    when their tail was visited, stale ones skipped); the
    extract-min contract only needs the cheapest crossing
    edge, which is in the heap whenever one exists. -/
def crossingEdges (L : List Edge) (V : List Nat) : List Edge :=
  L.filter (fun e => decide (Crossing V e))

theorem mem_crossingEdges {L : List Edge} {V : List Nat}
    {e : Edge} :
    e ∈ crossingEdges L V ↔ e ∈ L ∧ Crossing V e := by
  simp [crossingEdges, List.mem_filter]

/-- Extract-min over a list of edges, by weight: the
    abstract priority-queue contract of the surface heap. -/
def minEdge : List Edge → Option Edge
  | [] => none
  | e :: es =>
      match minEdge es with
      | none => some e
      | some f => if ew e ≤ ew f then some e else some f

theorem minEdge_mem : ∀ {es : List Edge} {e : Edge},
    minEdge es = some e → e ∈ es := by
  intro es
  induction es with
  | nil => intro e h; simp [minEdge] at h
  | cons f es ih =>
      intro e h
      simp only [minEdge] at h
      cases hm : minEdge es with
      | none =>
          rw [hm] at h
          dsimp only at h
          injection h with h
          rw [← h]; exact List.mem_cons_self
      | some g =>
          rw [hm] at h
          dsimp only at h
          by_cases hle : ew f ≤ ew g
          · rw [ite_eq_left hle] at h
            injection h with h
            rw [← h]; exact List.mem_cons_self
          · rw [ite_eq_right hle] at h
            injection h with h
            rw [← h]
            exact List.mem_cons_of_mem _ (ih hm)

theorem minEdge_none_iff {es : List Edge} :
    minEdge es = none ↔ es = [] := by
  cases es with
  | nil => simp [minEdge]
  | cons e es =>
      simp only [minEdge]
      cases hm : minEdge es with
      | none => simp
      | some f =>
          by_cases hle : ew e ≤ ew f <;> simp [hle]

theorem minEdge_le : ∀ {es : List Edge} {e : Edge},
    minEdge es = some e → ∀ f ∈ es, ew e ≤ ew f := by
  intro es
  induction es with
  | nil => intro e h; simp [minEdge] at h
  | cons f es ih =>
      intro e h g hg
      simp only [minEdge] at h
      cases hm : minEdge es with
      | none =>
          rw [hm] at h
          dsimp only at h
          injection h with h
          subst h
          cases hg with
          | head => exact Int.le_refl _
          | tail _ hg =>
              have hes : es = [] := minEdge_none_iff.mp hm
              rw [hes] at hg
              exact False.elim (List.not_mem_nil hg)
      | some x =>
          rw [hm] at h
          dsimp only at h
          have hx := ih hm
          by_cases hle : ew f ≤ ew x
          · rw [ite_eq_left hle] at h
            injection h with h
            subst h
            cases hg with
            | head => exact Int.le_refl _
            | tail _ hg => exact Int.le_trans hle (hx g hg)
          · rw [ite_eq_right hle] at h
            injection h with h
            subst h
            cases hg with
            | head => omega
            | tail _ hg => exact hx g hg


/-- The endpoint a crossing edge adds to the visited set. -/
def newNode (V : List Nat) (e : Edge) : Nat :=
  if eu e ∈ V then ev e else eu e

theorem newNode_not_mem {V : List Nat} {e : Edge}
    (h : Crossing V e) : newNode V e ∉ V := by
  cases h with
  | inl h => simp only [newNode, ite_eq_left h.1]; exact h.2
  | inr h => simp only [newNode, ite_eq_right h.2]; exact h.2

theorem newNode_other_mem {V : List Nat} {e : Edge}
    (h : Crossing V e) :
    (eu e = newNode V e ∧ ev e ∈ V) ∨
      (ev e = newNode V e ∧ eu e ∈ V) := by
  cases h with
  | inl h =>
      refine Or.inr ⟨?_, h.1⟩
      simp only [newNode, ite_eq_left h.1]
  | inr h =>
      refine Or.inl ⟨?_, h.1⟩
      simp only [newNode, ite_eq_right h.2]

/-- A walk using only edges with both endpoints in `V`
    cannot leave `V`. -/
theorem conn_mem_of_endpoints {A : List Edge} {V : List Nat}
    (hA : ∀ e ∈ A, eu e ∈ V ∧ ev e ∈ V) {x y : Nat}
    (h : Conn A x y) (hx : x ∈ V) : y ∈ V := by
  obtain ⟨k, hk⟩ := h
  induction hk with
  | refl => exact hx
  | step b e _ he hor ih =>
      have hb := ih
      have heV := hA e he
      cases hor with
      | inl hor => rw [← hor.2]; exact heV.2
      | inr hor => rw [← hor.1]; exact heV.1

/-- The same undirected edge, endpoints swapped. -/
def swapEdge (e : Edge) : Edge := (ev e, eu e, ew e)

theorem eu_swapEdge (e : Edge) : eu (swapEdge e) = ev e := rfl
theorem ev_swapEdge (e : Edge) : ev (swapEdge e) = eu e := rfl
theorem ew_swapEdge (e : Edge) : ew (swapEdge e) = ew e := rfl

theorem conn_cons_swapEdge {e : Edge} {G : List Edge}
    {x y : Nat} :
    Conn (swapEdge e :: G) x y ↔ Conn (e :: G) x y := by
  have lift : ∀ {a b : Nat}, Conn G a b → Conn (e :: G) a b :=
    fun h => conn_mono (fun z hz => List.mem_cons_of_mem _ hz) h
  have lift' : ∀ {a b : Nat}, Conn G a b →
      Conn (swapEdge e :: G) a b :=
    fun h => conn_mono (fun z hz => List.mem_cons_of_mem _ hz) h
  constructor <;> intro h
  · cases conn_cons_cases h with
    | inl h => exact lift h
    | inr h =>
        cases h with
        | inl h =>
            rw [eu_swapEdge, ev_swapEdge] at h
            exact conn_trans (lift h.1)
              (conn_trans (conn_edge_symm List.mem_cons_self)
                (lift h.2))
        | inr h =>
            rw [eu_swapEdge, ev_swapEdge] at h
            exact conn_trans (lift h.1)
              (conn_trans (conn_edge List.mem_cons_self)
                (lift h.2))
  · cases conn_cons_cases h with
    | inl h => exact lift' h
    | inr h =>
        cases h with
        | inl h =>
            refine conn_trans (lift' h.1)
              (conn_trans ?_ (lift' h.2))
            have hce : Conn (swapEdge e :: G) (eu e) (ev e) :=
              conn_edge_symm List.mem_cons_self
            exact hce
        | inr h =>
            refine conn_trans (lift' h.1)
              (conn_trans ?_ (lift' h.2))
            have hce : Conn (swapEdge e :: G) (ev e) (eu e) :=
              conn_edge List.mem_cons_self
            exact hce

theorem forest_cons_swapEdge {e : Edge} {G : List Edge}
    (hF : Forest (swapEdge e :: G)) : Forest (e :: G) := by
  have hhead : ¬ Conn G (eu e) (ev e) := by
    have h := forest_head hF
    rw [eu_swapEdge, ev_swapEdge] at h
    exact fun hc => h (conn_symm hc)
  have hFG : Forest G := forest_tail hF
  intro g hg
  cases hg with
  | head =>
      rwa [List.erase_cons_head]
  | tail _ hg =>
      have hne : g ≠ e := by
        intro rfl
        exact hhead (conn_edge hg)
      have hne' : g ≠ swapEdge e := by
        intro rfl
        have h := forest_head hF
        rw [eu_swapEdge, ev_swapEdge] at h
        exact h (by
          simpa [eu_swapEdge, ev_swapEdge] using conn_edge hg)
      rw [erase_cons_of_ne hne]
      intro hconn
      have hcon := hF g (List.mem_cons_of_mem _ hg)
      rw [erase_cons_of_ne hne'] at hcon
      exact hcon (conn_cons_swapEdge.mpr hconn)

/-- A forest contained in another forest and spanning its
    edges has the same weight and edge count: no edge of
    the larger forest is missing, or it would close a cycle
    through the smaller one. -/
theorem weight_eq_of_forest_subset_span {A P : List Edge} :
    Forest P → Forest A → (∀ e ∈ A, e ∈ P) →
    (∀ e ∈ P, Conn A (eu e) (ev e)) →
    weight A = weight P ∧ A.length = P.length := by
  induction P generalizing A with
  | nil =>
      intro _ _ hsub _
      cases A with
      | nil => simp [weight]
      | cons a A =>
          have hmem := hsub a List.mem_cons_self
          simp at hmem
  | cons f P ih =>
      intro hFP hFA hsub hspan
      have hfA : f ∈ A := by
        by_cases hfA : f ∈ A
        · exact hfA
        · exfalso
          have hsub' : ∀ e ∈ A, e ∈ P := by
            intro e he
            cases hsub e he with
            | head => exact absurd he hfA
            | tail _ h => exact h
          exact forest_head hFP
            (conn_mono hsub' (hspan f List.mem_cons_self))
      have hsub' : ∀ e ∈ A.erase f, e ∈ P := by
        intro e he
        have heA : e ∈ A := List.mem_of_mem_erase he
        have hne : e ≠ f := by
          intro rfl
          exact nodup_not_mem_erase (forest_nodup hFA) _ he
        cases hsub e heA with
        | head => exact absurd rfl hne
        | tail _ h => exact h
      have hspan' : ∀ e ∈ P, Conn (A.erase f) (eu e) (ev e) := by
        intro e he
        have heA : Conn A (eu e) (ev e) :=
          hspan e (List.mem_cons_of_mem _ he)
        cases conn_erase_cases hfA heA with
        | inl h => exact h
        | inr h =>
            exfalso
            apply forest_head hFP
            cases h with
            | inl h =>
                exact conn_trans
                  (conn_trans (conn_symm
                    (conn_mono hsub' h.1))
                    (conn_edge he))
                  (conn_symm (conn_mono hsub' h.2))
            | inr h =>
                exact conn_trans
                  (conn_trans (conn_mono hsub' h.2)
                    (conn_edge_symm he))
                  (conn_mono hsub' h.1)
      obtain ⟨hw, hl⟩ := ih (forest_tail hFP)
        (forest_erase hFA f) hsub' hspan'
      have hwA : weight A = ew f + weight (A.erase f) :=
        weight_erase_of_mem hfA
      have hlA : (A.erase f).length = A.length - 1 :=
        List.length_erase_of_mem hfA
      have hfpos : 0 < A.length := List.length_pos_of_mem hfA
      constructor
      · simp only [weight]; omega
      · simp only [List.length_cons]; omega

/-- The Prim process invariant: `V` is a visited set
    containing `s` and inside its component, `A` is a forest
    of `L`-edges inside `V` spanning `V` from `s`, there is
    one accepted edge per visited node beyond `s`, and some
    optimum Prim-spec tree extends `A`. -/
def PrimInv (L : List Edge) (s : Nat) (V : List Nat)
    (A : List Edge) : Prop :=
  s ∈ V ∧ V.Nodup ∧ (∀ x ∈ V, Conn L s x) ∧
  (∀ e ∈ A, e ∈ L ∧ eu e ∈ V ∧ ev e ∈ V) ∧ Forest A ∧
  (∀ x ∈ V, Conn A s x) ∧ V.length = A.length + 1 ∧
  ∃ P, PrimSpec L s P ∧ (∀ e ∈ A, e ∈ P) ∧
    ∀ Q, PrimSpec L s Q →
      weight P ≤ weight Q ∧ P.length = Q.length

theorem primInv_init (L : List Edge) (s : Nat) :
    PrimInv L s [s] [] := by
  obtain ⟨P, hP, hopt⟩ := exists_optimal_primSpec L s
  refine ⟨List.mem_cons_self, by simp, ?_, ?_, ?_, ?_, rfl,
    P, hP, ?_, hopt⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [← hx]; exact conn_refl _ _
  · intro e he; simp at he
  · intro e he; simp at he
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [← hx]; exact conn_refl _ _
  · intro e he; simp at he

/-- One Prim step preserves the invariant: taking a
    cheapest crossing edge keeps some optimum tree
    extending the accepted edges, by cut exchange. -/
theorem primInv_step {L : List Edge} {s : Nat}
    {V : List Nat} {A : List Edge} {e : Edge}
    (hInv : PrimInv L s V A) (heL : e ∈ L)
    (hcross : Crossing V e)
    (hmin : ∀ f ∈ L, Crossing V f → ew e ≤ ew f) :
    PrimInv L s (newNode V e :: V) (e :: A) := by
  obtain ⟨hsV, hVnd, hVconn, hAedges, hFA, hAconn, hlen,
    P, hP, hAP, hopt⟩ := hInv
  have hnewV : newNode V e ∉ V := newNode_not_mem hcross
  have hconn_eu : Conn L s (eu e) := by
    cases newNode_other_mem hcross with
    | inl h => exact conn_trans (hVconn _ h.2) (conn_edge_symm heL)
    | inr h => exact hVconn _ h.2
  have hconn_ev : Conn L s (ev e) := by
    cases newNode_other_mem hcross with
    | inl h => exact hVconn _ h.2
    | inr h =>
        exact conn_trans (hVconn _ h.2) (conn_edge heL)
  have hconn_new : Conn L s (newNode V e) := by
    cases newNode_other_mem hcross with
    | inl h => rw [← h.1]; exact hconn_eu
    | inr h => rw [← h.1]; exact hconn_ev
  -- The optimum tree after the step.
  obtain ⟨P', hP', hAP', hopt'⟩ :
      ∃ P', PrimSpec L s P' ∧ (∀ g ∈ e :: A, g ∈ P') ∧
        ∀ Q, PrimSpec L s Q →
          weight P' ≤ weight Q ∧ P'.length = Q.length := by
    by_cases heP : e ∈ P
    · exact ⟨P, hP, fun g hg => by
        cases hg with
        | head => exact heP
        | tail _ hg => exact hAP g hg, hopt⟩
    · have hconnP : Conn P (eu e) (ev e) :=
        conn_trans (conn_symm (hP.2.2.1 _ hconn_eu))
          (hP.2.2.1 _ hconn_ev)
      -- Exchange across the cut, orienting `e` if needed.
      obtain ⟨f, hfP, hfcross, hforest', hspan'⟩ :
          ∃ f ∈ P, Crossing V f ∧ Forest (e :: P.erase f) ∧
            ∀ x y, Conn P x y → Conn (e :: P.erase f) x y := by
        cases hcross with
        | inl hcross =>
            obtain ⟨f, hfP, hcrossf, hforest', hspan'⟩ :=
              exchange_crossing hP.1 hconnP hcross.1 hcross.2
            exact ⟨f, hfP, hcrossf, hforest', hspan'⟩
        | inr hcross =>
            have hconnP' : Conn P (eu (swapEdge e))
                (ev (swapEdge e)) := by
              rw [eu_swapEdge, ev_swapEdge]
              exact conn_symm hconnP
            obtain ⟨f, hfP, hcrossf, hforest', hspan'⟩ :=
              exchange_crossing hP.1 hconnP' hcross.1 hcross.2
            refine ⟨f, hfP, hcrossf,
              forest_cons_swapEdge hforest', fun x y hxy =>
              conn_cons_swapEdge.mp (hspan' x y hxy)⟩
      have hfL : f ∈ L := hP.2.1 f hfP
      have hwef : ew e ≤ ew f := hmin f hfL hfcross
      refine ⟨e :: P.erase f, ⟨hforest', ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro g hg
        cases hg with
        | head => exact heL
        | tail _ hg =>
            exact hP.2.1 g (List.mem_of_mem_erase hg)
      · intro x hx
        exact hspan' s x (hP.2.2.1 x hx)
      · intro g hg
        cases hg with
        | head => exact hconn_eu
        | tail _ hg =>
            exact hP.2.2.2 g (List.mem_of_mem_erase hg)
      · intro g hg
        cases hg with
        | head => exact List.mem_cons_self
        | tail _ hg =>
            refine List.mem_cons_of_mem _ ?_
            have hne : g ≠ f := by
              intro rfl
              have hgV := hAedges g hg
              cases hfcross with
              | inl hfc => exact hfc.2 hgV.2.2
              | inr hfc => exact hfc.2 hgV.2.1
            exact (List.mem_erase_of_ne hne).mpr (hAP g hg)
      · intro Q hQ
        obtain ⟨hwQ, hlQ⟩ := hopt Q hQ
        have hwP : weight P = ew f + weight (P.erase f) :=
          weight_erase_of_mem hfP
        have hlP : (P.erase f).length = P.length - 1 :=
          List.length_erase_of_mem hfP
        have hfpos : 0 < P.length :=
          List.length_pos_of_mem hfP
        constructor
        · simp only [weight]; omega
        · simp only [List.length_cons]; omega
  refine ⟨List.mem_cons_of_mem _ hsV,
    List.nodup_cons.mpr ⟨hnewV, hVnd⟩, ?_, ?_, ?_, ?_, ?_,
    P', hP', hAP', hopt'⟩
  · intro x hx
    cases hx with
    | head => exact hconn_new
    | tail _ hx => exact hVconn x hx
  · intro g hg
    cases hg with
    | head =>
        refine ⟨heL, ?_, ?_⟩
        · cases newNode_other_mem hcross with
          | inl h => rw [h.1]; exact List.mem_cons_self
          | inr h => exact List.mem_cons_of_mem _ h.2
        · cases newNode_other_mem hcross with
          | inl h => exact List.mem_cons_of_mem _ h.2
          | inr h => rw [h.1]; exact List.mem_cons_self
    | tail _ hg =>
        have hg' := hAedges g hg
        exact ⟨hg'.1, List.mem_cons_of_mem _ hg'.2.1,
          List.mem_cons_of_mem _ hg'.2.2⟩
  · apply forest_cons_of_not_conn hFA
    intro hconn
    cases hcross with
    | inl hcross =>
        exact hcross.2 (conn_mem_of_endpoints
          (fun g hg => ⟨(hAedges g hg).2.1,
            (hAedges g hg).2.2⟩) hconn hcross.1)
    | inr hcross =>
        exact hcross.2 (conn_mem_of_endpoints
          (fun g hg => ⟨(hAedges g hg).2.1,
            (hAedges g hg).2.2⟩) (conn_symm hconn) hcross.1)
  · intro x hx
    cases hx with
    | head =>
        cases newNode_other_mem hcross with
        | inl h =>
            rw [← h.1]
            exact conn_trans
              (conn_mono (fun g hg =>
                List.mem_cons_of_mem _ hg) (hAconn _ h.2))
              (conn_edge_symm List.mem_cons_self)
        | inr h =>
            rw [← h.1]
            exact conn_trans
              (conn_mono (fun g hg =>
                List.mem_cons_of_mem _ hg) (hAconn _ h.2))
              (conn_edge List.mem_cons_self)
    | tail _ hx =>
        exact conn_mono (fun g hg =>
          List.mem_cons_of_mem _ hg) (hAconn x hx)
  · simp only [List.length_cons]; omega

/-- The Prim process: repeatedly take a cheapest crossing
    edge (the heap's extract-min), for at most `fuel` steps. -/
def primFrom (L : List Edge) :
    Nat → List Nat → List Edge → List Nat × List Edge
  | 0, V, A => (V, A)
  | fuel + 1, V, A =>
      match minEdge (crossingEdges L V) with
      | none => (V, A)
      | some e => primFrom L fuel (newNode V e :: V) (e :: A)

theorem primFrom_invariant {L : List Edge} {s : Nat} :
    ∀ (fuel : Nat) (V : List Nat) (A : List Edge),
      PrimInv L s V A →
      PrimInv L s (primFrom L fuel V A).1
        (primFrom L fuel V A).2 ∧
      (crossingEdges L (primFrom L fuel V A).1 = [] ∨
        (primFrom L fuel V A).1.length = V.length + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro V A hInv
      exact ⟨hInv, Or.inr (by simp [primFrom])⟩
  | succ fuel ih =>
      intro V A hInv
      cases hm : minEdge (crossingEdges L V) with
      | none =>
          have hstop : primFrom L (fuel + 1) V A = (V, A) := by
            simp [primFrom, hm]
          rw [hstop]
          exact ⟨hInv, Or.inl (minEdge_none_iff.mp hm)⟩
      | some e =>
          have hstep : primFrom L (fuel + 1) V A =
              primFrom L fuel (newNode V e :: V) (e :: A) := by
            simp [primFrom, hm]
          have he := mem_crossingEdges.mp (minEdge_mem hm)
          have hmin : ∀ f ∈ L, Crossing V f → ew e ≤ ew f :=
            fun f hfL hfc => minEdge_le hm f
              (mem_crossingEdges.mpr ⟨hfL, hfc⟩)
          obtain ⟨hInv', hstop⟩ := ih _ _
            (primInv_step hInv he.1 he.2 hmin)
          rw [hstep]
          refine ⟨hInv', ?_⟩
          cases hstop with
          | inl h => exact Or.inl h
          | inr h =>
              refine Or.inr ?_
              simp only [List.length_cons] at h
              omega

/-- With no crossing edge left, every node reachable from
    `s` is visited: a walk cannot leave the visited set. -/
theorem mem_of_conn_no_crossing {L : List Edge} {s : Nat}
    {V : List Nat} (hsV : s ∈ V)
    (hstop : crossingEdges L V = []) {x : Nat}
    (h : Conn L s x) : x ∈ V := by
  obtain ⟨k, hk⟩ := h
  induction hk with
  | refl => exact hsV
  | step b e _ he hor ih =>
      refine Classical.byContradiction (fun hc => ?_)
      have hcross : Crossing V e := by
        cases hor with
        | inl hor =>
            refine Or.inl ⟨?_, ?_⟩
            · rw [hor.1]; exact ih
            · rw [hor.2]; exact hc
        | inr hor =>
            refine Or.inr ⟨?_, ?_⟩
            · rw [hor.2]; exact ih
            · rw [hor.1]; exact hc
      have : e ∈ crossingEdges L V :=
        mem_crossingEdges.mpr ⟨he, hcross⟩
      rw [hstop] at this
      simp at this

/-- The Prim process result from `s`: enough fuel to visit
    the whole component (`L.length + 1` steps always
    suffice, one new node and one accepted `L`-edge per
    step). -/
def prim (L : List Edge) (s : Nat) : List Edge :=
  (primFrom L (L.length + 1) [s] []).2

/-- Prim process correctness, for every edge list and start
    node: the frontier process returns a Prim-spec tree of
    the start component, of minimum weight among all such
    trees and with the common edge count.  Accepted edges
    accumulate in reverse addition order; the surface
    returns addition order, pinned by the linkage oracle. -/
theorem prim_process_optimal (L : List Edge) (s : Nat) :
    PrimSpec L s (prim L s) ∧
    ∀ Q, PrimSpec L s Q →
      weight (prim L s) ≤ weight Q ∧
      (prim L s).length = Q.length := by
  obtain ⟨hInv, hstop⟩ := primFrom_invariant (L.length + 1)
    [s] [] (primInv_init L s)
  obtain ⟨hsV, hVnd, hVconn, hAedges, hFA, hAconn, hlen,
    P, hP, hAP, hopt⟩ := hInv
  -- The fuel cannot run out before the frontier empties.
  have hstop' :
      crossingEdges L (primFrom L (L.length + 1) [s] []).1
        = [] := by
    cases hstop with
    | inl h => exact h
    | inr h =>
        exfalso
        have hAle : (primFrom L (L.length + 1) [s] []).2.length
            ≤ L.length :=
          List.Nodup.length_le_of_subset (forest_nodup hFA)
            (fun e he => (hAedges e he).1)
        simp only [List.length_cons, List.length_nil] at h
        omega
  have hspec : PrimSpec L s (prim L s) := by
    refine ⟨hFA, fun e he => (hAedges e he).1, ?_, ?_⟩
    · intro x hx
      exact hAconn x (mem_of_conn_no_crossing hsV hstop' hx)
    · intro e he
      exact hVconn _ (hAedges e he).2.1
  refine ⟨hspec, fun Q hQ => ?_⟩
  have hspanP : ∀ e ∈ P, Conn (prim L s) (eu e) (ev e) := by
    intro e he
    have heL : e ∈ L := hP.2.1 e he
    have h1 : Conn (prim L s) s (eu e) :=
      hAconn _ (mem_of_conn_no_crossing hsV hstop'
        (hP.2.2.2 e he))
    have h2 : Conn (prim L s) s (ev e) :=
      hAconn _ (mem_of_conn_no_crossing hsV hstop'
        (conn_trans (hP.2.2.2 e he) (conn_edge heL)))
    exact conn_trans (conn_symm h1) h2
  obtain ⟨hw, hl⟩ := weight_eq_of_forest_subset_span
    hP.1 hFA hAP hspanP
  obtain ⟨hwQ, hlQ⟩ := hopt Q hQ
  have hw' : weight (prim L s) = weight P := hw
  have hl' : (prim L s).length = P.length := hl
  exact ⟨by omega, by omega⟩

-- Golden graph: 0-1 (4), 0-2 (1), 2-1 (2), 1-3 (1), 2-3 (5).
-- Prim from 0 takes (0,2,1), (2,1,2), (1,3,1), weight 4;
-- accepted edges accumulate in reverse addition order.
example :
    prim [(0, 1, 4), (0, 2, 1), (2, 1, 2), (1, 3, 1),
      (2, 3, 5)] 0 = [(1, 3, 1), (2, 1, 2), (0, 2, 1)] := by
  decide

example :
    weight (prim [(0, 1, 4), (0, 2, 1), (2, 1, 2), (1, 3, 1),
      (2, 3, 5)] 0) = 4 := by
  decide

end AlgoPrim

/- ── Algo stdlib model: Dijkstra frontier process ────────────

   The `AlgoSP` section above proved the shortest-distance
   specification with the Dijkstra binary-heap frontier
   unmodelled.  This section models that process.
   Correspondence with `graph_dijkstra` in
   library/algo/algo.xh: the surface keeps tentative
   distances (`-1` = unreached, safe under non-negative
   weights), a parallel-array binary heap of
   `(distance, node)` entries, pops the smallest, skips
   stale entries whose distance no longer matches the
   table, and relaxes the popped node's adjacency row,
   pushing improved entries.  The model flattens the
   adjacency to the edge list `E`, abstracts the heap to
   its extract-min contract over the frontier entries
   (`minEntry` of `frontierEntries`: one entry per
   unsettled node with a finite tentative distance -- the
   surface heap may also hold stale entries, which the
   stale-skip discards without effect), and relaxes
   exactly the settled node's row (`relaxRow`, the same
   single-edge relaxation fold as Bellman-Ford's round).
   The binary-heap array layout is the `AlgoHeapArr`
   invariant proved earlier; exact heap order among equal
   distances is pinned by tests/formal/check_algo_linkage.py
   against the surface.  The named panics (negative weight,
   out-of-range node) are validity hypotheses here:
   non-negative weights are the `hnn` hypothesis, and nodes
   are the edge endpoints plus the start.

   Proved for every edge list with non-negative weights:
   the process invariant (`DijkInv` -- tentative distances
   achievable, settled nodes optimal, every edge out of a
   settled node already relaxed) is preserved by every
   extract-min step (`dijkInv_step`: the extracted node is
   optimal, because any walk to it first leaves the settled
   set along an edge whose head has tentative distance at
   most the walk's prefix cost, and extract-min chose no
   larger), the frontier empties within `nodeList.length
   + 1` steps, and the final table is stable, achievable,
   optimal at every finite entry, non-negative there (so
   the surface `-1` sentinel cannot collide), and `none`
   exactly at unreachable nodes (`dijkstra_process_spec`)
   -- the same specification `bf_stable_spec` gives
   Bellman-Ford, reached by the greedy frontier instead of
   relaxation rounds.  Sources: Dijkstra, "A note on two
   problems in connexion with graphs", Numerische
   Mathematik 1, 1959; Williams, "Algorithm 232:
   Heapsort", Communications of the ACM 7(6), 1964.  The
   model and proofs are this project's own. -/

namespace AlgoDijkstra

open AlgoSP

/-- Extract-min over `(key, node)` frontier entries, by
    key: the abstract priority-queue contract. -/
def minEntry : List (Int × Nat) → Option (Int × Nat)
  | [] => none
  | e :: es =>
      match minEntry es with
      | none => some e
      | some f => if e.1 ≤ f.1 then some e else some f

theorem minEntry_mem : ∀ {es : List (Int × Nat)}
    {e : Int × Nat}, minEntry es = some e → e ∈ es := by
  intro es
  induction es with
  | nil => intro e h; simp [minEntry] at h
  | cons f es ih =>
      intro e h
      simp only [minEntry] at h
      cases hm : minEntry es with
      | none =>
          rw [hm] at h
          dsimp only at h
          injection h with h
          rw [← h]; exact List.mem_cons_self
      | some g =>
          rw [hm] at h
          dsimp only at h
          by_cases hle : f.1 ≤ g.1
          · rw [ite_eq_left hle] at h
            injection h with h
            rw [← h]; exact List.mem_cons_self
          · rw [ite_eq_right hle] at h
            injection h with h
            rw [← h]
            exact List.mem_cons_of_mem _ (ih hm)

theorem minEntry_none_iff {es : List (Int × Nat)} :
    minEntry es = none ↔ es = [] := by
  cases es with
  | nil => simp [minEntry]
  | cons e es =>
      simp only [minEntry]
      cases hm : minEntry es with
      | none => simp
      | some f =>
          by_cases hle : e.1 ≤ f.1 <;> simp [hle]

theorem minEntry_le : ∀ {es : List (Int × Nat)}
    {e : Int × Nat}, minEntry es = some e →
    ∀ f ∈ es, e.1 ≤ f.1 := by
  intro es
  induction es with
  | nil => intro e h; simp [minEntry] at h
  | cons f es ih =>
      intro e h g hg
      simp only [minEntry] at h
      cases hm : minEntry es with
      | none =>
          rw [hm] at h
          dsimp only at h
          injection h with h
          subst h
          cases hg with
          | head => exact Int.le_refl _
          | tail _ hg =>
              have hes : es = [] := minEntry_none_iff.mp hm
              rw [hes] at hg
              exact False.elim (List.not_mem_nil hg)
      | some x =>
          rw [hm] at h
          dsimp only at h
          have hx := ih hm
          by_cases hle : f.1 ≤ x.1
          · rw [ite_eq_left hle] at h
            injection h with h
            subst h
            cases hg with
            | head => exact Int.le_refl _
            | tail _ hg => exact Int.le_trans hle (hx g hg)
          · rw [ite_eq_right hle] at h
            injection h with h
            subst h
            cases hg with
            | head => omega
            | tail _ hg => exact hx g hg

/-- Frontier entries: one `(tentative distance, node)` per
    unsettled node of `N` with a finite distance. -/
def frontierEntries (d : Nat → Option Int) (N S : List Nat) :
    List (Int × Nat) :=
  N.filterMap (fun v =>
    if v ∈ S then none else (d v).map (fun z => (z, v)))

theorem mem_frontierEntries {d : Nat → Option Int}
    {N S : List Nat} {z : Int} {v : Nat} :
    (z, v) ∈ frontierEntries d N S ↔
      v ∈ N ∧ v ∉ S ∧ d v = some z := by
  simp only [frontierEntries, List.mem_filterMap]
  constructor
  · rintro ⟨x, hxN, hx⟩
    by_cases hxS : x ∈ S
    · rw [ite_eq_left hxS] at hx; simp at hx
    · rw [ite_eq_right hxS] at hx
      cases hd : d x with
      | none => simp [hd] at hx
      | some y =>
          simp only [hd, Option.map_some] at hx
          injection hx with hx
          injection hx with hz hv
          exact ⟨hv ▸ hxN, hv ▸ hxS, by rw [← hv, hd, hz]⟩
  · rintro ⟨hvN, hvS, hd⟩
    exact ⟨v, hvN, by
      rw [ite_eq_right hvS, hd]; rfl⟩

/-- The nodes the process can settle: the start and every
    edge endpoint. -/
def nodeList (E : List Edge) (s : Nat) : List Nat :=
  s :: E.flatMap (fun e => [e.1, e.2.1])

theorem mem_nodeList {E : List Edge} {s v : Nat} :
    v ∈ nodeList E s ↔
      v = s ∨ ∃ e ∈ E, v = e.1 ∨ v = e.2.1 := by
  simp [nodeList, List.mem_flatMap]

/-- Relax exactly one node's outgoing row, in edge-list
    order: the surface's adjacency-row relaxation. -/
def relaxRow (E : List Edge) (d : Nat → Option Int)
    (u : Nat) : Nat → Option Int :=
  (E.filter (fun e => decide (e.1 = u))).foldl relaxEdge d

theorem relaxRow_achievable {E : List Edge} {s : Nat}
    {d : Nat → Option Int} {u : Nat}
    (hach : Achievable E s d) :
    Achievable E s (relaxRow E d u) :=
  foldl_relax_achievable _ d
    (fun e he => (List.mem_filter.mp he).1) hach

theorem relaxRow_le {E : List Edge} {d : Nat → Option Int}
    {u v : Nat} {x : Int} (h : d v = some x) :
    ∃ z, relaxRow E d u v = some z ∧ z ≤ x :=
  foldl_relax_le _ d x h

/-- A settled node's distance never changes under further
    relaxation: the new entry is achievable, so optimality
    bounds it below, and relaxation only decreases. -/
theorem relaxRow_eq_of_optimal {E : List Edge} {s : Nat}
    {d : Nat → Option Int} {u v : Nat} {z : Int}
    (hach : Achievable E s d) (hdv : d v = some z)
    (hopt : ∀ c k, WPath E s v c k → z ≤ c) :
    relaxRow E d u v = some z := by
  obtain ⟨z', hz', hle⟩ := relaxRow_le hdv
  obtain ⟨k, hk⟩ :=
    relaxRow_achievable hach v z' hz'
  have hzz : z ≤ z' := hopt z' k hk
  have : z' = z := by omega
  rw [this] at hz'
  exact hz'

/-- First exit from the settled set: any walk from a
    settled start to an unsettled target crosses some edge
    from settled to unsettled, splitting the cost there. -/
theorem path_first_unsettled {E : List Edge} {s : Nat}
    {S : List Nat} (hs : s ∈ S) :
    ∀ {u : Nat} {c : Int} {k : Nat},
      WPath E s u c k → u ∉ S →
      ∃ a b w ca cb ka kb, a ∈ S ∧ b ∉ S ∧ (a, b, w) ∈ E ∧
        WPath E s a ca ka ∧ WPath E b u cb kb ∧
        c = ca + w + cb := by
  intro u c k h
  induction h with
  | refl =>
      intro hu
      exact absurd hs hu
  | step hpath he ih =>
      rename_i b c cost k w
      intro hu
      by_cases hp : b ∈ S
      · exact ⟨_, _, _, _, 0, _, 0, hp, hu, he, hpath,
          WPath.refl _, by omega⟩
      · obtain ⟨a, b, w, ca, cb, ka, kb, haS, hbS, he', hpa,
          hpb, hc⟩ := ih hp
        refine ⟨a, b, w, ca, cb + _, ka, kb + 1, haS, hbS,
          he', hpa, WPath.step hpb he, by omega⟩

/-- The Dijkstra process invariant. -/
def DijkInv (E : List Edge) (s : Nat) (S : List Nat)
    (d : Nat → Option Int) : Prop :=
  S.Nodup ∧ d s = some 0 ∧ Achievable E s d ∧
  (∀ v ∈ S, ∃ z, d v = some z ∧
    ∀ c k, WPath E s v c k → z ≤ c) ∧
  (∀ a ∈ S, ∀ z, d a = some z → ∀ e ∈ E, e.1 = a →
    ∃ y, d e.2.1 = some y ∧ y ≤ z + e.2.2) ∧
  ∀ v ∈ S, v ∈ nodeList E s

theorem dijkInv_init (E : List Edge) (s : Nat) :
    DijkInv E s [] (init s) := by
  refine ⟨List.nodup_nil, by simp [init], ?_,
    fun v hv => by simp at hv, fun a ha => by simp at ha,
    fun v hv => by simp at hv⟩
  exact bf_achievable E s 0

/-- One extract-min step preserves the invariant; the
    extracted node is settled at its optimal distance. -/
theorem dijkInv_step {E : List Edge} {s : Nat}
    {S : List Nat} {d : Nat → Option Int} {du : Int}
    {u : Nat}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2) (hInv : DijkInv E s S d)
    (huN : u ∈ nodeList E s) (huS : u ∉ S)
    (hdu : d u = some du)
    (hmin : ∀ v ∈ nodeList E s, v ∉ S → ∀ z,
      d v = some z → du ≤ z) :
    DijkInv E s (u :: S) (relaxRow E d u) := by
  obtain ⟨hSnd, hds, hach, hsettled, hfrontier, hSN⟩ := hInv
  have hach' : Achievable E s (relaxRow E d u) :=
    relaxRow_achievable hach
  -- The extracted node is optimal.
  have huopt : ∀ c k, WPath E s u c k → du ≤ c := by
    intro c k hpath
    by_cases hsS : s ∈ S
    · obtain ⟨a, b, w, ca, cb, ka, kb, haS, hbS, he, hpa,
        hpb, hc⟩ := path_first_unsettled hsS hpath huS
      obtain ⟨za, hda, haopt⟩ := hsettled a haS
      obtain ⟨yb, hdb, hyb⟩ := hfrontier a haS za hda
        (a, b, w) he rfl
      have hbN : b ∈ nodeList E s :=
        mem_nodeList.mpr (Or.inr ⟨(a, b, w), he,
          Or.inr rfl⟩)
      have hduyb : du ≤ yb := hmin b hbN hbS yb hdb
      have hcb : 0 ≤ cb := path_cost_nonneg hnn hpb
      have hca : za ≤ ca := haopt ca ka hpa
      dsimp only at hyb
      omega
    · have hdu0 : du ≤ 0 :=
        hmin s (mem_nodeList.mpr (Or.inl rfl)) hsS 0 hds
      have hc0 : 0 ≤ c := path_cost_nonneg hnn hpath
      omega
  have hd'u : relaxRow E d u u = some du :=
    relaxRow_eq_of_optimal hach hdu huopt
  refine ⟨List.nodup_cons.mpr ⟨huS, hSnd⟩, ?_, hach', ?_,
    ?_, ?_⟩
  · exact relaxRow_eq_of_optimal hach hds
      (fun c k hpath => path_cost_nonneg hnn hpath)
  · intro v hv
    cases hv with
    | head => exact ⟨du, hd'u, huopt⟩
    | tail _ hv =>
        obtain ⟨z, hdv, hvopt⟩ := hsettled v hv
        exact ⟨z, relaxRow_eq_of_optimal hach hdv hvopt,
          hvopt⟩
  · intro a ha z hda e he hea
    cases ha with
    | head =>
        have hduz : du = z :=
          Option.some.inj (hd'u.symm.trans hda)
        have heF : e ∈ E.filter (fun e => decide (e.1 = u)) :=
          List.mem_filter.mpr ⟨he, by simp [hea]⟩
        obtain ⟨y, hy, hle⟩ := foldl_relax_edge_le
          (E.filter (fun e => decide (e.1 = u))) d du heF
          (by rw [hea]; exact hdu)
        exact ⟨y, hy, by omega⟩
    | tail _ ha =>
        obtain ⟨za, hdza, haopt⟩ := hsettled a ha
        have hd'a : relaxRow E d u a = some za :=
          relaxRow_eq_of_optimal hach hdza haopt
        have hz : z = za :=
          (Option.some.inj (hd'a.symm.trans hda)).symm
        obtain ⟨y, hdy, hy⟩ := hfrontier a ha za hdza e he hea
        obtain ⟨y', hy', hle⟩ := relaxRow_le hdy
        exact ⟨y', hy', by omega⟩
  · intro v hv
    cases hv with
    | head => exact huN
    | tail _ hv => exact hSN v hv

/-- The Dijkstra process: extract the cheapest frontier
    entry, settle its node, relax its row; at most `fuel`
    steps. -/
def dijkstraFrom (E : List Edge) (N : List Nat) :
    Nat → List Nat → (Nat → Option Int) →
    List Nat × (Nat → Option Int)
  | 0, S, d => (S, d)
  | fuel + 1, S, d =>
      match minEntry (frontierEntries d N S) with
      | none => (S, d)
      | some p =>
          dijkstraFrom E N fuel (p.2 :: S) (relaxRow E d p.2)

theorem dijkstraFrom_invariant {E : List Edge} {s : Nat}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2) :
    ∀ (fuel : Nat) (S : List Nat) (d : Nat → Option Int),
      DijkInv E s S d →
      DijkInv E s (dijkstraFrom E (nodeList E s) fuel S d).1
        (dijkstraFrom E (nodeList E s) fuel S d).2 ∧
      (frontierEntries
          (dijkstraFrom E (nodeList E s) fuel S d).2
          (nodeList E s)
          (dijkstraFrom E (nodeList E s) fuel S d).1 = [] ∨
        (dijkstraFrom E (nodeList E s) fuel S d).1.length =
          S.length + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro S d hInv
      exact ⟨hInv, Or.inr (by simp [dijkstraFrom])⟩
  | succ fuel ih =>
      intro S d hInv
      cases hm : minEntry
          (frontierEntries d (nodeList E s) S) with
      | none =>
          have hstop : dijkstraFrom E (nodeList E s)
              (fuel + 1) S d = (S, d) := by
            simp [dijkstraFrom, hm]
          rw [hstop]
          exact ⟨hInv, Or.inl (minEntry_none_iff.mp hm)⟩
      | some p =>
          obtain ⟨du, u⟩ := p
          have hstep : dijkstraFrom E (nodeList E s)
              (fuel + 1) S d =
              dijkstraFrom E (nodeList E s) fuel (u :: S)
                (relaxRow E d u) := by
            simp [dijkstraFrom, hm]
          have hmem := mem_frontierEntries.mp
            (minEntry_mem hm)
          have hmin : ∀ v ∈ nodeList E s, v ∉ S → ∀ z,
              d v = some z → du ≤ z := by
            intro v hvN hvS z hdv
            have hle := minEntry_le hm (z, v)
              (mem_frontierEntries.mpr ⟨hvN, hvS, hdv⟩)
            exact hle
          obtain ⟨hInv', hstop⟩ := ih _ _
            (dijkInv_step hnn hInv hmem.1 hmem.2.1 hmem.2.2
              hmin)
          rw [hstep]
          refine ⟨hInv', ?_⟩
          cases hstop with
          | inl h => exact Or.inl h
          | inr h =>
              refine Or.inr ?_
              simp only [List.length_cons] at h
              omega

/-- The Dijkstra process result table from `s`: enough
    fuel to settle every node. -/
def dijkstra (E : List Edge) (s : Nat) : Nat → Option Int :=
  (dijkstraFrom E (nodeList E s)
    ((nodeList E s).length + 1) [] (init s)).2

/-- Dijkstra process correctness, for every edge list with
    non-negative weights: the final table is stable (the
    Bellman-Ford detection condition), achievable, optimal
    and non-negative at every finite entry, and `none`
    exactly at the unreachable nodes. -/
theorem dijkstra_process_spec {E : List Edge} {s : Nat}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2) :
    Stable E (dijkstra E s) ∧ Achievable E s (dijkstra E s) ∧
    (∀ v z, dijkstra E s v = some z →
      0 ≤ z ∧ ∀ c k, WPath E s v c k → z ≤ c) ∧
    (∀ v, dijkstra E s v = none ↔
      ∀ c k, ¬ WPath E s v c k) := by
  obtain ⟨hInv, hstop⟩ := dijkstraFrom_invariant hnn
    ((nodeList E s).length + 1) [] (init s)
    (dijkInv_init E s)
  obtain ⟨hSnd, hds, hach, hsettled, hfrontier, hSN⟩ := hInv
  -- The fuel cannot run out before the frontier empties.
  have hstop' : frontierEntries (dijkstra E s)
      (nodeList E s)
      (dijkstraFrom E (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1 = [] := by
    cases hstop with
    | inl h => exact h
    | inr h =>
        exfalso
        have hSle :
            (dijkstraFrom E (nodeList E s)
              ((nodeList E s).length + 1) [] (init s)).1.length
              ≤ (nodeList E s).length :=
          List.Nodup.length_le_of_subset hSnd hSN
        simp only [List.length_nil] at h
        omega
  -- The start is settled, and unsettled nodes are `none`.
  have hsS : s ∈ (dijkstraFrom E (nodeList E s)
      ((nodeList E s).length + 1) [] (init s)).1 := by
    by_cases hsS : s ∈ (dijkstraFrom E (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1
    · exact hsS
    · exfalso
      have hmem : (0, s) ∈ frontierEntries (dijkstra E s)
          (nodeList E s)
          (dijkstraFrom E (nodeList E s)
            ((nodeList E s).length + 1) [] (init s)).1 :=
        mem_frontierEntries.mpr
          ⟨mem_nodeList.mpr (Or.inl rfl), hsS, hds⟩
      rw [hstop'] at hmem
      simp at hmem
  have hnone_of_unsettled : ∀ v,
      v ∉ (dijkstraFrom E (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1 →
      dijkstra E s v = none := by
    intro v hvS
    cases hdv : dijkstra E s v with
    | none => rfl
    | some z =>
        exfalso
        obtain ⟨k, hk⟩ := hach v z hdv
        have hvN : v ∈ nodeList E s := by
          cases hk with
          | refl => exact mem_nodeList.mpr (Or.inl rfl)
          | step _ he =>
              exact mem_nodeList.mpr
                (Or.inr ⟨_, he, Or.inr rfl⟩)
        have hmem : (z, v) ∈ frontierEntries (dijkstra E s)
            (nodeList E s)
            (dijkstraFrom E (nodeList E s)
              ((nodeList E s).length + 1) [] (init s)).1 :=
          mem_frontierEntries.mpr ⟨hvN, hvS, hdv⟩
        rw [hstop'] at hmem
        simp at hmem
  refine ⟨?_, hach, ?_, ?_⟩
  · intro e he x hx
    by_cases haS : e.1 ∈ (dijkstraFrom E (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1
    · exact hfrontier e.1 haS x hx e he rfl
    · rw [hnone_of_unsettled e.1 haS] at hx
      simp at hx
  · intro v z hdv
    by_cases hvS : v ∈ (dijkstraFrom E (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1
    · obtain ⟨z', hdv', hvopt⟩ := hsettled v hvS
      have hdv'' : dijkstra E s v = some z' := hdv'
      rw [hdv] at hdv''
      injection hdv'' with hdv''
      subst hdv''
      obtain ⟨k, hk⟩ := hach v z hdv
      exact ⟨path_cost_nonneg hnn hk, hvopt⟩
    · rw [hnone_of_unsettled v hvS] at hdv
      simp at hdv
  · intro v
    constructor
    · intro hdv c k hpath
      by_cases hvS : v ∈ (dijkstraFrom E (nodeList E s)
          ((nodeList E s).length + 1) [] (init s)).1
      · obtain ⟨z, hdv', -⟩ := hsettled v hvS
        have hdv'' : dijkstra E s v = some z := hdv'
        rw [hdv] at hdv''
        simp at hdv''
      · obtain ⟨a, b, w, ca, cb, ka, kb, haS, hbS, he, hpa,
          hpb, hc⟩ := path_first_unsettled hsS hpath hvS
        obtain ⟨za, hda, -⟩ := hsettled a haS
        obtain ⟨yb, hdb, -⟩ := hfrontier a haS za hda
          (a, b, w) he rfl
        have hdb' : dijkstra E s b = some yb := hdb
        rw [hnone_of_unsettled b hbS] at hdb'
        simp at hdb'
    · intro hpath
      cases hdv : dijkstra E s v with
      | none => rfl
      | some z =>
          obtain ⟨k, hk⟩ := hach v z hdv
          exact absurd hk (hpath z k)

-- Golden graph from `AlgoSP`: shortest 0→3 is 4, node 4
-- unreachable.
example : dijkstra goldenEdges 0 3 = some 4 := by decide
example : dijkstra goldenEdges 0 1 = some 3 := by decide
example : dijkstra goldenEdges 0 4 = none := by decide
example : dijkstra goldenEdges 0 0 = some 0 := by decide

end AlgoDijkstra

/- ── Algo stdlib model: Floyd-Warshall k-loop ────────────────

   The `AlgoSP` section above proved the all-pairs
   specification row by row with the Floyd-Warshall
   intermediate-node loop unmodelled.  This section models
   that loop.  Correspondence with `graph_floyd_warshall`
   in library/algo/algo.xh: the surface initialises the
   diagonal to `0` and each direct edge (cheapest parallel
   edge wins), then for `k` from `0` to `n - 1` relaxes
   every `i, j` through `k`, and returns `none` iff some
   diagonal entry went negative.  The model is the same
   recurrence read functionally: `fw E k i j` is the table
   after intermediates `0 .. k - 1` have been allowed,
   `fw E 0` the initialisation (diagonal `0`, cheapest
   direct edge), and `fw E (k + 1) i j` the minimum of
   `fw E k i j` and `fw E k i k + fw E k k j`.  The surface
   updates in place; within iteration `k` it reads
   `dist[i][k]` once per row and `dist[k][j]` per column,
   which can already include this iteration's updates when
   `dist[k][k] < 0` -- exactly the negative-cycle case the
   surface then reports as `none`.  The simultaneous-update
   recurrence here is the textbook form; the in-place
   aliasing and the exact surface table are pinned by
   tests/formal/check_algo_linkage.py against the surface.
   Out-of-range neighbours panic by name on the surface;
   here the node bound is a hypothesis (`∀ e ∈ E,
   e.1 < n ∧ e.2.1 < n`) where the final theorem needs it.

   The specification is by intermediate nodes:
   `MidPath E k i j c` is a walk from `i` to `j` of cost
   `c` whose intermediate nodes are all `< k` (built from
   the empty walk, a direct edge, weakening `k`, and
   splitting at an intermediate node `< k`).  Proved for
   every edge list: a finite `fw E k i j` entry is a
   `MidPath E k` cost (`fw_achievable`), and `fw E k i j`
   is at most every `MidPath E k` cost (`fw_le_of_midPath`,
   via the split bound `fw_split_le`), so each table is
   exactly the cheapest walk through intermediates `< k`
   -- the upper bound needs no negative diagonal at level
   `k`, as on the surface: with a negative cycle, walks
   through intermediates `< k` can beat every table entry
   by looping, which is exactly what the diagonal check
   detects.  At `k = n` with all endpoints `< n` and no
   negative diagonal, every walk is a `MidPath E n`
   (`midPath_of_wpath`), so each row is the single-source
   specification: finite entries achievable and optimal,
   `none` exactly when unreachable, and the row is
   `Stable` -- the same specification `bf_stable_spec`
   and `dijkstra_process_spec` give, by the
   intermediate-node loop (`fw_spec`).  A negative
   diagonal entry is a negative closed walk
   (`fw_diag_neg`), and a negative closed walk below `n`
   forces some diagonal entry negative
   (`fw_diag_neg_of_negCycle`), matching the surface's
   `none` condition in both directions at the model
   level.
   Sources: Floyd, "Algorithm 97: Shortest path", CACM
   5(6), 1962; Warshall, "A theorem on boolean matrices",
   JACM 9(1), 1962.  The model and proofs are this
   project's own. -/

namespace AlgoFloyd

open AlgoSP

/-- Cheapest direct edge `i → j` in `E`, if any: the
    surface initialisation keeps the minimum parallel
    edge. -/
def directMin (E : List Edge) (i j : Nat) : Option Int :=
  (E.filter (fun e => decide (e.1 = i ∧ e.2.1 = j))).foldr
    (fun e acc => minOpt (some e.2.2) acc) none

theorem directMin_some {E : List Edge} {i j : Nat} {z : Int}
    (h : directMin E i j = some z) : (i, j, z) ∈ E := by
  unfold directMin at h
  induction E with
  | nil => simp at h
  | cons e E ih =>
      simp only [List.filter_cons] at h
      by_cases he : decide (e.1 = i ∧ e.2.1 = j) = true
      · rw [ite_eq_left he] at h
        simp only [List.foldr_cons] at h
        rcases minOpt_eq_some h with h' | h'
        · injection h' with h'
          have he' : e.1 = i ∧ e.2.1 = j := by
            simpa using he
          have : e = (i, j, z) := by
            obtain ⟨a, b, w⟩ := e
            simp only [] at he' h'
            rw [he'.1, he'.2, h']
          rw [← this]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h')
      · rw [ite_eq_right he] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem directMin_le {E : List Edge} {i j : Nat} {w : Int}
    (h : (i, j, w) ∈ E) :
    ∃ z, directMin E i j = some z ∧ z ≤ w := by
  unfold directMin
  induction E with
  | nil => simp at h
  | cons e E ih =>
      simp only [List.filter_cons]
      by_cases he : decide (e.1 = i ∧ e.2.1 = j) = true
      · rw [ite_eq_left he]
        simp only [List.foldr_cons]
        cases h with
        | head =>
            obtain ⟨z, hz, hle⟩ := minOpt_le_left
              (b := (E.filter
                (fun e => decide (e.1 = i ∧ e.2.1 = j))).foldr
                (fun e acc => minOpt (some e.2.2) acc) none)
              (x := w)
            exact ⟨z, hz, hle⟩
        | tail _ h =>
            obtain ⟨z, hz, hle⟩ := ih h
            obtain ⟨z', hz', hle'⟩ := minOpt_le_right
              (a := some e.2.2) (y := z)
            exact ⟨z', by rw [hz]; exact hz', by omega⟩
      · rw [ite_eq_right he]
        cases h with
        | head =>
            exfalso
            apply he
            simp
        | tail _ h => exact ih h

/-- The Floyd-Warshall table after allowing intermediate
    nodes `0 .. k - 1`. -/
def fw (E : List Edge) : Nat → Nat → Nat → Option Int
  | 0, i, j =>
      minOpt (if i = j then some 0 else none) (directMin E i j)
  | k + 1, i, j =>
      minOpt (fw E k i j)
        ((fw E k i k).bind (fun a =>
          (fw E k k j).map (fun b => a + b)))

/-- A walk from `i` to `j` of cost `c` whose intermediate
    nodes are all `< k`. -/
inductive MidPath (E : List Edge) : Nat → Nat → Nat → Int → Prop where
  | refl (k i : Nat) : MidPath E k i i 0
  | edge {i j : Nat} {w : Int} :
      (i, j, w) ∈ E → MidPath E 0 i j w
  | mono {k i j : Nat} {c : Int} :
      MidPath E k i j c → MidPath E (k + 1) i j c
  | split {k i j m : Nat} {c₁ c₂ : Int} :
      MidPath E k i m c₁ → MidPath E k m j c₂ → m < k →
      MidPath E k i j (c₁ + c₂)

theorem MidPath.mono_le {E : List Edge} {k k' i j : Nat}
    {c : Int} (h : MidPath E k i j c) (hkk : k ≤ k') :
    MidPath E k' i j c := by
  obtain ⟨t, rfl⟩ := Nat.le.dest hkk
  induction t with
  | zero => simpa using h
  | succ t ih =>
      rw [show k + (t + 1) = (k + t) + 1 from by omega]
      exact MidPath.mono (ih (Nat.le_add_right k t))

theorem MidPath.toWPath {E : List Edge} {k i j : Nat}
    {c : Int} (h : MidPath E k i j c) :
    ∃ len, WPath E i j c len := by
  induction h with
  | refl => exact ⟨0, WPath.refl _⟩
  | edge he =>
      exact ⟨1, by simpa using WPath.step (WPath.refl _) he⟩
  | mono _ ih => exact ih
  | split _ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, h₁⟩ := ih₁
      obtain ⟨k₂, h₂⟩ := ih₂
      exact ⟨k₁ + k₂, h₁.append h₂⟩

/-- Every walk whose edges stay below `n` is a `MidPath`
    through intermediates `< n` (for a start below `n`):
    append one edge at a time, splitting at its tail. -/
theorem midPath_of_wpath {E : List Edge} {n : Nat}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) :
    ∀ {i j : Nat} {c : Int} {k : Nat},
      WPath E i j c k → i < n → MidPath E n i j c := by
  intro i j c k h
  induction h with
  | refl => intro _; exact MidPath.refl n _
  | step hpath he ih =>
      intro hi
      rename_i b c' cost kk w
      have hb : b < n := (hE _ he).1
      have h1 : MidPath E n _ b cost := ih hi
      have h2 : MidPath E n b c' w :=
        (MidPath.edge he).mono_le (Nat.zero_le n)
      have h := MidPath.split h1 h2 hb
      simpa using h

theorem fw_achievable {E : List Edge} :
    ∀ (k i j : Nat) (z : Int),
      fw E k i j = some z → MidPath E k i j z := by
  intro k
  induction k with
  | zero =>
      intro i j z h
      simp only [fw] at h
      rcases minOpt_eq_some h with h' | h'
      · by_cases hij : i = j
        · rw [ite_eq_left hij] at h'
          injection h' with h'
          rw [← hij, ← h']
          exact MidPath.refl 0 i
        · rw [ite_eq_right hij] at h'
          simp at h'
      · exact MidPath.edge (directMin_some h')
  | succ k ih =>
      intro i j z h
      simp only [fw] at h
      rcases minOpt_eq_some h with h' | h'
      · exact (ih i j z h').mono_le (Nat.le_succ k)
      · cases h1 : fw E k i k with
        | none => simp [h1] at h'
        | some a =>
            cases h2 : fw E k k j with
            | none => simp [h1, h2] at h'
            | some b =>
                simp only [h1, h2, Option.bind_some,
                  Option.map_some, Option.some.injEq] at h'
                rw [← h']
                exact MidPath.split
                  ((ih i k a h1).mono_le (Nat.le_succ k))
                  ((ih k j b h2).mono_le (Nat.le_succ k))
                  (Nat.lt_succ_self k)

/-- Allowing one more intermediate never raises an entry. -/
theorem fw_succ_le {E : List Edge} {k i j : Nat} {z : Int}
    (h : fw E k i j = some z) :
    ∃ z', fw E (k + 1) i j = some z' ∧ z' ≤ z := by
  simp only [fw]
  rw [h]
  exact minOpt_le_left

theorem fw_mono_le {E : List Edge} {k k' i j : Nat}
    {z : Int} (h : fw E k i j = some z) (hkk : k ≤ k') :
    ∃ z', fw E k' i j = some z' ∧ z' ≤ z := by
  obtain ⟨t, rfl⟩ := Nat.le.dest hkk
  induction t with
  | zero => exact ⟨z, h, Int.le_refl z⟩
  | succ t ih =>
      obtain ⟨z', hz', hle⟩ := ih (Nat.le_add_right k t)
      obtain ⟨z'', hz'', hle'⟩ := fw_succ_le hz'
      exact ⟨z'', by
        rwa [show k + (t + 1) = (k + t) + 1 from by omega],
        by omega⟩

/-- The diagonal is always finite and at most `0` (the
    empty walk). -/
theorem fw_diag_le_zero {E : List Edge} :
    ∀ (k i : Nat), ∃ z, fw E k i i = some z ∧ z ≤ 0 := by
  intro k
  induction k with
  | zero =>
      intro i
      simp only [fw]
      exact minOpt_le_left
  | succ k ih =>
      intro i
      obtain ⟨z, hz, hle⟩ := ih i
      obtain ⟨z', hz', hle'⟩ := fw_succ_le hz
      exact ⟨z', hz', by omega⟩

/-- No negative diagonal at level `k`. -/
def DiagNonneg (E : List Edge) (k : Nat) : Prop :=
  ∀ x z, fw E k x x = some z → 0 ≤ z

theorem diagNonneg_of_le {E : List Edge} {k K : Nat}
    (h : DiagNonneg E K) (hk : k ≤ K) : DiagNonneg E k := by
  intro x z hz
  obtain ⟨z', hz', hle⟩ := fw_mono_le hz hk
  have := h x z' hz'
  omega

/-- One recurrence step, case form: the entry is the old
    entry or a split through the new intermediate `k`. -/
theorem fw_succ_cases {E : List Edge} {k i j : Nat}
    {z : Int} (h : fw E (k + 1) i j = some z) :
    fw E k i j = some z ∨
      ∃ a b, fw E k i k = some a ∧ fw E k k j = some b ∧
        z = a + b := by
  simp only [fw] at h
  rcases minOpt_eq_some h with h' | h'
  · exact Or.inl h'
  · cases h1 : fw E k i k with
    | none => simp [h1] at h'
    | some a =>
        cases h2 : fw E k k j with
        | none => simp [h1, h2] at h'
        | some b =>
            simp only [h1, h2, Option.bind_some,
              Option.map_some, Option.some.injEq] at h'
            exact Or.inr ⟨a, b, rfl, rfl, h'.symm⟩

/-- Bounding one recurrence step from either side. -/
theorem fw_succ_le_of {E : List Edge} {k i j : Nat}
    {B : Int}
    (h : (∃ z, fw E k i j = some z ∧ z ≤ B) ∨
      ∃ a b, fw E k i k = some a ∧ fw E k k j = some b ∧
        a + b ≤ B) :
    ∃ z, fw E (k + 1) i j = some z ∧ z ≤ B := by
  simp only [fw]
  cases h with
  | inl h =>
      obtain ⟨z, hz, hle⟩ := h
      rw [hz]
      obtain ⟨z', hz', hle'⟩ := minOpt_le_left
        (b := (fw E k i k).bind (fun a =>
          (fw E k k j).map (fun b => a + b))) (x := z)
      exact ⟨z', hz', by omega⟩
  | inr h =>
      obtain ⟨a, b, ha, hb, hle⟩ := h
      have hbind : (fw E k i k).bind (fun x =>
          (fw E k k j).map (fun y => x + y)) =
          some (a + b) := by
        rw [ha, hb]; rfl
      rw [hbind]
      obtain ⟨z, hz, hle'⟩ := minOpt_le_right
        (a := fw E k i j) (y := a + b)
      exact ⟨z, hz, by omega⟩

/-- Splitting at an intermediate `m < k` bounds the table,
    provided no diagonal at level `k` is negative (with a
    negative cycle the bound is false: looping through
    intermediates `< k` beats the table, which is what
    the surface diagonal check detects). -/
theorem fw_split_le {E : List Edge} :
    ∀ (k i j m : Nat) (a b : Int),
      DiagNonneg E k → m < k →
      fw E k i m = some a → fw E k m j = some b →
      ∃ z, fw E k i j = some z ∧ z ≤ a + b := by
  intro k
  induction k with
  | zero => intro i j m a b _ hm; omega
  | succ k ih =>
      intro i j m a b hdiag hm h1 h2
      have hdiagk : DiagNonneg E k :=
        diagNonneg_of_le hdiag (Nat.le_succ k)
      by_cases hmk : m = k
      · have h1 : fw E (k + 1) i k = some a := hmk ▸ h1
        have h2 : fw E (k + 1) k j = some b := hmk ▸ h2
        -- Descend both entries to level `k`: splitting
        -- through `k` itself only adds the diagonal.
        obtain ⟨a', ha', hle1⟩ :
            ∃ a', fw E k i k = some a' ∧ a' ≤ a := by
          cases fw_succ_cases h1 with
          | inl h => exact ⟨a, h, Int.le_refl a⟩
          | inr h =>
              obtain ⟨x, y, hx, hy, rfl⟩ := h
              have hy0 : 0 ≤ y := hdiagk k y hy
              exact ⟨x, hx, by omega⟩
        obtain ⟨b', hb', hle2⟩ :
            ∃ b', fw E k k j = some b' ∧ b' ≤ b := by
          cases fw_succ_cases h2 with
          | inl h => exact ⟨b, h, Int.le_refl b⟩
          | inr h =>
              obtain ⟨x, y, hx, hy, rfl⟩ := h
              have hx0 : 0 ≤ x := hdiagk k x hx
              exact ⟨y, hy, by omega⟩
        exact fw_succ_le_of (Or.inr
          ⟨a', b', ha', hb', by omega⟩)
      · have hm' : m < k := by omega
        cases fw_succ_cases h1 with
        | inl h1 =>
            cases fw_succ_cases h2 with
            | inl h2 =>
                obtain ⟨z, hz, hle⟩ :=
                  ih i j m a b hdiagk hm' h1 h2
                exact fw_succ_le_of (Or.inl ⟨z, hz, hle⟩)
            | inr h2 =>
                obtain ⟨x, y, hx, hy, rfl⟩ := h2
                obtain ⟨z, hz, hle⟩ :=
                  ih i k m a x hdiagk hm' h1 hx
                exact fw_succ_le_of (Or.inr
                  ⟨z, y, hz, hy, by omega⟩)
        | inr h1 =>
            obtain ⟨x, y, hx, hy, rfl⟩ := h1
            cases fw_succ_cases h2 with
            | inl h2 =>
                obtain ⟨z, hz, hle⟩ :=
                  ih k j m y b hdiagk hm' hy h2
                exact fw_succ_le_of (Or.inr
                  ⟨x, z, hx, hz, by omega⟩)
            | inr h2 =>
                obtain ⟨x', y', hx', hy', rfl⟩ := h2
                obtain ⟨z, hz, hle⟩ :=
                  ih k k m y x' hdiagk hm' hy hx'
                have hz0 : 0 ≤ z := hdiagk k z hz
                exact fw_succ_le_of (Or.inr
                  ⟨x, y', hx, hy', by omega⟩)

theorem fw_le_of_midPath {E : List Edge} {k i j : Nat}
    {c : Int} (hdiag : DiagNonneg E k)
    (h : MidPath E k i j c) :
    ∃ z, fw E k i j = some z ∧ z ≤ c := by
  induction h with
  | refl k i => exact fw_diag_le_zero k i
  | edge he =>
      obtain ⟨z, hz, hle⟩ := directMin_le he
      simp only [fw]
      rw [hz]
      obtain ⟨z', hz', hle'⟩ := minOpt_le_right
      exact ⟨z', hz', by omega⟩
  | mono h ih =>
      obtain ⟨z, hz, hle⟩ := ih (diagNonneg_of_le hdiag
        (Nat.le_succ _))
      obtain ⟨z', hz', hle'⟩ := fw_succ_le hz
      exact ⟨z', hz', by omega⟩
  | split _ _ hm ih₁ ih₂ =>
      obtain ⟨a, ha, hle1⟩ := ih₁ hdiag
      obtain ⟨b, hb, hle2⟩ := ih₂ hdiag
      obtain ⟨z, hz, hle⟩ :=
        fw_split_le _ _ _ _ a b hdiag hm ha hb
      exact ⟨z, hz, by omega⟩

/-- Floyd-Warshall row specification at `k = n`: with all
    endpoints below `n` and no negative diagonal, row `i`
    (for `i < n`) is stable, achievable, optimal at finite
    entries, and `none` exactly when unreachable. -/
theorem fw_spec {E : List Edge} {n i : Nat}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) (hi : i < n)
    (hdiag : DiagNonneg E n) :
    Stable E (fw E n i) ∧ Achievable E i (fw E n i) ∧
    (∀ v z, fw E n i v = some z →
      ∀ c k, WPath E i v c k → z ≤ c) ∧
    (∀ v, fw E n i v = none ↔ ∀ c k, ¬ WPath E i v c k) := by
  have hach : Achievable E i (fw E n i) := by
    intro v z hz
    exact (fw_achievable n i v z hz).toWPath
  refine ⟨?_, hach, ?_, ?_⟩
  · intro e he x hx
    have hmid : MidPath E n i e.1 x := fw_achievable n i e.1 x hx
    have he' : (e.1, e.2.1, e.2.2) ∈ E := by
      obtain ⟨a, b, w⟩ := e
      exact he
    have hedge : MidPath E n e.1 e.2.1 e.2.2 :=
      (MidPath.edge he').mono_le (Nat.zero_le n)
    obtain ⟨z, hz, hle⟩ := fw_le_of_midPath hdiag
      (MidPath.split hmid hedge (hE e he).1)
    exact ⟨z, hz, hle⟩
  · intro v z hz c k hpath
    obtain ⟨z', hz', hle⟩ := fw_le_of_midPath hdiag
      (midPath_of_wpath hE hpath hi)
    rw [hz] at hz'
    injection hz' with hz'
    omega
  · intro v
    constructor
    · intro hz c k hpath
      obtain ⟨z, hz', -⟩ := fw_le_of_midPath hdiag
        (midPath_of_wpath hE hpath hi)
      rw [hz] at hz'
      simp at hz'
    · intro hpath
      cases hz : fw E n i v with
      | none => rfl
      | some z =>
          obtain ⟨k, hk⟩ := hach v z hz
          exact absurd hk (hpath z k)

/-- A negative diagonal entry is a negative closed walk:
    the surface's `none` answer is sound. -/
theorem fw_diag_neg {E : List Edge} {n i : Nat} {z : Int}
    (h : fw E n i i = some z) (_hz : z < 0) :
    ∃ k, WPath E i i z k := by
  exact (fw_achievable n i i z h).toWPath

/-- A negative closed walk below `n` forces some diagonal
    entry negative: the surface's `none` answer is
    complete.  Otherwise every row would be optimal
    (`fw_spec`), bounding the iterated cycle below. -/
theorem fw_diag_neg_of_negCycle {E : List Edge} {n u : Nat}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) (hu : u < n)
    {cyc : Int} {k₂ : Nat} (hcyc : WPath E u u cyc k₂)
    (hneg : cyc < 0) :
    ∃ x z, x < n ∧ fw E n x x = some z ∧ z < 0 := by
  by_cases hdiag : DiagNonneg E n
  · exfalso
    obtain ⟨-, -, hopt, -⟩ := fw_spec hE hu hdiag
    obtain ⟨z, hz, -⟩ := fw_diag_le_zero n u
    obtain ⟨m, hm⟩ := exists_iter_lt (c₁ := 0) (B := z) hneg
    have hpath := path_iter_cycle (WPath.refl u) hcyc m
    have hle := hopt u z hz _ _ hpath
    omega
  · -- Some diagonal entry is negative.
    obtain ⟨x, z, hz, hzneg⟩ :
        ∃ x z, fw E n x x = some z ∧ z < 0 := by
      refine Classical.byContradiction (fun hcon => hdiag ?_)
      intro x z hz
      by_cases hz0 : 0 ≤ z
      · exact hz0
      · exfalso
        exact hcon ⟨x, z, hz, by omega⟩
    by_cases hx : x < n
    · exact ⟨x, z, hx, hz, hzneg⟩
    · exfalso
      -- Above `n` the diagonal is the empty walk or a
      -- self-loop, and self-loops stay below `n`.
      obtain ⟨k, hk⟩ := fw_diag_neg hz hzneg
      cases hk with
      | refl => omega
      | step hpath he =>
          have hxn := (hE _ he).2
          dsimp only at hxn
          omega

-- Golden graph from `AlgoSP`: row 0 is [0, 3, 1, 4, none].
example : fw goldenEdges 5 0 3 = some 4 := by decide
example : fw goldenEdges 5 0 1 = some 3 := by decide
example : fw goldenEdges 5 0 4 = none := by decide
example : fw goldenEdges 5 2 3 = some 3 := by decide

end AlgoFloyd

/- ── Algo stdlib model: A* frontier process ──────────────────

   The `AlgoSP` section above proved the A* specification
   corollary (`astar_spec`) with the heap frontier and
   parent reconstruction unmodelled.  This section models
   the frontier process.  Correspondence with `graph_astar`
   in library/algo/algo.xh: the surface keeps `g` scores
   (`-1` = unreached), a parallel-array binary heap of
   `(f = g + heuristic, node)` entries (ties by smaller
   node id), pops the smallest `f`, skips stale entries,
   returns the reconstructed path when the goal is popped,
   and relaxes the popped node's row, pushing improved
   entries.  The model abstracts the heap to extract-min
   over frontier entries keyed by `f` (heap layout is the
   `AlgoHeapArr` invariant; tie discipline and the exact
   returned path are pinned by
   tests/formal/check_algo_linkage.py), relaxes exactly
   the settled node's row (`relaxRow` from `AlgoDijkstra`),
   and settles nodes in `f` order until the frontier
   empties rather than stopping at the goal pop -- the
   goal's `g` is already optimal when it is settled
   (`astarInv_step`), which is the fact the surface's
   early stop relies on.  Parent pointers and path
   reconstruction are not modelled; achievability of the
   goal entry is the existence of an optimal walk.

   Honest scope: the surface contract is an admissible
   heuristic, under which a settled node can later improve
   and be re-expanded (the surface has no closed set).
   This model settles each node once, which is correct
   under the stronger consistent-heuristic hypothesis
   (`Consistent`: `h u ≤ w + h v` on every edge, the
   hypothesis under which Hart/Nilsson/Raphael's A* is
   label-setting); admissible-but-inconsistent
   re-expansion is modelled separately in
   `AlgoAStarReopen` below.  Consistent heuristics are admissible
   when `h goal ≤ 0` (`admissible_of_consistent`), and
   heuristic `0` is consistent under non-negative weights
   -- Dijkstra, as documented on the surface.  The named
   panics (negative weight, out-of-range node, wrong-length
   heuristic) are validity hypotheses.

   Proved for every edge list with non-negative weights
   and every consistent heuristic: the Dijkstra invariant
   (`DijkInv`) is preserved by every extract-min-by-`f`
   step, the extracted node is optimal (first-exit edge
   of any walk to it, consistency bounding the heuristic
   along the remaining walk), and the final table is
   stable, achievable, optimal and non-negative at finite
   entries, `none` exactly at unreachable nodes
   (`astar_process_spec`); in particular a reached goal
   entry is an achievable optimal cost and an unreached
   goal means no walk exists.  Sources: Hart, Nilsson &
   Raphael, "A formal basis for the heuristic
   determination of minimum cost paths", IEEE Transactions
   on Systems Science and Cybernetics 4(2), 1968;
   Dijkstra, Numerische Mathematik 1, 1959; Williams,
   "Algorithm 232: Heapsort", CACM 7(6), 1964.  The model
   and proofs are this project's own. -/

namespace AlgoAStar

open AlgoSP AlgoDijkstra

/-- Consistent heuristic: `h` never drops by more than an
    edge's weight along that edge. -/
def Consistent (E : List Edge) (h : Nat → Int) : Prop :=
  ∀ e ∈ E, h e.1 ≤ e.2.2 + h e.2.1

/-- Consistency bounds the heuristic along any walk. -/
theorem consistent_le_path {E : List Edge} {h : Nat → Int}
    (hcon : Consistent E h) :
    ∀ {a b : Nat} {c : Int} {k : Nat},
      WPath E a b c k → h a ≤ c + h b := by
  intro a b c k hpath
  induction hpath with
  | refl => simp
  | step hpath he ih =>
      rename_i b' c' cost kk w
      have hstep := hcon _ he
      dsimp only at hstep
      omega

/-- A consistent heuristic with `h goal ≤ 0` is admissible
    in the `AlgoSP` sense. -/
theorem admissible_of_consistent {E : List Edge}
    {h : Nat → Int} {goal : Nat}
    (hcon : Consistent E h) (hgoal : h goal ≤ 0) :
    Admissible E h goal := by
  intro v c k hpath
  have := consistent_le_path hcon hpath
  omega

theorem consistent_zero {E : List Edge}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2) :
    Consistent E (fun _ => 0) := by
  intro e he
  simp only []
  have := hnn e he
  omega

/-- Frontier entries keyed by `f = g + h`. -/
def frontierEntriesF (d : Nat → Option Int) (h : Nat → Int)
    (N S : List Nat) : List (Int × Nat) :=
  N.filterMap (fun v =>
    if v ∈ S then none else (d v).map (fun z => (z + h v, v)))

theorem mem_frontierEntriesF {d : Nat → Option Int}
    {h : Nat → Int} {N S : List Nat} {f : Int} {v : Nat} :
    (f, v) ∈ frontierEntriesF d h N S ↔
      v ∈ N ∧ v ∉ S ∧ ∃ z, d v = some z ∧ f = z + h v := by
  simp only [frontierEntriesF, List.mem_filterMap]
  constructor
  · rintro ⟨x, hxN, hx⟩
    by_cases hxS : x ∈ S
    · rw [ite_eq_left hxS] at hx; simp at hx
    · rw [ite_eq_right hxS] at hx
      cases hd : d x with
      | none => simp [hd] at hx
      | some z =>
          simp only [hd, Option.map_some] at hx
          injection hx with hx
          injection hx with hf hv
          exact ⟨hv ▸ hxN, hv ▸ hxS, z, by rw [← hv, hd],
            by rw [← hf, hv]⟩
  · rintro ⟨hvN, hvS, z, hd, rfl⟩
    exact ⟨v, hvN, by rw [ite_eq_right hvS, hd]; rfl⟩

/-- One extract-min-by-`f` step preserves the Dijkstra
    invariant; the extracted node is settled optimally.
    This is the step the surface's goal pop relies on. -/
theorem astarInv_step {E : List Edge} {s : Nat}
    {h : Nat → Int} {S : List Nat}
    {d : Nat → Option Int} {du : Int} {u : Nat}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2) (hcon : Consistent E h)
    (hInv : DijkInv E s S d)
    (huN : u ∈ nodeList E s) (huS : u ∉ S)
    (hdu : d u = some du)
    (hmin : ∀ v ∈ nodeList E s, v ∉ S → ∀ z,
      d v = some z → du + h u ≤ z + h v) :
    DijkInv E s (u :: S) (relaxRow E d u) := by
  obtain ⟨hSnd, hds, hach, hsettled, hfrontier, hSN⟩ := hInv
  have hach' : Achievable E s (relaxRow E d u) :=
    relaxRow_achievable hach
  have huopt : ∀ c k, WPath E s u c k → du ≤ c := by
    intro c k hpath
    by_cases hsS : s ∈ S
    · obtain ⟨a, b, w, ca, cb, ka, kb, haS, hbS, he, hpa,
        hpb, hc⟩ := path_first_unsettled hsS hpath huS
      obtain ⟨za, hda, haopt⟩ := hsettled a haS
      obtain ⟨yb, hdb, hyb⟩ := hfrontier a haS za hda
        (a, b, w) he rfl
      have hbN : b ∈ nodeList E s :=
        mem_nodeList.mpr (Or.inr ⟨(a, b, w), he,
          Or.inr rfl⟩)
      have hminb : du + h u ≤ yb + h b :=
        hmin b hbN hbS yb hdb
      have hh : h b ≤ cb + h u :=
        consistent_le_path hcon hpb
      have hca : za ≤ ca := haopt ca ka hpa
      dsimp only at hyb
      omega
    · have hmins : du + h u ≤ 0 + h s :=
        hmin s (mem_nodeList.mpr (Or.inl rfl)) hsS 0 hds
      have hh : h s ≤ c + h u :=
        consistent_le_path hcon hpath
      omega
  have hd'u : relaxRow E d u u = some du :=
    relaxRow_eq_of_optimal hach hdu huopt
  refine ⟨List.nodup_cons.mpr ⟨huS, hSnd⟩, ?_, hach', ?_,
    ?_, ?_⟩
  · exact relaxRow_eq_of_optimal hach hds
      (fun c k hpath => path_cost_nonneg hnn hpath)
  · intro v hv
    cases hv with
    | head => exact ⟨du, hd'u, huopt⟩
    | tail _ hv =>
        obtain ⟨z, hdv, hvopt⟩ := hsettled v hv
        exact ⟨z, relaxRow_eq_of_optimal hach hdv hvopt,
          hvopt⟩
  · intro a ha z hda e he hea
    cases ha with
    | head =>
        have hduz : du = z :=
          Option.some.inj (hd'u.symm.trans hda)
        have heF : e ∈ E.filter (fun e => decide (e.1 = u)) :=
          List.mem_filter.mpr ⟨he, by simp [hea]⟩
        obtain ⟨y, hy, hle⟩ := foldl_relax_edge_le
          (E.filter (fun e => decide (e.1 = u))) d du heF
          (by rw [hea]; exact hdu)
        exact ⟨y, hy, by omega⟩
    | tail _ ha =>
        obtain ⟨za, hdza, haopt⟩ := hsettled a ha
        have hd'a : relaxRow E d u a = some za :=
          relaxRow_eq_of_optimal hach hdza haopt
        have hz : z = za :=
          (Option.some.inj (hd'a.symm.trans hda)).symm
        obtain ⟨y, hdy, hy⟩ := hfrontier a ha za hdza e he hea
        obtain ⟨y', hy', hle⟩ := relaxRow_le hdy
        exact ⟨y', hy', by omega⟩
  · intro v hv
    cases hv with
    | head => exact huN
    | tail _ hv => exact hSN v hv

/-- The A* process: extract the cheapest `f` frontier
    entry, settle its node, relax its row. -/
def astarFrom (E : List Edge) (h : Nat → Int)
    (N : List Nat) :
    Nat → List Nat → (Nat → Option Int) →
    List Nat × (Nat → Option Int)
  | 0, S, d => (S, d)
  | fuel + 1, S, d =>
      match minEntry (frontierEntriesF d h N S) with
      | none => (S, d)
      | some p =>
          astarFrom E h N fuel (p.2 :: S) (relaxRow E d p.2)

theorem astarFrom_invariant {E : List Edge} {s : Nat}
    {h : Nat → Int}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2) (hcon : Consistent E h) :
    ∀ (fuel : Nat) (S : List Nat) (d : Nat → Option Int),
      DijkInv E s S d →
      DijkInv E s (astarFrom E h (nodeList E s) fuel S d).1
        (astarFrom E h (nodeList E s) fuel S d).2 ∧
      (frontierEntriesF
          (astarFrom E h (nodeList E s) fuel S d).2 h
          (nodeList E s)
          (astarFrom E h (nodeList E s) fuel S d).1 = [] ∨
        (astarFrom E h (nodeList E s) fuel S d).1.length =
          S.length + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro S d hInv
      exact ⟨hInv, Or.inr (by simp [astarFrom])⟩
  | succ fuel ih =>
      intro S d hInv
      cases hm : minEntry
          (frontierEntriesF d h (nodeList E s) S) with
      | none =>
          have hstop : astarFrom E h (nodeList E s)
              (fuel + 1) S d = (S, d) := by
            simp [astarFrom, hm]
          rw [hstop]
          exact ⟨hInv, Or.inl (minEntry_none_iff.mp hm)⟩
      | some p =>
          obtain ⟨f, u⟩ := p
          have hstep : astarFrom E h (nodeList E s)
              (fuel + 1) S d =
              astarFrom E h (nodeList E s) fuel (u :: S)
                (relaxRow E d u) := by
            simp [astarFrom, hm]
          have hmem := mem_frontierEntriesF.mp
            (minEntry_mem hm)
          obtain ⟨huN, huS, du, hdu, hf⟩ := hmem
          have hmin : ∀ v ∈ nodeList E s, v ∉ S → ∀ z,
              d v = some z → du + h u ≤ z + h v := by
            intro v hvN hvS z hdv
            have hle := minEntry_le hm (z + h v, v)
              (mem_frontierEntriesF.mpr
                ⟨hvN, hvS, z, hdv, rfl⟩)
            dsimp only at hle
            omega
          obtain ⟨hInv', hstop⟩ := ih _ _
            (astarInv_step hnn hcon hInv huN huS hdu hmin)
          rw [hstep]
          refine ⟨hInv', ?_⟩
          cases hstop with
          | inl h => exact Or.inl h
          | inr h =>
              refine Or.inr ?_
              simp only [List.length_cons] at h
              omega

/-- The A* process result table from `s`. -/
def astar (E : List Edge) (h : Nat → Int) (s : Nat) :
    Nat → Option Int :=
  (astarFrom E h (nodeList E s)
    ((nodeList E s).length + 1) [] (init s)).2

/-- A* process correctness under a consistent heuristic:
    the final table is stable, achievable, optimal and
    non-negative at finite entries, `none` exactly at
    unreachable nodes.  A reached goal entry is therefore
    an achievable optimal cost -- the cost of the path the
    surface reconstructs -- and `none` at the goal means
    no walk exists. -/
theorem astar_process_spec {E : List Edge} {s : Nat}
    {h : Nat → Int}
    (hnn : ∀ e ∈ E, 0 ≤ e.2.2) (hcon : Consistent E h) :
    Stable E (astar E h s) ∧ Achievable E s (astar E h s) ∧
    (∀ v z, astar E h s v = some z →
      0 ≤ z ∧ ∀ c k, WPath E s v c k → z ≤ c) ∧
    (∀ v, astar E h s v = none ↔
      ∀ c k, ¬ WPath E s v c k) := by
  obtain ⟨hInv, hstop⟩ := astarFrom_invariant hnn hcon
    ((nodeList E s).length + 1) [] (init s)
    (dijkInv_init E s)
  obtain ⟨hSnd, hds, hach, hsettled, hfrontier, hSN⟩ := hInv
  have hstop' : frontierEntriesF (astar E h s) h
      (nodeList E s)
      (astarFrom E h (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1 = [] := by
    cases hstop with
    | inl hstop => exact hstop
    | inr hlen =>
        exfalso
        have hSle :
            (astarFrom E h (nodeList E s)
              ((nodeList E s).length + 1) [] (init s)).1.length
              ≤ (nodeList E s).length :=
          List.Nodup.length_le_of_subset hSnd hSN
        simp only [List.length_nil] at hlen
        omega
  have hsS : s ∈ (astarFrom E h (nodeList E s)
      ((nodeList E s).length + 1) [] (init s)).1 := by
    by_cases hsS : s ∈ (astarFrom E h (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1
    · exact hsS
    · exfalso
      have hmem : (0 + h s, s) ∈
          frontierEntriesF (astar E h s) h (nodeList E s)
          (astarFrom E h (nodeList E s)
            ((nodeList E s).length + 1) [] (init s)).1 :=
        mem_frontierEntriesF.mpr
          ⟨mem_nodeList.mpr (Or.inl rfl), hsS, 0, hds, rfl⟩
      rw [hstop'] at hmem
      simp at hmem
  have hnone_of_unsettled : ∀ v,
      v ∉ (astarFrom E h (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1 →
      astar E h s v = none := by
    intro v hvS
    cases hdv : astar E h s v with
    | none => rfl
    | some z =>
        exfalso
        obtain ⟨k, hk⟩ := hach v z hdv
        have hvN : v ∈ nodeList E s := by
          cases hk with
          | refl => exact mem_nodeList.mpr (Or.inl rfl)
          | step _ he =>
              exact mem_nodeList.mpr
                (Or.inr ⟨_, he, Or.inr rfl⟩)
        have hmem : (z + h v, v) ∈
            frontierEntriesF (astar E h s) h (nodeList E s)
            (astarFrom E h (nodeList E s)
              ((nodeList E s).length + 1) [] (init s)).1 :=
          mem_frontierEntriesF.mpr ⟨hvN, hvS, z, hdv, rfl⟩
        rw [hstop'] at hmem
        simp at hmem
  refine ⟨?_, hach, ?_, ?_⟩
  · intro e he x hx
    by_cases haS : e.1 ∈ (astarFrom E h (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1
    · exact hfrontier e.1 haS x hx e he rfl
    · rw [hnone_of_unsettled e.1 haS] at hx
      simp at hx
  · intro v z hdv
    by_cases hvS : v ∈ (astarFrom E h (nodeList E s)
        ((nodeList E s).length + 1) [] (init s)).1
    · obtain ⟨z', hdv', hvopt⟩ := hsettled v hvS
      have hdv'' : astar E h s v = some z' := hdv'
      rw [hdv] at hdv''
      injection hdv'' with hdv''
      subst hdv''
      obtain ⟨k, hk⟩ := hach v z hdv
      exact ⟨path_cost_nonneg hnn hk, hvopt⟩
    · rw [hnone_of_unsettled v hvS] at hdv
      simp at hdv
  · intro v
    constructor
    · intro hdv c k hpath
      by_cases hvS : v ∈ (astarFrom E h (nodeList E s)
          ((nodeList E s).length + 1) [] (init s)).1
      · obtain ⟨z, hdv', -⟩ := hsettled v hvS
        have hdv'' : astar E h s v = some z := hdv'
        rw [hdv] at hdv''
        simp at hdv''
      · obtain ⟨a, b, w, ca, cb, ka, kb, haS, hbS, he, hpa,
          hpb, hc⟩ := path_first_unsettled hsS hpath hvS
        obtain ⟨za, hda, -⟩ := hsettled a haS
        obtain ⟨yb, hdb, -⟩ := hfrontier a haS za hda
          (a, b, w) he rfl
        have hdb' : astar E h s b = some yb := hdb
        rw [hnone_of_unsettled b hbS] at hdb'
        simp at hdb'
    · intro hpath
      cases hdv : astar E h s v with
      | none => rfl
      | some z =>
          obtain ⟨k, hk⟩ := hach v z hdv
          exact absurd hk (hpath z k)

-- Golden graph from `AlgoSP`, heuristic [4, 1, 3, 0, 0]
-- (consistent): goal 3 optimal cost 4, node 4 unreachable.
example :
    astar goldenEdges (fun v => [4, 1, 3, 0, 0].getD v 0) 0 3
      = some 4 := by
  decide

example :
    astar goldenEdges (fun _ => 0) 0 3 = some 4 := by
  decide

example :
    astar goldenEdges (fun _ => 0) 0 4 = none := by
  decide

end AlgoAStar

/- ── Algo stdlib model: Bellman-Ford detection converse ──────

   The `AlgoSP` section above proved detection completeness
   (`relaxable_of_negCycle`: a reachable negative cycle
   keeps the table relaxable after every round count) and
   left the converse unmechanized, as it rests on the
   simple-path length bound.  This section proves it.
   Correspondence with `graph_bellman_ford` in
   library/algo/algo.xh: the surface runs at most `n - 1`
   relaxation rounds (early stop on an unchanged round)
   and returns `none` iff one more relaxation is possible
   -- exactly `Relaxable E (bf E s k)` for the `k ≤ n - 1`
   it stopped at.  The model statement: with all endpoints
   below `n` and `s < n`, relaxability after `n - 1`
   rounds implies a negative cycle reachable from `s`
   (`negCycle_of_relaxable_bf`), so the surface returns
   `none` only when a reachable negative cycle exists.
   Together with `relaxable_of_negCycle` the detection
   pass is exact in both directions at the model level;
   the exact surface table and round count stay pinned by
   tests/formal/check_algo_linkage.py.  Out-of-range nodes
   panic by name on the surface; the bound is a hypothesis
   here.

   The proof is the textbook simple-path argument, in this
   project's own form: walks are also represented by their
   node list (`PathN`), a repeated node splits a walk into
   prefix, closed segment and suffix (`pathN_split`), and
   removing closed segments (`pathN_simple`) yields a
   simple walk -- no repeated node, hence at most `n - 1`
   edges below `n` -- of no greater cost, provided every
   closed segment on the walk is non-negative, which is
   exactly the absence of a reachable negative cycle.  A
   relaxable edge after `n - 1` rounds would give a walk
   to its head cheaper than the table entry, and its
   simple shortening is a walk of at most `n - 1` edges
   the table already bounds (`bf_le_of_path_rounds`):
   contradiction.  Sources: Bellman, "On a routing
   problem", Quarterly of Applied Mathematics 16(1),
   1958; Ford, "Network Flow Theory", RAND P-923, 1956.
   The model and proofs are this project's own. -/

namespace AlgoBFConverse

open AlgoSP

/-- A walk by its node list: consecutive nodes joined by
    an edge of `E`, cost the sum of edge weights. -/
inductive PathN (E : List Edge) : List Nat → Int → Prop where
  | single (a : Nat) : PathN E [a] 0
  | cons {a b : Nat} {ns : List Nat} {w c : Int} :
      (a, b, w) ∈ E → PathN E (b :: ns) c →
      PathN E (a :: b :: ns) (w + c)

theorem PathN.toWPath {E : List Edge} :
    ∀ {ns : List Nat} {c : Int}, PathN E ns c →
    ∀ {a b : Nat}, ns.head? = some a → ns.getLast? = some b →
      WPath E a b c (ns.length - 1) := by
  intro ns c h
  induction h with
  | single a =>
      intro x y hx hy
      simp at hx hy
      rw [← hx, ← hy]
      exact WPath.refl a
  | cons he hpath ih =>
      rename_i a b ns w c
      intro x y hx hy
      simp only [List.head?_cons, Option.some.injEq] at hx
      have hlast : (b :: ns).getLast? = some y := by
        cases ns with
        | nil =>
            simp at hy ⊢
            exact hy
        | cons n ns =>
            simp only [List.getLast?_cons_cons] at hy ⊢
            exact hy
      have h1 : WPath E b y c ((b :: ns).length - 1) :=
        ih rfl hlast
      have h2 : WPath E a y (w + c) (1 + ns.length) := by
        have hstep := WPath.step (WPath.refl a) he
        have h := hstep.append h1
        simpa [List.length_cons] using h
      rw [← hx]
      have hlen : (a :: b :: ns).length - 1 = 1 + ns.length := by
        simp only [List.length_cons]
        omega
      rw [hlen]
      exact h2

/-- Appending one edge at the end of a node-list walk. -/
theorem PathN.append_edge {E : List Edge} :
    ∀ {ns : List Nat} {c : Int} {a b : Nat} {w : Int},
      PathN E ns c → ns.getLast? = some a → (a, b, w) ∈ E →
      PathN E (ns ++ [b]) (c + w) := by
  intro ns c a b w h
  induction h with
  | single x =>
      intro hlast he
      simp at hlast
      subst hlast
      simpa using PathN.cons he (PathN.single b)
  | cons he' hpath ih =>
      rename_i a' b' ns' w' c'
      intro hlast he
      have hlast' : (b' :: ns').getLast? = some a := by
        cases ns' with
        | nil =>
            simp at hlast ⊢
            exact hlast
        | cons n ns' =>
            simp only [List.getLast?_cons_cons] at hlast ⊢
            exact hlast
      have h := PathN.cons he' (ih hlast' he)
      have hcost : w' + c' + w = w' + (c' + w) := by omega
      rw [hcost]
      exact h

theorem WPath.toPathN {E : List Edge} :
    ∀ {a b : Nat} {c : Int} {k : Nat}, WPath E a b c k →
      ∃ ns, PathN E ns c ∧ ns.head? = some a ∧
        ns.getLast? = some b ∧ ns.length = k + 1 := by
  intro a b c k h
  induction h with
  | refl => exact ⟨[_], PathN.single _, rfl, rfl, rfl⟩
  | step hpath he ih =>
      rename_i b' c' cost kk w
      obtain ⟨ns, hns, hhead, hlast, hlen⟩ := ih
      refine ⟨ns ++ [c'], hns.append_edge hlast he, ?_, ?_,
        ?_⟩
      · rw [List.head?_append, hhead]
        simp
      · rw [List.getLast?_append]
        simp
      · simp [hlen]

/-- Splitting a node-list walk at a distinguished node
    occurrence `xs ++ a :: ms`. -/
theorem PathN.split_append {E : List Edge} :
    ∀ (xs : List Nat) (a : Nat) (ms : List Nat) (c : Int),
      PathN E (xs ++ a :: ms) c →
      ∃ c₁ c₂, PathN E (xs ++ [a]) c₁ ∧ PathN E (a :: ms) c₂ ∧
        c = c₁ + c₂ := by
  intro xs
  induction xs with
  | nil =>
      intro a ms c h
      exact ⟨0, c, PathN.single a, h, by simp⟩
  | cons x xs ih =>
      intro a ms c h
      cases xs with
      | nil =>
          simp only [List.cons_append, List.nil_append] at h
          cases h with
          | cons he hpath =>
              exact ⟨_, _, PathN.cons he (PathN.single a),
                hpath, by omega⟩
      | cons y ys =>
          cases h with
          | cons he hpath =>
              obtain ⟨c₁, c₂, h1, h2, hc⟩ := ih a ms _ hpath
              exact ⟨_, c₂, PathN.cons he h1, h2, by omega⟩

/-- Appending two node-list walks at a shared node. -/
theorem PathN.append {E : List Edge} :
    ∀ {ns : List Nat} {c₁ : Int} {a : Nat} {ms : List Nat}
      {c₂ : Int},
      PathN E ns c₁ → ns.getLast? = some a →
      PathN E (a :: ms) c₂ → PathN E (ns ++ ms) (c₁ + c₂) := by
  intro ns c₁ a ms c₂ h1
  induction h1 with
  | single x =>
      intro hlast h2
      simp at hlast
      subst hlast
      simpa using h2
  | cons he hpath ih =>
      rename_i a' b' ns' w' c'
      intro hlast h2
      have hlast' : (b' :: ns').getLast? = some a := by
        cases ns' with
        | nil =>
            simp at hlast ⊢
            exact hlast
        | cons n ns' =>
            simp only [List.getLast?_cons_cons] at hlast ⊢
            exact hlast
      have h := PathN.cons he (ih hlast' h2)
      have hcost : w' + c' + c₂ = w' + (c' + c₂) := by omega
      rw [hcost]
      exact h

theorem mem_split_list {u : Nat} :
    ∀ {ns : List Nat}, u ∈ ns →
      ∃ xs zs, ns = xs ++ u :: zs := by
  intro ns
  induction ns with
  | nil => intro h; simp at h
  | cons x xs ih =>
      intro h
      cases h with
      | head => exact ⟨[], xs, rfl⟩
      | tail _ h =>
          obtain ⟨ys, zs, hsplit⟩ := ih h
          exact ⟨x :: ys, zs, by rw [hsplit]; rfl⟩

theorem repeat_split_list {ns : List Nat} (h : ¬ ns.Nodup) :
    ∃ xs u ys zs, ns = xs ++ u :: ys ++ u :: zs := by
  induction ns with
  | nil => simp at h
  | cons x xs ih =>
      by_cases hx : x ∈ xs
      · obtain ⟨ys, zs, hsplit⟩ := mem_split_list hx
        exact ⟨[], x, ys, zs, by rw [hsplit]; rfl⟩
      · have hxs : ¬ xs.Nodup := by
          intro hnd
          exact h (List.nodup_cons.mpr ⟨hx, hnd⟩)
        obtain ⟨ys, u, zs, ws, hsplit⟩ := ih hxs
        exact ⟨x :: ys, u, zs, ws, by rw [hsplit]; rfl⟩

/-- Cycle removal: a node-list walk shortens to a simple
    walk (no repeated node) of no greater cost, same head
    and last node, provided every closed segment at a node
    of the original walk is non-negative. -/
theorem pathN_simple {E : List Edge} {ns0 : List Nat}
    (hclosed : ∀ (u : Nat) (ns : List Nat) (c : Int),
      PathN E ns c → ns.head? = some u →
      ns.getLast? = some u → 2 ≤ ns.length → u ∈ ns0 →
      0 ≤ c) :
    ∀ (m : Nat) (ns : List Nat) (c : Int),
      ns.length ≤ m → PathN E ns c →
      (∀ v ∈ ns, v ∈ ns0) →
      ∃ ns' c', PathN E ns' c' ∧ c' ≤ c ∧ ns'.Nodup ∧
        ns'.head? = ns.head? ∧ ns'.getLast? = ns.getLast? ∧
        ∀ v ∈ ns', v ∈ ns0 := by
  intro m
  induction m with
  | zero =>
      intro ns c hlen hpath hsub
      cases hpath with
      | single a =>
          exact ⟨[a], 0, PathN.single a, Int.le_refl 0,
            by simp, rfl, rfl, fun v hv => hsub v hv⟩
      | cons he hpath =>
          simp [List.length_cons] at hlen
  | succ m ih =>
      intro ns c hlen hpath hsub
      by_cases hnd : ns.Nodup
      · exact ⟨ns, c, hpath, Int.le_refl c, hnd, rfl, rfl,
          hsub⟩
      · obtain ⟨xs, u, ys, zs, hsplit⟩ :=
          repeat_split_list hnd
        subst hsplit
        have hpath' : PathN E (xs ++ u :: (ys ++ u :: zs)) c := by
          simpa [List.append_assoc] using hpath
        obtain ⟨c₁, c₂₃, h1, h23, hc⟩ :=
          PathN.split_append xs u (ys ++ u :: zs) c hpath'
        obtain ⟨c₂, c₃, h2, h3, hc23⟩ :=
          PathN.split_append (u :: ys) u zs c₂₃ h23
        have hseg_cost : 0 ≤ c₂ := by
          apply hclosed u ((u :: ys) ++ [u]) c₂ h2
          · simp
          · rw [List.getLast?_append]
            simp
          · simp [List.length_append]
          · exact hsub u (by
              simp [List.mem_append])
        have hshort : PathN E (xs ++ u :: zs) (c₁ + c₃) := by
          have h := h1.append (by
            rw [List.getLast?_append]
            simp) h3
          rwa [List.append_assoc] at h
          -- `(xs ++ [u]) ++ zs = xs ++ u :: zs`
        have hlen' : (xs ++ u :: zs).length ≤ m := by
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega
        obtain ⟨ns', c', hpath', hle, hnd', hhead, hlast,
          hsub'⟩ := ih (xs ++ u :: zs) (c₁ + c₃) hlen'
          hshort (fun v hv => hsub v (by
            simp only [List.mem_append, List.mem_cons] at hv ⊢
            rcases hv with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)))
        refine ⟨ns', c', hpath', by omega, hnd', ?_, ?_,
          hsub'⟩
        · rw [hhead]
          cases xs with
          | nil => rfl
          | cons x xs => rfl
        · rw [hlast]
          have hgl : ∀ l : List Nat,
              (l ++ u :: zs).getLast? = (u :: zs).getLast? := by
            intro l
            rw [List.getLast?_append]
            cases h : (u :: zs).getLast? with
            | none => cases zs <;> simp at h
            | some x => simp
          rw [hgl xs]
          simpa [List.append_assoc] using
            (hgl (xs ++ u :: ys)).symm

/-- Nodes of a walk below a bound: the head by hypothesis,
    every other node an edge endpoint. -/
theorem PathN.nodes_lt {E : List Edge} {n : Nat}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) :
    ∀ {ns : List Nat} {c : Int} {a : Nat},
      PathN E ns c → ns.head? = some a → a < n →
      ∀ v ∈ ns, v < n := by
  intro ns c a h
  induction h generalizing a with
  | single x =>
      intro hhead ha v hv
      simp at hhead hv
      omega
  | cons he hpath ih =>
      rename_i a' b' ns' w' c'
      intro hhead ha v hv
      simp only [List.head?_cons, Option.some.injEq] at hhead
      cases hv with
      | head => omega
      | tail _ hv =>
          have hb : b' < n := (hE _ he).2
          have hhead' : (b' :: ns').head? = some b' := rfl
          exact ih hhead' hb v hv

/-- Bellman-Ford detection converse: relaxability after
    `n - 1` rounds implies a negative cycle reachable from
    the start. -/
theorem negCycle_of_relaxable_bf {E : List Edge} {n s : Nat}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) (hs : s < n)
    (hrel : Relaxable E (bf E s (n - 1))) :
    NegCycleFrom E s := by
  refine Classical.byContradiction (fun hno => ?_)
  obtain ⟨e, he, x, hdx, hlt⟩ := hrel
  obtain ⟨a, b, w⟩ := e
  dsimp only at hdx hlt
  obtain ⟨k, hk⟩ := bf_achievable E s (n - 1) a x hdx
  obtain ⟨ns, hns, hhead, hlast, -⟩ := WPath.toPathN hk
  -- The walk to `b` through the relaxable edge.
  have hwalk : PathN E (ns ++ [b]) (x + w) :=
    hns.append_edge hlast he
  have hclosed : ∀ (u : Nat) (ms : List Nat) (c : Int),
      PathN E ms c → ms.head? = some u →
      ms.getLast? = some u → 2 ≤ ms.length →
      u ∈ ns ++ [b] → 0 ≤ c := by
    intro u ms c hms hhead' hlast' hlen hu
    by_cases hc : 0 ≤ c
    · exact hc
    · exfalso
      apply hno
      -- Prefix of the original walk reaches `u`.
      have hu_ns : u ∈ ns ∨ u = b := by
        simp only [List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        exact hu
      obtain ⟨c₁, k₁, hreach⟩ :
          ∃ c₁ k₁, WPath E s u c₁ k₁ := by
        cases hu_ns with
        | inl hu_ns =>
            obtain ⟨xs, zs, hsplit⟩ := mem_split_list hu_ns
            subst hsplit
            obtain ⟨c₁, c₂, h1, -, -⟩ :=
              PathN.split_append xs u zs x hns
            exact ⟨c₁, _, h1.toWPath (by
              cases xs with
              | nil =>
                  simp at hhead ⊢
                  exact hhead
              | cons x' xs =>
                  simp at hhead ⊢
                  exact hhead) (by
              rw [List.getLast?_append]
              simp)⟩
        | inr hu =>
            rw [hu]
            exact ⟨x + w, k + 1, WPath.step hk he⟩
      have hcyc := hms.toWPath hhead' hlast'
      exact ⟨u, c₁, k₁, c, ms.length - 1, hreach, hcyc,
        by omega⟩
  obtain ⟨ns', c', hpath', hle, hnd', hhead', hlast',
    hsub'⟩ := pathN_simple hclosed (ns ++ [b]).length
    (ns ++ [b]) (x + w) (Nat.le_refl _) hwalk
    (fun v hv => hv)
  have hhead'' : ns'.head? = some s := by
    rw [hhead', List.head?_append, hhead]
    simp
  have hlast'' : ns'.getLast? = some b := by
    rw [hlast', List.getLast?_append]
    simp
  have hlen' : ns'.length ≤ n := by
    have hnodes : ∀ v ∈ ns ++ [b], v < n := by
      intro v hv
      simp only [List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      cases hv with
      | inl hv =>
          exact hns.nodes_lt hE hhead hs v hv
      | inr hv =>
          rw [hv]
          have hb : b < n := (hE (a, b, w) he).2
          exact hb
    have hle := List.Nodup.length_le_of_subset hnd'
      (l₂ := List.range n) (by
        intro v hv
        rw [List.mem_range]
        exact hnodes v (hsub' v hv))
    simpa [List.length_range] using hle
  have hpath_w : WPath E s b c' (ns'.length - 1) :=
    hpath'.toWPath hhead'' hlast''
  have hns'len : 1 ≤ ns'.length := by
    cases ns' with
    | nil => simp at hhead''
    | cons x xs => simp
  obtain ⟨z, hz, hlez⟩ := bf_le_of_path_rounds (m := n - 1) hpath_w
    (by omega)
  have := hlt z hz
  omega

/-- Detection is exact: after `n - 1` rounds the table is
    relaxable iff a negative cycle is reachable from the
    start (forward direction `relaxable_of_negCycle`). -/
theorem relaxable_bf_iff_negCycle {E : List Edge}
    {n s : Nat}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) (hs : s < n) :
    Relaxable E (bf E s (n - 1)) ↔ NegCycleFrom E s :=
  ⟨negCycle_of_relaxable_bf hE hs,
    fun h => relaxable_of_negCycle h (n - 1)⟩

-- Golden graph from `AlgoSP` has no negative cycle: the
-- table after `5 - 1` rounds is not relaxable, by the
-- converse and stability of the golden table.
example : ¬ Relaxable goldenEdges (bf goldenEdges 0 4) := by
  intro hrel
  have hneg := negCycle_of_relaxable_bf
    (n := 5) (s := 0) (by
      intro e he
      simp only [goldenEdges, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide⟩) (by decide) hrel
  obtain ⟨u, c₁, k₁, cyc, k₂, -, hcyc, hneg'⟩ := hneg
  have hnn : ∀ e ∈ goldenEdges, 0 ≤ e.2.2 := by
    intro e he
    simp only [goldenEdges, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  have := path_cost_nonneg hnn hcyc
  omega

end AlgoBFConverse

/-! ## Algo stdlib: heap drain and heap sort ∀-theorems

    The frontier processes (`AlgoDijkstra`, `AlgoAStar`,
    `AlgoPrim`) abstract their heap to an extract-min
    contract.  This section closes that abstraction from
    below for the extraction half: repeatedly popping the
    surface array heap (`AlgoHeapArr.popArr`, the model of
    `heap_pop_dir`) drains it in direction order, for every
    heap and both directions, and heapify-then-drain -- the
    surface `heap_sort` / `heap_sort_desc` shape in
    `library/algo/algo.xh` -- is a sorted permutation of
    every input list.  Each pop returns the root, proved an
    extremum of the whole remaining array
    (`heapArr_root_extremum`), and preserves the layout
    invariant (`popArr_spec`); the drain theorem is the
    induction that composes those two facts, which is
    exactly the extract-min contract the frontier models
    assume, now discharged against the real layout for the
    pop-only (no interleaved push / decrease-key) regime.
    Interleaved push/pop frontier discipline, tie order
    among equal keys, the generic element type (abstracted
    to `Int`) and the `Vec` layout stay pinned by
    `check_algo_linkage.py` (heap drains and `heap_sort` /
    `heap_sort_desc` cases) and the golden heap lines.
    Correctness only; no complexity bound is mechanized,
    and stability is not claimed (the surface documents
    `heap_sort` as not stable).

    Sources: Williams, "Algorithm 232: Heapsort", CACM
    7(6), 1964 (extraction from the heap root yields the
    elements in order); Floyd, "Algorithm 245: Treesort
    3", CACM 7(12), 1964 (bottom-up heap construction,
    the `heapifyDir` half).  The model and proofs are
    this project's own; no code copied. -/

namespace AlgoHeapDrain

open AlgoHeapArr

/-- Drain a heap by repeated surface pop: the model of
    the `while h.len() > 0 { out.push(heap_pop_dir(h)) }`
    loop in `heap_sort` / `heap_sort_desc`, fuelled by
    the element count. -/
def drainDir (largest : Bool) : Nat → List Int → List Int
  | 0, _ => []
  | n + 1, l =>
      match popArr largest l with
      | (some x, rest) => x :: drainDir largest n rest
      | (none, _) => []

theorem drainDir_succ (largest : Bool) (n : Nat) (l : List Int) :
    drainDir largest (n + 1) l =
      match popArr largest l with
      | (some x, rest) => x :: drainDir largest n rest
      | (none, _) => [] := rfl

/-- Draining a heap with at least as much fuel as it has
    elements yields every element exactly once, in
    direction order: pairwise `leDir` (ascending for the
    min-heap reading, descending for the max-heap one),
    a permutation of the heap, same length.  This is the
    extract-min contract, composed over the whole drain. -/
theorem drainDir_spec {largest : Bool} :
    ∀ (fuel : Nat) (l : List Int), l.length ≤ fuel →
      HeapArr largest l →
      List.Pairwise (leDir largest) (drainDir largest fuel l) ∧
        List.Perm (drainDir largest fuel l) l ∧
        (drainDir largest fuel l).length = l.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro l hlen _
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst hl
      exact ⟨List.Pairwise.nil, List.Perm.refl [], rfl⟩
  | succ n ih =>
      intro l hlen hheap
      cases l with
      | nil =>
          have hpop : popArr largest ([] : List Int) = (none, []) :=
            popArr_empty largest
          have hd : drainDir largest (n + 1) ([] : List Int) = [] := by
            simp [drainDir, hpop]
          rw [hd]
          exact ⟨List.Pairwise.nil, List.Perm.refl [], rfl⟩
      | cons y ys =>
          have hlpos : 0 < (y :: ys).length := by simp
          obtain ⟨hheap', hroot, hlen', hperm', hext⟩ :=
            popArr_spec hlpos hheap
          have hd : drainDir largest (n + 1) (y :: ys) =
              getAt (y :: ys) 0 ::
                drainDir largest n (popArr largest (y :: ys)).2 := by
            rw [drainDir_succ, show popArr largest (y :: ys) =
                (some (getAt (y :: ys) 0),
                  (popArr largest (y :: ys)).2) from
              Prod.ext hroot rfl]
          have hrest_len : (popArr largest (y :: ys)).2.length ≤ n := by
            simp only [List.length_cons] at hlen hlen'
            omega
          obtain ⟨hpair, hperm, hlen_d⟩ :=
            ih (popArr largest (y :: ys)).2 hrest_len hheap'
          rw [hd]
          refine ⟨?_, ?_, ?_⟩
          · refine List.Pairwise.cons ?_ hpair
            intro z hz
            have hz_rest : z ∈ (popArr largest (y :: ys)).2 :=
              hperm.subset hz
            have hz_l : z ∈ y :: ys :=
              hperm'.subset (List.mem_append_left _ hz_rest)
            exact hext z hz_l
          · exact (List.Perm.cons _ hperm).trans
              ((perm_cons_append _ _).trans hperm')
          · simp only [List.length_cons, hlen_d]
            simp only [List.length_cons] at hlen'
            omega

/-- The surface `heap_sort` / `heap_sort_desc` shape:
    copy, bottom-up heapify in the chosen direction, then
    drain by repeated pop. -/
def heapSortDir (largest : Bool) (l : List Int) : List Int :=
  drainDir largest l.length (heapifyDir largest l)

/-- Heap sort correctness for every list and both
    directions: the output is pairwise ordered in the
    direction, a permutation of the input, same length. -/
theorem heapSortDir_spec {largest : Bool} {l : List Int} :
    List.Pairwise (leDir largest) (heapSortDir largest l) ∧
      List.Perm (heapSortDir largest l) l ∧
      (heapSortDir largest l).length = l.length := by
  obtain ⟨hheap, hperm_h, hlen_h⟩ := heapifyDir_spec (l := l)
  obtain ⟨hpair, hperm, hlen⟩ :=
    drainDir_spec l.length (heapifyDir largest l)
      (by omega) hheap
  exact ⟨hpair, hperm.trans hperm_h, by unfold heapSortDir; rw [hlen, hlen_h]⟩

/-- `heap_sort` reading (`largest = false`): ascending. -/
theorem heapSort_spec {l : List Int} :
    List.Pairwise (· ≤ ·) (heapSortDir false l) ∧
      List.Perm (heapSortDir false l) l ∧
      (heapSortDir false l).length = l.length := by
  obtain ⟨hpair, hperm, hlen⟩ := heapSortDir_spec (largest := false)
  refine ⟨?_, hperm, hlen⟩
  exact hpair.imp (fun {a b} hab => by simpa [leDir] using hab)

/-- `heap_sort_desc` reading (`largest = true`):
    descending. -/
theorem heapSortDesc_spec {l : List Int} :
    List.Pairwise (fun a b => b ≤ a) (heapSortDir true l) ∧
      List.Perm (heapSortDir true l) l ∧
      (heapSortDir true l).length = l.length := by
  obtain ⟨hpair, hperm, hlen⟩ := heapSortDir_spec (largest := true)
  refine ⟨?_, hperm, hlen⟩
  exact hpair.imp (fun {a b} hab => by simpa [leDir] using hab)

/-- Extract-min, stated as the frontier contract: the
    first drained element of a nonempty heap is an
    extremum of the whole heap, and the remainder of the
    drain is the drain of the popped heap, itself a heap
    with one fewer element. -/
theorem drainDir_cons {largest : Bool} {l : List Int}
    (hl : 0 < l.length) (hheap : HeapArr largest l)
    (fuel : Nat) :
    drainDir largest (fuel + 1) l =
        getAt l 0 :: drainDir largest fuel (popArr largest l).2 ∧
      HeapArr largest (popArr largest l).2 ∧
      (popArr largest l).2.length + 1 = l.length ∧
      (∀ z : Int, z ∈ l → leDir largest (getAt l 0) z) := by
  obtain ⟨hheap', hroot, hlen', -, hext⟩ := popArr_spec hl hheap
  refine ⟨?_, hheap', hlen', hext⟩
  rw [drainDir_succ, show popArr largest l =
      (some (getAt l 0), (popArr largest l).2) from
    Prod.ext hroot rfl]

example : heapSortDir false [5, 1, 4, 1, 3] = [1, 1, 3, 4, 5] := by
  decide
example : heapSortDir true [5, 1, 4, 1, 3] = [5, 4, 3, 1, 1] := by
  decide
example : heapSortDir false ([] : List Int) = [] := by decide
example : heapSortDir true [3] = [3] := by decide
example :
    heapSortDir false [9, 8, 7, 6, 5, 4, 3, 2, 1] =
      [1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
example :
    heapSortDir false [-2, 0, -5, 3, 3] = [-5, -2, 0, 3, 3] := by
  decide
example :
    heapSortDir true [-2, 0, -5, 3, 3] = [3, 3, 0, -2, -5] := by
  decide

end AlgoHeapDrain

/-! ## Algo stdlib: Floyd-Warshall in-place sweep ∀-theorems

    `AlgoFloyd` mechanizes the simultaneous-update
    recurrence `fw E (k+1) i j = minOpt (fw E k i j)
    (fw E k i k + fw E k k j)`.  The surface
    `graph_floyd_warshall` updates one flat table in
    place: for fixed `k` it sweeps `i`, then `j`,
    reading `d[i][k]` (cached per row) and the current
    `d[k][j]`, writing `d[i][j]` -- so a cell read later
    in the same `k` phase may already have been written
    in that phase.  This section proves the aliasing is
    harmless exactly under the condition the diagonal
    check enforces: while `d[k][k]` is not negative
    (`none`, or `some c` with `0 ≤ c`), the `k` row and
    column cannot move during the phase -- relaxing
    `d[i][k]` through `k` adds `d[k][k] ≥ 0`, relaxing
    `d[k][j]` through `k` likewise -- so every in-place
    write computes the simultaneous value, in any cell
    order, repeats included, and a sweep covering every
    cell below `n` lands exactly on `fw E (k+1)` there.
    With a negative diagonal the two can differ, which
    is precisely the case the surface reports as `none`;
    that divergence is not modelled beyond this
    condition.  The flat `Vec` layout, reachability
    side-table and `int` overflow stay pinned by
    `check_algo_linkage.py` Floyd cases and the golden
    Floyd lines.

    Sources: Floyd, "Algorithm 245: Shortest Path",
    CACM 5(6), 1962; Warshall, "A Theorem on Boolean
    Matrices", JACM 9(1), 1962.  The model and proofs
    are this project's own; no code copied. -/

namespace AlgoFloydInPlace

open AlgoSP AlgoFloyd

/-- One simultaneous Floyd step at intermediate `k`
    against table `d`: the right-hand side of the
    `fw E (k+1)` recurrence with `d := fw E k`. -/
def fwStep (k : Nat) (d : Nat → Nat → Option Int)
    (i j : Nat) : Option Int :=
  minOpt (d i j)
    ((d i k).bind (fun a => (d k j).map (fun b => a + b)))

theorem fw_succ_eq_fwStep (E : List Edge) (k i j : Nat) :
    fw E (k + 1) i j = fwStep k (fw E k) i j := rfl

theorem minOpt_none_left (b : Option Int) :
    minOpt none b = b := rfl

theorem minOpt_none_right (x : Int) :
    minOpt (some x) none = some x := rfl

theorem minOpt_some_some (x y : Int) :
    minOpt (some x) (some y) = some (min x y) := rfl

/-- `minOpt` absorption: relaxing an already-relaxed
    entry through the same candidate changes nothing. -/
theorem minOpt_absorb (a b : Option Int) :
    minOpt (minOpt a b) b = minOpt a b := by
  cases a with
  | none => cases b <;> simp [minOpt_none_left, minOpt_some_some]
  | some x =>
      cases b with
      | none => simp [minOpt_none_right]
      | some y => simp [minOpt_some_some]

/-- Relaxing through a non-negative diagonal does not
    move the entry: `minOpt a (a + c) = a` for `0 ≤ c`,
    and likewise with the diagonal on the left. -/
theorem minOpt_add_nonneg_right (a : Option Int) {c : Int}
    (hc : 0 ≤ c) :
    minOpt a (a.map (fun x => x + c)) = a := by
  cases a with
  | none => rfl
  | some x =>
      show minOpt (some x) (some (x + c)) = some x
      rw [minOpt_some_some]
      congr 1
      omega

theorem minOpt_add_nonneg_left (a : Option Int) {c : Int}
    (hc : 0 ≤ c) :
    minOpt a (a.map (fun x => c + x)) = a := by
  cases a with
  | none => rfl
  | some x =>
      show minOpt (some x) (some (c + x)) = some x
      rw [minOpt_some_some]
      congr 1
      omega

/-- The diagonal condition: `d k k` is not negative. -/
def DiagNonneg (k : Nat) (d : Nat → Nat → Option Int) : Prop :=
  ∀ c : Int, d k k = some c → 0 ≤ c

/-- Under a non-negative diagonal, the `k` column is a
    fixed point of the step: `fwStep k d i k = d i k`. -/
theorem fwStep_col {k : Nat} {d : Nat → Nat → Option Int}
    (hdiag : DiagNonneg k d) (i : Nat) :
    fwStep k d i k = d i k := by
  unfold fwStep
  cases hkk : d k k with
  | none =>
      cases d i k <;> simp [hkk, minOpt_none_left, minOpt_none_right]
  | some c =>
      have hc : 0 ≤ c := hdiag c hkk
      cases hik : d i k with
      | none => simp [hkk, hik, minOpt_none_left]
      | some a =>
          simp only [hik, hkk, Option.bind_some, Option.map_some]
          exact minOpt_add_nonneg_right (some a) hc

/-- Under a non-negative diagonal, the `k` row is a
    fixed point of the step: `fwStep k d k j = d k j`. -/
theorem fwStep_row {k : Nat} {d : Nat → Nat → Option Int}
    (hdiag : DiagNonneg k d) (j : Nat) :
    fwStep k d k j = d k j := by
  unfold fwStep
  cases hkk : d k k with
  | none =>
      cases d k j <;> simp [hkk, minOpt_none_left, minOpt_none_right]
  | some c =>
      have hc : 0 ≤ c := hdiag c hkk
      cases hkj : d k j with
      | none => simp [hkk, hkj, minOpt_none_left]
      | some b =>
          simp only [hkj, hkk, Option.bind_some, Option.map_some]
          exact minOpt_add_nonneg_left (some b) hc

/-- One in-place write: set cell `(i, j)` to its step
    value computed from the current table. -/
def fwWrite (k : Nat) (d : Nat → Nat → Option Int)
    (cell : Nat × Nat) : Nat → Nat → Option Int :=
  fun a b =>
    if a = cell.1 ∧ b = cell.2 then fwStep k d cell.1 cell.2
    else d a b

/-- An in-place sweep over a cell list, in list order:
    the surface `i`/`j` loops at fixed `k`, abstracted
    to any order. -/
def fwSweep (k : Nat) (d : Nat → Nat → Option Int) :
    List (Nat × Nat) → Nat → Nat → Option Int
  | [] => d
  | cell :: cells => fwSweep k (fwWrite k d cell) cells

/-- Sweep invariant, for every cell list: under a
    non-negative diagonal of the starting table, every
    cell already swept holds its simultaneous step value
    against the starting table, every unswept cell still
    holds its starting value, and the `k` row/column
    never move.  Stated with the swept set explicit so
    the induction composes. -/
theorem fwSweep_spec {k : Nat} :
    ∀ (cells : List (Nat × Nat)) (d₀ d : Nat → Nat → Option Int)
      (done : List (Nat × Nat)),
      DiagNonneg k d₀ →
      (∀ i j : Nat, d i j =
        if (i, j) ∈ done then fwStep k d₀ i j else d₀ i j) →
      ∀ i j : Nat, fwSweep k d cells i j =
        if (i, j) ∈ done ++ cells then fwStep k d₀ i j
        else d₀ i j := by
  intro cells
  induction cells with
  | nil =>
      intro d₀ d done _ hd i j
      simpa [fwSweep] using hd i j
  | cons cell cells ih =>
      intro d₀ d done hdiag hd i j
      have hrow : ∀ x : Nat, d x k = d₀ x k := by
        intro x
        rw [hd x k]
        by_cases hmem : (x, k) ∈ done
        · rw [ite_eq_left hmem]
          exact fwStep_col hdiag x
        · rw [ite_eq_right hmem]
      have hcol : ∀ x : Nat, d k x = d₀ k x := by
        intro x
        rw [hd k x]
        by_cases hmem : (k, x) ∈ done
        · rw [ite_eq_left hmem]
          exact fwStep_row hdiag x
        · rw [ite_eq_right hmem]
      have hstep_cur : fwStep k d cell.1 cell.2 =
          fwStep k d₀ cell.1 cell.2 := by
        unfold fwStep
        rw [hrow cell.1, hcol cell.2, hd cell.1 cell.2]
        by_cases hmem : (cell.1, cell.2) ∈ done
        · rw [ite_eq_left hmem]
          unfold fwStep
          exact minOpt_absorb _ _
        · rw [ite_eq_right hmem]
      have hd' : ∀ a b : Nat, fwWrite k d cell a b =
          if (a, b) ∈ done ++ [cell] then fwStep k d₀ a b
          else d₀ a b := by
        intro a b
        unfold fwWrite
        by_cases hcell : a = cell.1 ∧ b = cell.2
        · rw [ite_eq_left hcell]
          have hmem : (a, b) ∈ done ++ [cell] := by
            rw [List.mem_append]
            exact Or.inr (by
              simp only [List.mem_cons, List.not_mem_nil,
                or_false]
              exact Prod.ext hcell.1 hcell.2)
          rw [ite_eq_left hmem, hstep_cur]
          rw [← hcell.1, ← hcell.2]
        · rw [ite_eq_right hcell, hd a b]
          by_cases hmem : (a, b) ∈ done
          · have hmem' : (a, b) ∈ done ++ [cell] :=
              List.mem_append_left _ hmem
            rw [ite_eq_left hmem, ite_eq_left hmem']
          · have hmem' : (a, b) ∉ done ++ [cell] := by
              rw [List.mem_append]
              intro h
              cases h with
              | inl h => exact hmem h
              | inr h =>
                  simp only [List.mem_cons, List.not_mem_nil,
                    or_false] at h
                  exact hcell ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
            rw [ite_eq_right hmem, ite_eq_right hmem']
      have := ih d₀ (fwWrite k d cell) (done ++ [cell])
        hdiag hd' i j
      have hmem_eq : (i, j) ∈ (done ++ [cell]) ++ cells ↔
          (i, j) ∈ done ++ cell :: cells := by
        have hcons : [cell] ++ cells = cell :: cells := rfl
        rw [List.append_assoc, hcons]
      show fwSweep k (fwWrite k d cell) cells i j = _
      rw [this]
      by_cases hmem : (i, j) ∈ done ++ cell :: cells
      · rw [ite_eq_left hmem,
          ite_eq_left (hmem_eq.mpr hmem)]
      · rw [ite_eq_right hmem,
          ite_eq_right (fun h => hmem (hmem_eq.mp h))]

/-- The headline aliasing theorem: an in-place sweep at
    intermediate `k` over any cell list, starting from a
    table whose `k` diagonal is not negative, leaves
    every swept cell at its simultaneous-update value
    and every other cell untouched.  Cell order and
    repeats do not matter. -/
theorem fwSweep_eq_simultaneous {k : Nat}
    {d : Nat → Nat → Option Int} (hdiag : DiagNonneg k d)
    (cells : List (Nat × Nat)) (i j : Nat) :
    fwSweep k d cells i j =
      if (i, j) ∈ cells then fwStep k d i j else d i j := by
  have := fwSweep_spec cells d d [] hdiag
    (by intro a b; simp) i j
  simpa using this

/-- Covering form: a sweep visiting every cell below
    `n` (the surface `i`/`j` loops) lands exactly on the
    simultaneous table there. -/
theorem fwSweep_cover {k n : Nat}
    {d : Nat → Nat → Option Int} (hdiag : DiagNonneg k d)
    {cells : List (Nat × Nat)}
    (hcover : ∀ i j : Nat, i < n → j < n → (i, j) ∈ cells)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    fwSweep k d cells i j = fwStep k d i j := by
  rw [fwSweep_eq_simultaneous hdiag cells i j,
    ite_eq_left (hcover i j hi hj)]

/-- Tied to the mechanized recurrence: starting a
    covering in-place sweep from `fw E k`, with the `k`
    diagonal not negative, produces `fw E (k + 1)` at
    every cell below `n`.  So the surface's in-place
    phase and the simultaneous model agree phase by
    phase exactly while no negative diagonal has
    appeared -- the condition under which the surface
    returns a table at all. -/
theorem fwSweep_fw {E : List Edge} {k n : Nat}
    (hdiag : DiagNonneg k (fw E k))
    {cells : List (Nat × Nat)}
    (hcover : ∀ i j : Nat, i < n → j < n → (i, j) ∈ cells)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    fwSweep k (fw E k) cells i j = fw E (k + 1) i j := by
  rw [fwSweep_cover hdiag hcover hi hj, fw_succ_eq_fwStep]

end AlgoFloydInPlace

/-! ## Algo stdlib: lower/upper bound ∀-theorems

    `algo_lower_bound` / `algo_upper_bound` /
    `algo_count_sorted` in `library/algo/algo.xh` are the
    half-open binary search: `lo = 0`, `hi = len`, while
    `lo < hi` probe `mid = lo + (hi - lo) / 2` and discard
    the half sortedness rules out.  Both bounds are the
    same loop over a monotone predicate -- first index
    with `x ≤ v[i]` for the lower bound, first with
    `x < v[i]` for the upper -- so the model is one
    fuelled `boundSearch` over a predicate `p`, proved
    once: on a sorted list with `p` monotone in the
    element, the result `r` satisfies `r ≤ len`, `p`
    false at every index below `r`, `p` true at every
    in-bounds index from `r` on.  The two surface bounds
    are its two readings, and `count_sorted` is their
    difference, with the equal range characterised
    exactly: an in-bounds index holds `x` iff it lies in
    `[lower, upper)`, and `lower ≤ upper`.  Unsorted
    input is outside the surface contract and outside
    the theorem; the generic element type is abstracted
    to `Int`, `Vec` to list, and the surface is tied by
    `check_algo_linkage.py` bound cases and the golden
    bound lines.  `algo_binary_search` (a collections
    forward) is not modelled here.  Correctness only;
    the logarithmic probe bound is not mechanized.

    Sources: Knuth, TAoCP vol. 3, §6.2.1 (binary search
    over a sorted table, the half-open interval
    invariant); Bentley, Programming Pearls, 1986,
    ch. 4 (the invariant discipline for this loop).
    The model and proofs are this project's own; no
    code copied. -/

namespace AlgoBounds

open AlgoHeapArr

/-- Sortedness gives index monotonicity of `getAt`. -/
theorem getAt_mono {l : List Int}
    (hsorted : l.Pairwise (· ≤ ·)) {i j : Nat}
    (hij : i ≤ j) (hj : j < l.length) :
    getAt l i ≤ getAt l j := by
  unfold getAt
  by_cases hEq : i = j
  · rw [hEq]; exact Int.le_refl _
  · have hi : i < l.length := by omega
    have hrel :=
      List.Pairwise.rel_getElem_of_lt hi hj hsorted (by omega)
    simpa [List.getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj] using hrel

/-- The half-open bound search: first index in
    `[lo, hi)` whose element satisfies `p`, fuelled.
    The surface loop with the predicate abstracted. -/
def boundSearch (p : Int → Bool) (l : List Int) :
    Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo < hi then
        if p (getAt l (lo + (hi - lo) / 2)) then
          boundSearch p l fuel lo (lo + (hi - lo) / 2)
        else
          boundSearch p l fuel (lo + (hi - lo) / 2 + 1) hi
      else lo

theorem boundSearch_succ (p : Int → Bool) (l : List Int)
    (fuel lo hi : Nat) :
    boundSearch p l (fuel + 1) lo hi =
      if lo < hi then
        if p (getAt l (lo + (hi - lo) / 2)) then
          boundSearch p l fuel lo (lo + (hi - lo) / 2)
        else
          boundSearch p l fuel (lo + (hi - lo) / 2 + 1) hi
      else lo := rfl

/-- Bound search correctness: with the half-open
    invariant (predicate false below `lo`, true from
    `hi` on, `p` monotone, list sorted), the result is
    the exact transition index. -/
theorem boundSearch_spec {p : Int → Bool} {l : List Int}
    (hsorted : l.Pairwise (· ≤ ·))
    (hmono : ∀ a b : Int, a ≤ b → p a = true → p b = true) :
    ∀ (fuel lo hi : Nat), hi - lo ≤ fuel → lo ≤ hi →
      hi ≤ l.length →
      (∀ i : Nat, i < lo → i < l.length →
        p (getAt l i) = false) →
      (∀ i : Nat, hi ≤ i → i < l.length →
        p (getAt l i) = true) →
      boundSearch p l fuel lo hi ≤ l.length ∧
        (∀ i : Nat, i < boundSearch p l fuel lo hi →
          i < l.length → p (getAt l i) = false) ∧
        (∀ i : Nat, boundSearch p l fuel lo hi ≤ i →
          i < l.length → p (getAt l i) = true) := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hfuel hlohi hhi hleft hright
      have hEq : lo = hi := by omega
      subst hEq
      refine ⟨?_, hleft, hright⟩
      show lo ≤ l.length
      omega
  | succ fuel ih =>
      intro lo hi hfuel hlohi hhi hleft hright
      rw [boundSearch_succ]
      by_cases hlt : lo < hi
      · rw [ite_eq_left hlt]
        have hmid_lo : lo ≤ lo + (hi - lo) / 2 := by omega
        have hmid_hi : lo + (hi - lo) / 2 < hi := by omega
        cases hp : p (getAt l (lo + (hi - lo) / 2)) with
        | true =>
            rw [ite_eq_left rfl]
            refine ih lo (lo + (hi - lo) / 2) (by omega)
              hmid_lo (by omega) hleft ?_
            intro i hi_ge hi_len
            by_cases hEq : i = lo + (hi - lo) / 2
            · rw [hEq]; exact hp
            · exact hmono _ _
                (getAt_mono hsorted (by omega) hi_len) hp
        | false =>
            rw [ite_eq_right (by simp)]
            refine ih (lo + (hi - lo) / 2 + 1) hi (by omega)
              (by omega) hhi ?_ hright
            intro i hi_lt hi_len
            by_cases hEq : i = lo + (hi - lo) / 2
            · rw [hEq]; exact hp
            · by_cases hi_lo : i < lo
              · exact hleft i hi_lo hi_len
              · cases hpi : p (getAt l i) with
                | false => rfl
                | true =>
                    have hle := getAt_mono hsorted
                      (show i ≤ lo + (hi - lo) / 2 by omega)
                      (by omega)
                    have := hmono _ _ hle hpi
                    rw [hp] at this
                    simp at this
      · rw [ite_eq_right hlt]
        have hEq : lo = hi := by omega
        subst hEq
        exact ⟨by omega, hleft, hright⟩

/-- Surface `algo_lower_bound`: first index with
    `x ≤ v[i]`, `len` when every element is below `x`. -/
def lowerBound (l : List Int) (x : Int) : Nat :=
  boundSearch (fun v => decide (x ≤ v)) l l.length 0 l.length

/-- Surface `algo_upper_bound`: first index with
    `x < v[i]`, `len` when no element is above `x`. -/
def upperBound (l : List Int) (x : Int) : Nat :=
  boundSearch (fun v => decide (x < v)) l l.length 0 l.length

theorem lowerBound_spec {l : List Int} {x : Int}
    (hsorted : l.Pairwise (· ≤ ·)) :
    lowerBound l x ≤ l.length ∧
      (∀ i : Nat, i < lowerBound l x → i < l.length →
        getAt l i < x) ∧
      (∀ i : Nat, lowerBound l x ≤ i → i < l.length →
        x ≤ getAt l i) := by
  obtain ⟨h1, h2, h3⟩ := boundSearch_spec hsorted
    (p := fun v => decide (x ≤ v))
    (by
      intro a b hab ha
      simp only [decide_eq_true_eq] at ha ⊢
      omega)
    l.length 0 l.length (by omega) (by omega) (by omega)
    (by intro i hi; omega)
    (by intro i hi hi_len; omega)
  refine ⟨h1, ?_, ?_⟩
  · intro i hi hi_len
    have := h2 i hi hi_len
    simp only [decide_eq_false_iff_not] at this
    omega
  · intro i hi hi_len
    have := h3 i hi hi_len
    simp only [decide_eq_true_eq] at this
    exact this

theorem upperBound_spec {l : List Int} {x : Int}
    (hsorted : l.Pairwise (· ≤ ·)) :
    upperBound l x ≤ l.length ∧
      (∀ i : Nat, i < upperBound l x → i < l.length →
        getAt l i ≤ x) ∧
      (∀ i : Nat, upperBound l x ≤ i → i < l.length →
        x < getAt l i) := by
  obtain ⟨h1, h2, h3⟩ := boundSearch_spec hsorted
    (p := fun v => decide (x < v))
    (by
      intro a b hab ha
      simp only [decide_eq_true_eq] at ha ⊢
      omega)
    l.length 0 l.length (by omega) (by omega) (by omega)
    (by intro i hi; omega)
    (by intro i hi hi_len; omega)
  refine ⟨h1, ?_, ?_⟩
  · intro i hi hi_len
    have := h2 i hi hi_len
    simp only [decide_eq_false_iff_not] at this
    omega
  · intro i hi hi_len
    have := h3 i hi hi_len
    simp only [decide_eq_true_eq] at this
    exact this

/-- Surface `algo_count_sorted`: upper minus lower. -/
def countSorted (l : List Int) (x : Int) : Nat :=
  upperBound l x - lowerBound l x

/-- The equal range is exactly `[lower, upper)`, and
    `lower ≤ upper`, so `countSorted` counts the
    indices holding `x`. -/
theorem countSorted_spec {l : List Int} {x : Int}
    (hsorted : l.Pairwise (· ≤ ·)) :
    lowerBound l x ≤ upperBound l x ∧
      ∀ i : Nat, i < l.length →
        (getAt l i = x ↔
          lowerBound l x ≤ i ∧ i < upperBound l x) := by
  obtain ⟨-, hlow_left, hlow_right⟩ := lowerBound_spec hsorted
  obtain ⟨-, hup_left, hup_right⟩ := upperBound_spec hsorted
  constructor
  · by_cases hlt : upperBound l x < lowerBound l x
    · by_cases hup_len : upperBound l x < l.length
      · have h1 := hlow_left (upperBound l x) hlt hup_len
        have h2 := hup_right (upperBound l x)
          (Nat.le_refl _) hup_len
        omega
      · have hup_eq : upperBound l x = l.length := by
          have := (upperBound_spec (x := x) hsorted).1
          omega
        have := (lowerBound_spec (x := x) hsorted).1
        omega
    · omega
  · intro i hi_len
    constructor
    · intro hEq
      constructor
      · by_cases hlt : i < lowerBound l x
        · have := hlow_left i hlt hi_len
          omega
        · omega
      · by_cases hlt : upperBound l x ≤ i
        · have := hup_right i hlt hi_len
          omega
        · omega
    · intro ⟨h1, h2⟩
      have ha := hlow_right i h1 hi_len
      have hb := hup_left i h2 hi_len
      omega

example : lowerBound [1, 2, 2, 2, 5] 2 = 1 := by decide
example : upperBound [1, 2, 2, 2, 5] 2 = 4 := by decide
example : countSorted [1, 2, 2, 2, 5] 2 = 3 := by decide
example : lowerBound [1, 2, 2, 2, 5] 0 = 0 := by decide
example : upperBound [1, 2, 2, 2, 5] 9 = 5 := by decide
example : lowerBound ([] : List Int) 3 = 0 := by decide
example : upperBound ([] : List Int) 3 = 0 := by decide
example : countSorted [1, 2, 2, 2, 5] 4 = 0 := by decide

end AlgoBounds

/-! ## Algo stdlib: prefix sums and range sum ∀-theorems

    `algo_prefix_sum_int` builds the exclusive scan with
    the total appended: `out[0] = 0`,
    `out[i + 1] = out[i] + v[i]`, `len + 1` entries, so
    `algo_range_sum_int` answers any window sum with one
    subtraction.  The model is the same scan read
    functionally (`prefixSums`), proved for every list:
    length `len + 1`, head `0`, entry `n` is the sum of
    the first `n` elements (`prefixSums_getAt`, for
    `n ≤ len`), consecutive entries differ by the
    element between them, and the range subtraction is
    exactly the window sum
    (`rangeSum_spec`: `prefix[hi] - prefix[lo]` is the
    sum of `v[lo..hi)` for `lo ≤ hi ≤ len`, the surface
    window contract; out-of-range windows panic on the
    surface and are outside the theorem).  The float
    twin is not modelled (rounding is not exact), `Vec`
    layout is abstracted to list, and the surface is
    tied by `check_algo_linkage.py` prefix cases and
    the golden prefix lines.

    Source: Blelloch, "Prefix Sums and Their
    Applications", CMU-CS-90-190, 1990 (the scan /
    all-prefix-sums operation; the surface form is the
    exclusive scan with the total appended).  The model
    and proofs are this project's own; no code copied. -/

namespace AlgoPrefix

open AlgoHeapArr

/-- Exclusive scan with total appended:
    `algo_prefix_sum_int`. -/
def prefixSums : List Int → List Int
  | [] => [0]
  | x :: xs => 0 :: (prefixSums xs).map (fun s => x + s)

theorem prefixSums_length (l : List Int) :
    (prefixSums l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [prefixSums, ih]

theorem prefixSums_head (l : List Int) :
    getAt (prefixSums l) 0 = 0 := by
  cases l <;> rfl

theorem getAt_map_add (l : List Int) (x : Int) (n : Nat)
    (hn : n < l.length) :
    getAt (l.map (fun s => x + s)) n = x + getAt l n := by
  unfold getAt
  rw [List.getD, List.getD, List.getElem?_map,
    List.getElem?_eq_getElem hn]
  rfl

/-- Entry `n` of the scan is the sum of the first `n`
    elements, for every list and every `n ≤ len`. -/
theorem prefixSums_getAt :
    ∀ (l : List Int) (n : Nat), n ≤ l.length →
      getAt (prefixSums l) n = (l.take n).sum := by
  intro l
  induction l with
  | nil =>
      intro n hn
      have : n = 0 := by
        simp only [List.length_nil] at hn
        omega
      subst this
      rfl
  | cons x xs ih =>
      intro n hn
      cases n with
      | zero => rfl
      | succ n =>
          have hn' : n ≤ xs.length := by
            simp only [List.length_cons] at hn
            omega
          have hlen : n < (prefixSums xs).length := by
            rw [prefixSums_length]
            omega
          show getAt (0 :: (prefixSums xs).map (fun s => x + s))
              (n + 1) = ((x :: xs).take (n + 1)).sum
          have hget : getAt (0 :: (prefixSums xs).map
                (fun s => x + s)) (n + 1) =
              getAt ((prefixSums xs).map (fun s => x + s)) n := rfl
          rw [hget, getAt_map_add _ _ _ hlen, ih n hn']
          simp [List.take_succ_cons]

/-- Consecutive scan entries differ by the element
    between them: `prefix[i + 1] - prefix[i] = v[i]`. -/
theorem prefixSums_step {l : List Int} {i : Nat}
    (hi : i < l.length) :
    getAt (prefixSums l) (i + 1) - getAt (prefixSums l) i =
      getAt l i := by
  rw [prefixSums_getAt l (i + 1) (by omega),
    prefixSums_getAt l i (by omega)]
  have htake : l.take (i + 1) = l.take i ++ [getAt l i] := by
    rw [List.take_add_one]
    cases h : l[i]? with
    | none =>
        rw [List.getElem?_eq_none_iff] at h
        omega
    | some v =>
        simp only [Option.toList_some]
        congr 1
        unfold getAt
        rw [List.getD, h]
        rfl
  rw [htake]
  simp only [List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- Surface `algo_range_sum_int` on a scan built by
    `algo_prefix_sum_int`: one subtraction. -/
def rangeSum (l : List Int) (lo hi : Nat) : Int :=
  getAt (prefixSums l) hi - getAt (prefixSums l) lo

/-- The range subtraction is exactly the window sum,
    for every list and every in-contract window
    `lo ≤ hi ≤ len`. -/
theorem rangeSum_spec {l : List Int} {lo hi : Nat}
    (hlohi : lo ≤ hi) (hhi : hi ≤ l.length) :
    rangeSum l lo hi = ((l.drop lo).take (hi - lo)).sum := by
  unfold rangeSum
  rw [prefixSums_getAt l hi hhi,
    prefixSums_getAt l lo (by omega)]
  have hsplit : l.take hi =
      l.take lo ++ (l.drop lo).take (hi - lo) := by
    have h := List.take_add (i := lo) (j := hi - lo) (l := l)
    rw [show lo + (hi - lo) = hi by omega] at h
    exact h
  rw [hsplit]
  simp only [List.sum_append]
  omega

/-- The total: the last scan entry is the whole sum. -/
theorem prefixSums_total (l : List Int) :
    getAt (prefixSums l) l.length = l.sum := by
  rw [prefixSums_getAt l l.length (Nat.le_refl _),
    List.take_length]

example : prefixSums [3, 1, 7, 0, 4] = [0, 3, 4, 11, 11, 15] := by
  decide
example : prefixSums ([] : List Int) = [0] := by decide
example : rangeSum [3, 1, 7, 0, 4] 1 4 = 8 := by decide
example : rangeSum [3, 1, 7, 0, 4] 0 5 = 15 := by decide
example : rangeSum [3, 1, 7, 0, 4] 2 2 = 0 := by decide
example : rangeSum [-2, 5, -1] 0 2 = 3 := by decide

end AlgoPrefix

/-! ## Algo stdlib: extremum scan and sorted check ∀-theorems

    `algo_min` / `algo_max` scan once keeping the best
    so far (first wins ties, `None` on empty);
    `algo_is_sorted` checks adjacent pairs.  The models
    are those scans read functionally, proved for every
    list: the extremum is `none` exactly on the empty
    list, and a returned extremum is an element of the
    list bounding every element (`algoMin_spec`,
    `algoMax_spec`); the adjacent-pair check decides
    sortedness exactly (`isSortedCheck_iff`:
    `true` iff pairwise `≤`, the same sortedness the
    bound search and merge sort theorems use, so
    `algo_is_sorted` output feeds those contracts).
    Tie position (first extremum index) is the
    `algo_min_index` / `algo_max_index` surface, not
    modelled here; generic element type is abstracted
    to `Int`, `Vec` to list, and the surface is tied by
    `check_algo_linkage.py` extremum cases and the
    golden lines.

    Source: Knuth, TAoCP vol. 3, §5.3.3
    (minimum-comparison selection; the one-pass
    extremum scan).  The model and proofs are this
    project's own; no code copied. -/

namespace AlgoExtremum

/-- One-pass minimum scan: `algo_min`. -/
def algoMin : List Int → Option Int
  | [] => none
  | x :: xs => some (xs.foldl (fun best y => min best y) x)

/-- One-pass maximum scan: `algo_max`. -/
def algoMax : List Int → Option Int
  | [] => none
  | x :: xs => some (xs.foldl (fun best y => max best y) x)

theorem foldl_min_spec :
    ∀ (xs : List Int) (best : Int),
      (xs.foldl (fun b y => min b y) best = best ∨
        xs.foldl (fun b y => min b y) best ∈ xs) ∧
        xs.foldl (fun b y => min b y) best ≤ best ∧
        ∀ y : Int, y ∈ xs →
          xs.foldl (fun b y => min b y) best ≤ y := by
  intro xs
  induction xs with
  | nil =>
      intro best
      exact ⟨Or.inl rfl, Int.le_refl best,
        by intro y hy; simp at hy⟩
  | cons x xs ih =>
      intro best
      have hstep : (x :: xs).foldl (fun b y => min b y) best =
          xs.foldl (fun b y => min b y) (min best x) := rfl
      rw [hstep]
      obtain ⟨hmem, hle, hbound⟩ := ih (min best x)
      refine ⟨?_, by omega, ?_⟩
      · cases hmem with
        | inl h =>
            rw [h]
            by_cases hbx : min best x = best
            · exact Or.inl hbx
            · have : min best x = x := by omega
              exact Or.inr (by rw [this]; exact List.mem_cons_self)
        | inr h => exact Or.inr (List.mem_cons_of_mem x h)
      · intro y hy
        cases hy with
        | head => omega
        | tail _ hy => exact hbound y hy

theorem foldl_max_spec :
    ∀ (xs : List Int) (best : Int),
      (xs.foldl (fun b y => max b y) best = best ∨
        xs.foldl (fun b y => max b y) best ∈ xs) ∧
        best ≤ xs.foldl (fun b y => max b y) best ∧
        ∀ y : Int, y ∈ xs →
          y ≤ xs.foldl (fun b y => max b y) best := by
  intro xs
  induction xs with
  | nil =>
      intro best
      exact ⟨Or.inl rfl, Int.le_refl best,
        by intro y hy; simp at hy⟩
  | cons x xs ih =>
      intro best
      have hstep : (x :: xs).foldl (fun b y => max b y) best =
          xs.foldl (fun b y => max b y) (max best x) := rfl
      rw [hstep]
      obtain ⟨hmem, hle, hbound⟩ := ih (max best x)
      refine ⟨?_, by omega, ?_⟩
      · cases hmem with
        | inl h =>
            rw [h]
            by_cases hbx : max best x = best
            · exact Or.inl hbx
            · have : max best x = x := by omega
              exact Or.inr (by rw [this]; exact List.mem_cons_self)
        | inr h => exact Or.inr (List.mem_cons_of_mem x h)
      · intro y hy
        cases hy with
        | head => omega
        | tail _ hy => exact hbound y hy

theorem algoMin_none_iff {l : List Int} :
    algoMin l = none ↔ l = [] := by
  cases l with
  | nil => simp [algoMin]
  | cons x xs => simp [algoMin]

theorem algoMax_none_iff {l : List Int} :
    algoMax l = none ↔ l = [] := by
  cases l with
  | nil => simp [algoMax]
  | cons x xs => simp [algoMax]

/-- A returned minimum is an element bounding every
    element, for every list. -/
theorem algoMin_spec {l : List Int} {m : Int}
    (h : algoMin l = some m) :
    m ∈ l ∧ ∀ y : Int, y ∈ l → m ≤ y := by
  cases l with
  | nil => simp [algoMin] at h
  | cons x xs =>
      have hm : m = xs.foldl (fun b y => min b y) x := by
        simpa [algoMin] using h.symm
      obtain ⟨hmem, hle, hbound⟩ := foldl_min_spec xs x
      constructor
      · rw [hm]
        cases hmem with
        | inl h' => rw [h']; exact List.mem_cons_self
        | inr h' => exact List.mem_cons_of_mem x h'
      · intro y hy
        rw [hm]
        cases hy with
        | head => exact hle
        | tail _ hy => exact hbound y hy

/-- A returned maximum is an element bounding every
    element, for every list. -/
theorem algoMax_spec {l : List Int} {m : Int}
    (h : algoMax l = some m) :
    m ∈ l ∧ ∀ y : Int, y ∈ l → y ≤ m := by
  cases l with
  | nil => simp [algoMax] at h
  | cons x xs =>
      have hm : m = xs.foldl (fun b y => max b y) x := by
        simpa [algoMax] using h.symm
      obtain ⟨hmem, hle, hbound⟩ := foldl_max_spec xs x
      constructor
      · rw [hm]
        cases hmem with
        | inl h' => rw [h']; exact List.mem_cons_self
        | inr h' => exact List.mem_cons_of_mem x h'
      · intro y hy
        rw [hm]
        cases hy with
        | head => exact hle
        | tail _ hy => exact hbound y hy

/-- Adjacent-pair sorted check: `algo_is_sorted`. -/
def isSortedCheck : List Int → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x ≤ y) && isSortedCheck (y :: rest)

/-- The adjacent check decides pairwise sortedness
    exactly, for every list. -/
theorem isSortedCheck_iff :
    ∀ l : List Int,
      isSortedCheck l = true ↔ l.Pairwise (· ≤ ·) := by
  intro l
  induction l with
  | nil => simp [isSortedCheck]
  | cons x xs ih =>
      cases xs with
      | nil => simp [isSortedCheck]
      | cons y rest =>
          have ih' : isSortedCheck (y :: rest) = true ↔
              (y :: rest).Pairwise (· ≤ ·) := ih
          constructor
          · intro h
            have hxy : x ≤ y := by
              have := h
              simp only [isSortedCheck, Bool.and_eq_true,
                decide_eq_true_eq] at this
              exact this.1
            have htail : (y :: rest).Pairwise (· ≤ ·) := by
              apply ih'.mp
              have := h
              simp only [isSortedCheck, Bool.and_eq_true] at this
              exact this.2
            refine List.pairwise_cons.mpr ⟨?_, htail⟩
            intro z hz
            cases hz with
            | head => exact hxy
            | tail _ hz =>
                have hyz : y ≤ z :=
                  (List.pairwise_cons.mp htail).1 z hz
                omega
          · intro h
            have hxy : x ≤ y :=
              (List.pairwise_cons.mp h).1 y List.mem_cons_self
            have htail : (y :: rest).Pairwise (· ≤ ·) :=
              (List.pairwise_cons.mp h).2
            simp only [isSortedCheck, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨hxy, ih'.mpr htail⟩

example : algoMin [5, 1, 4, 1, 3] = some 1 := by decide
example : algoMax [5, 1, 4, 1, 3] = some 5 := by decide
example : algoMin ([] : List Int) = none := by decide
example : algoMax [-2, 0, -5] = some 0 := by decide
example : isSortedCheck [1, 2, 2, 5] = true := by decide
example : isSortedCheck [1, 3, 2] = false := by decide
example : isSortedCheck ([] : List Int) = true := by decide

end AlgoExtremum


end XPhageCore
