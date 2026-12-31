# algo — dedicated algorithm stdlib: design note

`library/algo/algo.xh`, used with `~link "algo"`. Written in
ordinary XPhage over the builtin `Vec<T>`; no native code, no
backend-specific path.

## Why a separate module

Algorithm helpers were scattered: insertion sort and binary search
in `collections`, statistics in `math`, nothing for heaps,
union-find, graphs or string search. `collections` is about
containers; `algo` is about procedures over them. One canonical
way is preserved: the small helpers stay in `collections`
(`vec_sorted`, `vec_sort_by`, `vec_binary_search`,
`vec_index_of`, `vec_reversed`, `vec_min_int`/`vec_max_int`) and
`algo` ~links `collections`, forwarding binary/linear search
under `algo_*` names so an algo-only program has the full surface
without a second implementation. What is new here is machinery
`collections` deliberately does not carry.

## Surface

- Sorting: stable merge sort (`algo_sort`, `algo_sort_desc`),
  `algo_is_sorted`. Heap sort via the heap (`heap_sort`, not
  stable — documented as such).
- Sorted search: `algo_lower_bound`, `algo_upper_bound`,
  `algo_count_sorted`, plus the forwarded binary/linear search.
- Selection: generic `algo_min`/`algo_max` (+ index variants),
  `algo_kth_smallest` (quickselect on a copy), `algo_median_int`.
- Prefix sums: `algo_prefix_sum_int`/`_float` (len+1 shape,
  `out[0] = 0`), `algo_range_sum_int`.
- Binary min/max heaps / priority queues stored in a plain
  `Vec<T>`: `heap_push`/`heap_pop`/`heap_peek`/`heapify` and the
  `heap_max_*`/`heapify_max`/`heap_sort_desc` twins over one
  direction-aware sift implementation, `pq_*`/`pq_max_*` aliases.
- Union-find: `UnionFind` forge, path compression + union by
  size (`uf_new`/`uf_find`/`uf_union`/`uf_connected`/
  `uf_components`/`uf_size_of`).
- Graphs over adjacency lists: `graph_bfs`, `graph_dfs`
  (iterative), `graph_topo_sort` (Kahn; `Option.None` on a
  directed cycle), `graph_has_cycle`, `graph_dijkstra`
  (binary-heap frontier, `-1` = unreachable, named panic on a
  negative weight — the algorithm's precondition).
- `graph_bellman_ford` (negative weights allowed;
  `Option.None` iff a negative cycle is reachable from the
  start) and `graph_floyd_warshall` (all pairs;
  `Option.None` iff any negative cycle exists). Both return a
  forge pairing `dist` with an explicit `reachable` table,
  because `-1` cannot mean unreachable once negative distances
  are legal. `graph_astar` returns the node path (or `None`)
  given a per-node heuristic `Vec<int>`; admissibility (never
  overestimating) is the caller's responsibility, a wrong-length
  heuristic or negative weight panics by name.
- Minimum spanning tree/forest: `graph_kruskal` over an edge
  list (union-find; self-loops skipped, endpoints normalised,
  forest on a disconnected graph) and `graph_prim` over
  weighted adjacency (covers the start's component). Negative
  weights are legal for both.
- `graph_scc`: Kosaraju strongly connected components, two
  iterative DFS passes; each component sorted ascending,
  components in discovery order, isolated nodes as singletons.
- Undirected structure, reading the same adjacency list as an
  undirected (multi)graph -- an entry `w` in `adj[u]` is the edge
  `{u, w}` whether or not `adj[w]` lists `u` back, parallel
  listings are parallel edges (multiplicity is the larger
  directed count), self-loops are dropped except that they make
  a graph non-bipartite: `graph_components` (members sorted,
  components ordered by smallest member), `graph_bipartite_coloring`
  (deterministic 0/1 colouring, `Option.None` iff an odd cycle or
  self-loop exists), and `graph_cuts` -- bridges and articulation
  points together from one iterative low-link DFS, with
  `graph_bridges` / `graph_articulation_points` as wrappers.
  Edge ids, not parent nodes, identify the arrival edge, so a
  parallel copy of a tree edge is correctly seen as a back edge
  and neither copy is a bridge. The edge list is sorted first
  (O(E log E)) so edge ids and outputs are deterministic.
- String search: Knuth-Morris-Pratt over bytes
  (`algo_kmp_search` returns every overlapping match as a byte
  offset, `algo_kmp_first`). Byte offsets line up with
  `str.len()`/slice indices on every backend.
- `algo_next_permutation_int`, `algo_rotate_left`.

Contracts: inputs are not modified unless `mut_ref`; absence is
`Option.None`, never a silent default; invalid node/union-find
indices panic with a named message. Generic `T` must support
`<` and `==`, the same requirement as `collections`' sorting.

## Sources read

Classic primary literature; ideas implemented in XPhage's own
style, no code copied.

- E. W. Dijkstra, "A note on two problems in connexion with
  graphs", *Numerische Mathematik* 1 (1959), 269–271 —
  shortest paths by settling the smallest tentative distance.
- D. E. Knuth, J. H. Morris Jr., V. R. Pratt, "Fast pattern
  matching in strings", *SIAM Journal on Computing* 6(2)
  (1977), 323–350 — the failure function; the scan never moves
  backwards in the text.
- C. A. R. Hoare, "Algorithm 65: Find", *Communications of the
  ACM* 4(7) (1961) — quickselect partitioning.
- J. W. J. Williams, "Algorithm 232: Heapsort",
  *Communications of the ACM* 7(6) (1964) — the binary heap.
- R. W. Floyd, "Algorithm 245: Treesort 3", *Communications
  of the ACM* 7(12) (1964) — bottom-up heap construction
  (sift down from the last internal node), the shape
  `heapify_dir` follows.
- E. F. Moore, "The shortest path through a maze",
  *Proceedings of the International Symposium on the Theory
  of Switching* (1959) — breadth-first layering.
- A. B. Kahn, "Topological sorting of large networks",
  *Communications of the ACM* 5(11) (1962) — indegree queue.
- R. E. Tarjan, "Efficiency of a good but not linear set union
  algorithm", *Journal of the ACM* 22(2) (1975) — path
  compression with union by size/rank.
- R. Bellman, "On a routing problem", *Quarterly of Applied
  Mathematics* 16(1) (1958), 87–90 — successive relaxation;
  the extra round that still improves is the negative-cycle
  witness. (L. R. Ford Jr.'s 1956 RAND report is the other
  half of the name.)
- R. W. Floyd, "Algorithm 97: Shortest path", *Communications
  of the ACM* 5(6) (1962), 345; S. Warshall, "A theorem on
  Boolean matrices", *Journal of the ACM* 9(1) (1962), 11–12 —
  the intermediate-vertex dynamic program.
- P. E. Hart, N. J. Nilsson, B. Raphael, "A formal basis for
  the heuristic determination of minimum cost paths", *IEEE
  Transactions on Systems Science and Cybernetics* 4(2)
  (1968), 100–107 — f = g + h ordering and admissibility.
- J. B. Kruskal, "On the shortest spanning subtree of a graph
  and the traveling salesman problem", *Proceedings of the
  AMS* 7(1) (1956), 48–50 — cheapest-edge-first with a cycle
  test (here, union-find). R. C. Prim, "Shortest connection
  networks and some generalizations", *Bell System Technical
  Journal* 36(6) (1957), 1389–1401 — grow one tree by its
  cheapest leaving edge.
- R. E. Tarjan, "Depth-first search and linear graph
  algorithms", *SIAM Journal on Computing* 1(2) (1972),
  146–160 — DFS finish order as the SCC primitive; the
  two-pass form used here is Kosaraju's (unpublished 1978,
  via Aho/Hopcroft/Ullman), chosen because it reuses the
  iterative-DFS shape already in the module.
  The same paper's low-link values are the bridges /
  articulation-points primitive: a tree edge (parent, u) is a
  bridge iff low[u] > disc[parent], and a non-root parent is an
  articulation point iff low[u] >= disc[parent] for some child
  u (a root iff it has at least two DFS children). See also
  J. Hopcroft, R. E. Tarjan, "Algorithm 447: Efficient
  algorithms for graph manipulation", *Communications of the
  ACM* 16(6) (1973), 372–378 — biconnectivity by the same
  single DFS, skipping the arrival edge by identity so parallel
  edges are handled.
- D. E. Knuth, *The Art of Computer Programming*, vol. 3,
  *Sorting and Searching* (1973) — merge sort stability,
  binary-search bounds, next permutation.
- T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein,
  *Introduction to Algorithms* — BFS/DFS order conventions and
  the adjacency-list representation.

What the reading settled: merge sort (stable) over quicksort for
the default sort, since `collections` already covers the tiny
case and stability is the property users cannot retrofit;
bounds as the primitive sorted-search API (count/equal-range
fall out of two bounds); Dijkstra panics on negative weights
rather than silently returning wrong distances. The second
round settled the negative-distance representation: a
`dist` + `reachable` forge instead of a sentinel, because any
sentinel is a legal distance once weights may be negative;
A* takes the heuristic as a per-node `Vec<int>` rather than a
callback, matching the module's plain-data style; Kosaraju
over Tarjan's one-pass SCC because both passes are the
iterative DFS the module already had, at the cost of the
reversed graph's O(V + E) space.

## Measured benchmark

`benchmarks/algo_bench.xp`: deterministic LCG inputs, input
construction outside the timed region, `os_time_ns()` around
the algorithm calls, a checksum printed per workload.
Transpiler backend, Linux x86_64 (AMD EPYC 9D25), three runs
of the whole program; the table is the median total per
workload. XPhage timings only — no cross-language comparison
is claimed here.

| Workload | Reps | Median total | Per rep |
|---|---:|---:|---:|
| `algo_sort` n=50000 | 20 | 1228 ms | 61 ms |
| heap push+pop all n=50000 | 20 | 1850 ms | 93 ms |
| max-heap push+pop all n=50000 | 20 | 1869 ms | 93 ms |
| `graph_dijkstra` n=5000, e≈15000 | 20 | 151 ms | 8 ms |
| `graph_astar` h=0, same graph | 20 | 205 ms | 10 ms |
| `graph_bellman_ford` n=400, e≈792 (descending chain, ~V rounds) | 20 | 57 ms | 3 ms |
| `graph_floyd_warshall` n=150 | 10 | 612 ms | 61 ms |
| `graph_kruskal` n=5000, e=24999 | 20 | 1815 ms | 91 ms |
| `graph_prim` n=5000, e≈50000 | 20 | 1812 ms | 91 ms |
| `graph_scc` n=10000, e≈10099 | 20 | 234 ms | 12 ms |

Checksums agreed across runs, and Kruskal/Prim produced the
same MST weight checksum on the same graph, as they must.
A* with a zero heuristic is Dijkstra plus path reconstruction
and is correspondingly a little slower on this graph; a
useful heuristic is where A* earns its keep, which this
workload does not measure.
Complexity notes in the source remain asymptotic statements;
the table is a sanity measurement of these workloads on this
machine, not a comparative claim against other libraries.

## Formal model (Lean)

`tests/formal/lean/` (layer modules under `XPhageCore/`, root `XPhageCore.lean`) carries a functional model
of this module's merge sort and binary heap, with theorems
quantified over every input — not sampled cases:

- `algoMsortBy_spec`: for every list, merge sort output is
  key-sorted, a permutation of the input, and stable (each
  key's elements keep their input order; read on tagged pairs
  in `algoSortModel_stable`). The model's merge takes the
  right head only when it is strictly smaller, exactly
  `algo_msort_range`'s `if v.get(j) < v.get(i)` tie rule, and
  splits at the midpoint like the surface worker. The in-place
  Vec/tmp scratch layout is abstracted to lists and the
  generic element type to a key function into `int`.
- `AlgoHeap.insert_ordered` / `AlgoHeap.pop_spec`: for every
  heap, push and pop preserve the heap invariant (every root
  ≤ everything below it), pop returns a minimum and removes
  exactly that element; `algoHeapSortModel_spec`: pushing a
  whole list and draining by repeated pop sorts it, for every
  list. The heap is modelled as a binary tree — insert bubbles
  the new element up swapping with a larger parent
  (`heap_sift_up_dir`'s rule), pop melds the sub-heaps
  promoting the smaller root (the heap-order restoration
  `heap_sift_down_dir` performs by choosing the smaller
  child). The array layout is modelled separately
  (`AlgoHeapArr`): `HeapArr` is the Vec invariant (every
  in-bounds child 2i+1/2i+2 below its parent), sift-up/down
  use the surface index arithmetic verbatim, and push/pop
  (append + sift up; root + last-element move + sift down)
  preserve the invariant for every list in both directions
  — min-heap and max-heap (`largest = true`) are both
  proved, pop returning an extremum and removing exactly
  that element. Bottom-up heapify is modelled as the
  surface loop itself (`heapifyDir`: `i = len / 2`,
  decrement, sift down, down to 0) and proved a heap
  permutation of its input for every list in both
  directions (`heapifyDir_spec`), via a sift-down
  correctness form relative to a parent-index bound
  (`siftDown_ge_spec`); `heapifyArr`, an insertion fold,
  is also a proved heap permutation. The surface is tied
  to the model by the linkage check's heapify drains and
  exact heapify layouts and the golden heapify lines.
  Correctness only — the bottom-up construction's
  linear-time bound is not mechanized. Complete-tree
  shape/balance is not stated separately (the layout is a
  list, so shape is implicit).

Knuth-Morris-Pratt search is modelled over byte lists
(`AlgoKMP`): `piTable_entry_spec` proves every failure-table
entry is the longest proper border of its pattern prefix,
`piTable_succ_trans` recovers the surface `k = pi[k-1]`
fallback recurrence as the automaton transition, and
`kmpSearch_mem_iff` proves an offset is reported if and only
if the pattern occurs there — soundness and completeness for
every text and pattern, overlapping matches included, empty
pattern reporting nowhere as on the surface, offsets strictly
ascending. The model defines the table by the border
specification and the search step as a longest-prefix-suffix
computation (`lps_step` proves it equals the fallback loop's
result); the Vec/str layout and while-loop mechanics are not
modelled, and the surface is tied to the specification by
`tests/formal/check_algo_linkage.py` (generated program vs a
specification oracle, with a mismatch self-test) plus the
golden KMP lines.

Union-find is modelled the same way (`AlgoUF`): a partition
into blocks, connected = same block. For every partition,
union makes its two elements connected, preserves every
existing connection, fresh `ufNew n` connects only equal
in-range elements, and component counts behave
(`new_components`, `union_components_le`); the golden
union-find sequence (0-1, 1-2, 3-4 over 6 elements: 0 and 2
connected, 3 components) is pinned. The parent-array layout,
path compression and union-by-size mechanics are not
modelled.

Graph BFS is modelled as frontier layers over an adjacency
function (`AlgoGraph`): soundness for every graph and fuel
(every returned node is reachable from the start) and
completeness (`bfs_complete`: every reachable node is
returned at some fuel; together `bfs_mem_iff_reachable`),
fuel monotonicity, with the golden graph's order pinned and
its isolated node proved absent at every fuel. The queue/
seen-array layout and visit order beyond the golden graph
are not modelled; `check_algo_linkage.py` ties the surface
order to a textbook-BFS oracle on its case table.

Topological sort is modelled as Kahn emission over a
remaining set (`AlgoTopo`): repeatedly emit a node with no
incoming edge from a remaining node -- the condition the
surface indegree table implements (duplicate edges count
with multiplicity in the table but do not change readiness)
-- smallest ready id first, where the surface uses a FIFO
queue, so the emission order differs in general (golden
graph: model `[0, 1, 2, 3, 4, 5]`, surface
`[0, 5, 1, 2, 3, 4]`) while both are topological orders.
Proved for every graph (under the validity hypothesis that
excludes the out-of-range-neighbour panic): a returned order
is a permutation of the nodes with every edge pointing
forward (`topoSort_some_spec`), a returned order implies no
directed cycle (`topoSort_some_acyclic`), an acyclic graph
always returns an order (`topoSort_some_of_acyclic`, via
`source_exists` -- a nonempty acyclic remaining set has a
ready node, proved by iterating predecessors until a node
repeats), and together `topoSort_none_iff_cycle`: `none`
iff a directed cycle exists, the surface contract in both
directions; `hasCycle_iff` is the `graph_has_cycle`
correspondence. The indegree table and queue layout are not
modelled; `check_algo_linkage.py` ties the exact surface
order to a queue oracle that also validates the proved
specification on each case (permutation, edges forward, or
an independently detected cycle), plus the golden topo
lines.

The layout-level correspondence is tied to the surface by
execution instead: golden `algo`/`algo2`/`algo3` (Python-oracle
expected output, including `heap_pop_order`; `algo3`'s oracle is
brute-force -- bridges and articulation points by literally
removing each edge/node and recounting components, the
definition rather than the low-link method under test) pass on
the transpiler, and a random differential (60 seeded lists,
lengths 0–40 with duplicates and negatives; `algo_sort`,
`heap_sort` and heap push/pop drain each compared against
Python's `sorted`) agreed on every line. The Lean file checks
clean with no `sorry` and no axioms beyond Lean's standard
three (`propext`, `Classical.choice`, `Quot.sound`).

## Honest gaps

- No comparator/key-function heap variant (min and max only;
  order by a key tuple meanwhile — tuples compare
  lexicographically, which is how Kruskal sorts its edges).
- No path reconstruction for Dijkstra/Bellman-Ford/Floyd
  (A* returns its path; the others return distances only).
- KMP is byte-based; there is no codepoint-index variant.
- No parallel algorithms; everything is single-threaded.
- LLVM/Lysogen backend agreement is covered by the golden
  suite's backend runs in CI; the change that completed this
  module verified transpiler and XIL locally.
