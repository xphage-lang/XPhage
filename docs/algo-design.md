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
- Binary min-heap / priority queue stored in a plain `Vec<T>`:
  `heap_push`/`heap_pop`/`heap_peek`/`heapify`, `pq_*` aliases.
- Union-find: `UnionFind` forge, path compression + union by
  size (`uf_new`/`uf_find`/`uf_union`/`uf_connected`/
  `uf_components`/`uf_size_of`).
- Graphs over adjacency lists: `graph_bfs`, `graph_dfs`
  (iterative), `graph_topo_sort` (Kahn; `Option.None` on a
  directed cycle), `graph_has_cycle`, `graph_dijkstra`
  (binary-heap frontier, `-1` = unreachable, named panic on a
  negative weight — the algorithm's precondition).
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
- A. B. Kahn, "Topological sorting of large networks",
  *Communications of the ACM* 5(11) (1962) — indegree queue.
- R. E. Tarjan, "Efficiency of a good but not linear set union
  algorithm", *Journal of the ACM* 22(2) (1975) — path
  compression with union by size/rank.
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
rather than silently returning wrong distances. What it did not
settle: measured performance — no benchmark has been run for
this module, so complexity notes in the source are asymptotic
statements only.

## Honest gaps

- No max-heap or comparator-heap variant yet (min-heap only;
  negate keys or sort descending meanwhile).
- No Bellman-Ford (negative weights), Floyd-Warshall, A*, MST
  (Kruskal/Prim — union-find now makes Kruskal a small add),
  or SCC.
- KMP is byte-based; there is no codepoint-index variant.
- No parallel algorithms; everything is single-threaded.
- LLVM/Lysogen backend agreement is covered by the golden
  suite's backend runs in CI, not by a local LLVM build in the
  change that introduced the module.
