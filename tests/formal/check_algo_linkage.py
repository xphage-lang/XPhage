#!/usr/bin/env python3
"""Algo stdlib linkage: Lean model spec vs the real surface.

The Lean formal core (tests/formal/lean/XPhageCore.lean) proves,
for every input, the KMP failure-function/search specification
(AlgoKMP), BFS soundness+completeness (AlgoGraph), topological
sort soundness+completeness -- a returned order is a permutation
with every edge pointing forward, and none iff a directed cycle
exists (AlgoTopo) -- strongly connected components as
mutual-reachability equivalence classes partitioning the nodes
(AlgoSCC), the shortest-distance specification for
Dijkstra/Bellman-Ford/Floyd-Warshall/A* (AlgoSP: finite entries
are real walk costs, a stable table is at most every walk's
cost, a reachable negative cycle keeps the table relaxable
after every round count), and the heap array-layout invariant in both
directions (AlgoHeapArr, bottom-up heapifyDir included), and
the minimum spanning forest specification for Kruskal
(accepted edges a forest spanning exactly the input
components, no heavier than any spanning forest) with the
Prim optimum equalling the Kruskal optimum on the start
component (AlgoMST) and the Prim frontier process itself
-- cheapest crossing edge each step, optimum tree extending
the accepted edges throughout (AlgoPrim) and the Dijkstra
frontier process -- extract-min settling, settled nodes
optimal throughout (AlgoDijkstra) and the Floyd-Warshall
intermediate-node loop -- table entries exactly the
cheapest walks through intermediates below k, diagonal
negativity matching negative cycles (AlgoFloyd) and the
A* frontier under a consistent heuristic -- extract-min
by f settling optimally (AlgoAStar) and the A*
re-expansion process under a merely admissible heuristic
with h[goal] = 0 -- stale-entry skip, improvement pushes,
no closed set, returned cost optimal / none iff
unreachable (AlgoAStarReopen) and the Bellman-Ford
detection converse -- relaxable after n-1 rounds iff a
reachable negative cycle (AlgoBFConverse), the heap
drain / heap_sort sorted-permutation specification
(AlgoHeapDrain) and the Floyd-Warshall in-place sweep
aliasing theorem (AlgoFloydInPlace) and the
lower/upper bound transition specification (AlgoBounds)
and the prefix-sum / range-sum specification (AlgoPrefix)
and the extremum-scan / sorted-check specification
(AlgoExtremum) and the quickselect counting
specification (AlgoQuickselect) and the
next-permutation immediate-successor specification
(AlgoNextPerm) and the rotate / median specification
(AlgoRotateMedian), for
functional models of library/algo/algo.xh.
This check is the mechanical refinement step between that
model and the surface: it generates one XPhage program
exercising algo_kmp_table / algo_kmp_search, graph_bfs,
graph_topo_sort / graph_has_cycle, graph_scc,
graph_dijkstra / graph_bellman_ford / graph_floyd_warshall /
graph_astar, graph_kruskal / graph_prim and the min/max heap
push/pop/heapify/heap_sort and lower/upper/count bound surface on a fixed case table plus a deterministic
generated case family (below), runs it with
the real compiler, and compares every line against an
independent Python oracle written from the specification
(naive longest-proper-border, naive occurrence scan, textbook
BFS queue, sorted drain, naive simple-path enumeration for
shortest distances and negative-cycle detection, brute-force
subset enumeration for minimum spanning forest weight) --
not from the surface algorithm;
the exact heapify layout lines restate the heapify_dir loop
itself (i = len/2, decrement, sift down), since the layout is
the specification there, and the topo lines likewise restate
the surface Kahn queue discipline (indegrees with multiplicity,
initially-ready ascending, FIFO, newly-ready appended in
adjacency order), since the Lean model abstracts emission to
smallest-ready-first; the topo oracle additionally validates
the proved specification on every case (permutation plus
every edge forward, or an independently detected cycle).  The
SCC lines likewise restate the surface Kosaraju discipline
(roots ascending, neighbours in adjacency order, assignment
on the reversed graph in reverse finish order, each component
sorted ascending) to pin the exact deterministic component
order the Lean model abstracts away, and the SCC oracle
additionally validates the proved specification on every
case: the component sets must equal the mutual-reachability
equivalence classes computed independently, partitioning the
nodes.  The shortest-path lines are validated against the
proved specification per case by naive enumeration of simple
paths (valid when no negative cycle interferes): Dijkstra
distances with the -1 unreachable sentinel, Bellman-Ford
distances/reachability or none exactly when a negative simple
cycle is reachable from the start, Floyd-Warshall rows equal
to the per-source specification or none exactly when a
negative simple cycle exists anywhere, and A* paths that are
valid walks of optimal cost under an asserted-admissible
heuristic (zero heuristic included, its cost checked against
the Dijkstra distance); the exact A* path restates the surface
tie discipline (f, then smaller node id) via a textbook heap,
since the Lean model abstracts the frontier away.  The MST
lines restate the surface Kruskal sort/tie/normalisation and
Prim frontier tie discipline (weight, then endpoints) to pin
the exact deterministic edge order the Lean model abstracts
away (accepted edges in reverse processing order there; the
Prim process model abstracts the heap to extract-min), and
the MST oracle
additionally validates the proved specification on every
case: the output is a forest spanning exactly the input
components (Kruskal) or the start component (Prim), of
weight equal to the brute-force minimum over all edge
subsets.  A case
changed on either side alone fails.  Every run also self-tests the mismatch path:
one expected line is flipped in memory and the comparison
must report a mismatch.

Generated axis: beyond the hand-written table, a
seeded generator (own LCG, no library randomness, so
every run is reproducible) appends generated cases on
every axis above -- small-alphabet strings, directed
graphs, weighted graphs (negative edges where the
specification allows them; A* heuristics drawn between
0 and the exact distance-to-goal, hence admissible
with h[goal] = 0 and usually inconsistent), MST edge
sets with self-loops/duplicates, and integer lists
with duplicates and negatives.  The default seed is
fixed for CI; XPHAGE_LINKAGE_SEED=<int> selects a
different generated family, so the axis is a family
of case tables rather than one table.  The generated
cases are judged by the same independent oracles,
including their specification assertions (topo/SCC/
shortest-path/MST validation per case).  Source for
the generated-testing shape: Claessen & Hughes,
"QuickCheck: A Lightweight Tool for Random Testing
of Haskell Programs", ICFP 2000, pp. 268-279; the
generator and oracles here are this project's own,
with no shrinking.

Honest scope: each run is still finite; it ties the surface
to the proved specification on these cases (overlapping
matches, empty pattern, isolated node, duplicate edges,
self-loop and prefix-hidden cycles, mutual cycles, SCCs
joined by a bridge, duplicates and negatives
in both heap directions, zero-weight and tied shortest paths,
negative edges, reachable and unreachable negative cycles,
unreachable goals, disconnected MST forest, tied MST
weights, MST self-loops and negative weights, Prim
unreachable nodes), it is
not a proof that the surface refines the
model on every input (translation-validation spirit: Pnueli,
Siegel & Singerman, TACAS 1998).  No whole-language or
Rust-level claim; the limitations section stays.

Usage: XPHAGE=<compiler> [XPHAGE_LINKAGE_SEED=<int>]
       python3 tests/formal/check_algo_linkage.py [repo-root]
Exit: 0 when every case agrees, 1 on any mismatch.
"""

import os
import subprocess
import sys
import tempfile
from collections import deque
from itertools import permutations
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]
XPHAGE = os.environ.get("XPHAGE", str(ROOT / "build" / "std" / "xphage"))

KMP_CASES = [
    ("aaaa", "aa"),
    ("hello", "ll"),
    ("abcababcab", "ab"),
    ("mississippi", "issi"),
    ("abababaca", "ababaca"),
    ("aaaaaa", "aaaa"),
    ("hello", "z"),
    ("hello", ""),
    ("hi", "hello"),
    ("", "a"),
    ("abcabcabc", "abcabc"),
]
PI_PATTERNS = ["ababaca", "aaaa", "abcab", "a", "issi", "abcabc"]

# adjacency lists; node ids 0..n-1
BFS_CASES = [
    ([[1, 2], [3], [3], [4], [], []], 0),
    ([[1, 2], [3], [3], [4], [], []], 5),
    ([[1], [0, 2], [3], []], 0),
    ([[], [2], [1]], 1),
    ([[1, 1, 2], [2], []], 0),
]

# adjacency lists; node ids 0..n-1
TOPO_CASES = [
    [[1, 2], [3], [3], [4], [], []],          # golden DAG + isolated
    [[1], [0]],                               # 2-cycle
    [[0]],                                    # self-loop
    [[1], [2], [1]],                          # cycle behind a prefix
    [[1, 1], []],                             # duplicate edge
    [],                                       # empty graph
    [[], [], []],                             # all isolated
    [[2], [2], [3], []],                      # diamond-ish, ready order
    [[], [0], [1], [2]],                      # chain against id order
    [[1, 3], [2], [3], [4], []],              # layered DAG
    [[1], [2], [0], [4], []],                 # cycle + acyclic part
]

# adjacency lists; node ids 0..n-1
SCC_CASES = [
    [[1], [2], [0]],                          # mutual 3-cycle
    [[1, 2], [3], [3], [4], [], []],          # DAG: all singletons
    [[0, 1], [1]],                            # self-loops
    [[1], [0, 2], [3], [2]],                  # two SCCs, bridge 1->2
    [[], [], []],                             # isolated nodes
    [],                                       # empty graph
    [[1], [2], [1, 3], [4], [3]],             # singleton + two SCCs
    [[1, 1], [0, 0]],                         # duplicate edges, mutual
]

# (sorted values, queries) for lower/upper/count bounds
# (values, windows) for prefix sums / range sum
# (values, indices) for kth-smallest; out-of-range indices
# included on both sides
QUICKSELECT_CASES = [
    ([5, 1, 4, 1, 3], [0, 2, 4, 5, -1]),
    ([2, 2, 2], [0, 1, 3]),
    ([-2, 0, -5, 3], [1, 3]),
    ([7], [0, 1]),
    ([], [0, -1]),
    ([9, 8, 7, 6, 5, 4, 3, 2, 1], [0, 4, 8]),
]

NEXTPERM_CASES = [
    [1, 2, 3],
    [1, 3, 2],
    [3, 2, 1],
    [1, 1, 2],
    [2, 1, 1],
    [2, 3, 1],
    [],
    [7],
    [-1, 0, -1],
]

# (values, shifts) for rotate-left; wrapping and
# negative shifts included
ROTATE_CASES = [
    ([1, 2, 3, 4], [0, 1, 4, 6, -1, -6]),
    ([7], [3, -2]),
    ([], [0, 3]),
    ([5, 1, 4], [2]),
]

MEDIAN_CASES = [
    [5, 1, 4, 1, 3],
    [1, 2, 3, 4],
    [],
    [-3, 2],
    [7],
    [2, 2],
]

EXTREMUM_CASES = [
    [5, 1, 4, 1, 3],
    [],
    [3],
    [-2, 0, -5, 3, 3],
    [1, 2, 2, 5],
    [1, 3, 2],
]

PREFIX_CASES = [
    ([3, 1, 7, 0, 4], [(0, 5), (1, 4), (2, 2), (0, 0)]),
    ([], [(0, 0)]),
    ([-2, 5, -1], [(0, 2), (1, 3)]),
]

BOUND_CASES = [
    ([1, 2, 2, 2, 5], [0, 2, 4, 5, 9]),
    ([], [3]),
    ([3], [3, 4]),
    ([-5, -2, 0, 3, 3], [-5, 3, 4]),
    ([1, 1, 1, 1], [1, 2]),
]

HEAP_CASES = [
    [5, 1, 4, 1, 3],
    [7, 2, 9, 2, 5, 2, 8, 1],
    [3],
    [],
    [9, 8, 7, 6, 5, 4, 3, 2, 1],
    [-2, 0, -5, 3, 3],
]


def oracle_pi(pat):
    out = []
    for i in range(len(pat)):
        s = pat[: i + 1]
        best = 0
        for k in range(1, len(s)):
            if s[:k] == s[len(s) - k:]:
                best = k
        out.append(best)
    return out


def oracle_kmp(text, pat):
    if not pat or len(pat) > len(text):
        return []
    return [i for i in range(len(text) - len(pat) + 1)
            if text[i:i + len(pat)] == pat]


def oracle_bfs(adj, start):
    seen = {start}
    order = []
    q = deque([start])
    while q:
        u = q.popleft()
        order.append(u)
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                q.append(w)
    return order


def oracle_topo(adj):
    """Exact surface Kahn order (indegree queue), validated
    against the proved specification: a returned order must
    be a permutation of the nodes with every edge pointing
    forward; none must coincide with an independently
    detected directed cycle (DFS colours).  Returns the
    order list, or None on a cycle."""
    n = len(adj)
    indeg = [0] * n
    for u in range(n):
        for w in adj[u]:
            indeg[w] += 1
    q = deque(u for u in range(n) if indeg[u] == 0)
    order = []
    while q:
        u = q.popleft()
        order.append(u)
        for w in adj[u]:
            indeg[w] -= 1
            if indeg[w] == 0:
                q.append(w)
    # independent cycle detection
    color = [0] * n  # 0 unvisited, 1 on stack, 2 done
    has_cycle = False

    def dfs(u):
        nonlocal has_cycle
        color[u] = 1
        for w in adj[u]:
            if color[w] == 1:
                has_cycle = True
            elif color[w] == 0:
                dfs(w)
        color[u] = 2

    for u in range(n):
        if color[u] == 0:
            dfs(u)
    if len(order) != n:
        assert has_cycle, f"topo none but no cycle: {adj}"
        return None
    assert not has_cycle, f"topo order but cycle exists: {adj}"
    assert sorted(order) == list(range(n)), f"not a permutation: {adj}"
    pos = {v: i for i, v in enumerate(order)}
    for u in range(n):
        for w in adj[u]:
            assert pos[u] < pos[w], f"edge {u}->{w} backward: {adj}"
    return order


def oracle_scc(adj):
    """Exact surface Kosaraju component order (finish order
    on the graph, assignment on the reversed graph in
    reverse finish order, each component sorted), validated
    against the proved specification: the component sets
    must equal the mutual-reachability equivalence classes
    computed independently, partitioning the nodes."""
    n = len(adj)
    # independent specification: mutual-reachability classes
    reach = []
    for a in range(n):
        seen = {a}
        stack = [a]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        reach.append(seen)
    classes = {frozenset(b for b in range(n)
                          if b in reach[a] and a in reach[b])
               for a in range(n)}
    # Kosaraju order, as documented on the surface
    rev = [[] for _ in range(n)]
    for u in range(n):
        for w in adj[u]:
            rev[w].append(u)
    seen = [False] * n
    finish = []
    for s in range(n):
        if seen[s]:
            continue
        seen[s] = True
        stack = [(s, 0)]
        while stack:
            u, idx = stack[-1]
            if idx < len(adj[u]):
                stack[-1] = (u, idx + 1)
                w = adj[u][idx]
                if not seen[w]:
                    seen[w] = True
                    stack.append((w, 0))
            else:
                finish.append(u)
                stack.pop()
    assigned = [False] * n
    comps = []
    for s in reversed(finish):
        if assigned[s]:
            continue
        assigned[s] = True
        comp = []
        stack = [s]
        while stack:
            u = stack.pop()
            comp.append(u)
            for w in rev[u]:
                if not assigned[w]:
                    assigned[w] = True
                    stack.append(w)
        comps.append(sorted(comp))
    assert {frozenset(c) for c in comps} == classes, \
        f"scc sets != mutual-reachability classes: {adj}"
    assert sorted(x for c in comps for x in c) == list(range(n)), \
        f"scc not a partition: {adj}"
    assert all(c and c == sorted(c) for c in comps), \
        f"scc component empty or unsorted: {adj}"
    return comps


def oracle_heapify_layout(vals, largest):
    """Exact Vec layout after heapify_dir: bottom-up sift-down
    from len//2 - 1 to 0, choosing the before-most child."""
    a = list(vals)
    n = len(a)

    def before(x, y):
        return y < x if largest else x < y

    def sift_down(i):
        while True:
            left, right, top = 2 * i + 1, 2 * i + 2, i
            if left < n and before(a[left], a[top]):
                top = left
            if right < n and before(a[right], a[top]):
                top = right
            if top == i:
                return
            a[i], a[top] = a[top], a[i]
            i = top

    i = n // 2
    while i > 0:
        i -= 1
        sift_down(i)
    return a


# weighted adjacency: rows of (neighbour, weight); node ids 0..n-1
DIJKSTRA_CASES = [
    ([[(1, 4), (2, 1)], [(3, 1)], [(1, 2), (3, 5)], [], []], 0),
    ([[(1, 0), (2, 5)], [(2, 0)], []], 0),          # zero weights
    ([[(1, 1), (2, 1)], [(3, 1)], [(3, 1)], []], 0),  # tie
    ([[], [(0, 3)]], 0),                            # unreachable
    ([[(0, 0), (1, 7), (1, 2)], []], 0),           # self-loop, dup
]

BF_CASES = [
    ([[(1, 4), (2, 5)], [(2, -3)], [(3, 2)], []], 0),  # neg edge
    ([[(1, 1)], [(2, -2)], [(1, 1)], []], 0),       # reachable neg cycle
    ([[(1, 2)], [], [(3, -2)], [(2, 1)]], 0),       # unreachable neg cycle
    ([[(0, -1), (1, 3)], []], 0),                   # neg self-loop
    ([[(1, 1)], [(2, -1)], [(1, 1), (3, 4)], []], 0),  # zero cycle
]

FLOYD_CASES = [
    [[(1, 4), (2, 1)], [(3, 1)], [(1, 2), (3, 5)], [], []],
    [[(1, 3)], [(2, -2)], [(0, 4)]],                # neg edge, no neg cycle
    [[(1, 1)], [(0, -3)]],                          # negative cycle
    [[(1, 1)], [(0, -3)], []],                      # neg cycle + isolated
    [],                                              # empty graph
]

# (wadj, start, goal, heuristic); heuristics admissible, asserted
ASTAR_CASES = [
    ([[(1, 4), (2, 1)], [(3, 1)], [(1, 2), (3, 5)], [], []],
     0, 3, [4, 1, 3, 0, 0]),
    ([[(1, 4), (2, 1)], [(3, 1)], [(1, 2), (3, 5)], [], []],
     0, 3, [0, 0, 0, 0, 0]),                        # zero h = Dijkstra
    ([[(1, 1)], [], []], 0, 2, [0, 0, 0]),          # unreachable goal
    ([[(1, 1)], []], 0, 0, [0, 0]),                 # start is goal
    ([[(1, 1), (2, 1)], [(3, 1)], [(3, 1)], []],
     0, 3, [0, 0, 0, 0]),                           # tie, smaller node
    ([[(1, 3), (2, 1)], [(3, 10)], [(1, 1)], []],
     0, 3, [12, 0, 11, 0]),  # admissible, inconsistent:
                             # node 1 expanded at g=3, improved
                             # to g=2 via node 2, re-expanded;
                             # optimal path 0 2 1 3, cost 12
]


def spec_dist(wadj, start):
    """Naive specification: minimum cost over all simple paths
    from start (DFS enumeration), None where unreachable.
    Equals the shortest-walk distance whenever no negative
    cycle is reachable, which the callers assert separately."""
    n = len(wadj)
    best = [None] * n

    def dfs(u, cost, seen):
        if best[u] is None or cost < best[u]:
            best[u] = cost
        for v, w in wadj[u]:
            if v not in seen:
                dfs(v, cost + w, seen | {v})

    dfs(start, 0, {start})
    return best


def has_negative_cycle(wadj, sources):
    """Independent check: a negative simple cycle reachable
    from any of `sources`, by enumerating simple paths and
    closing them back to their start node."""
    n = len(wadj)
    reach = set()
    stack = list(sources)
    while stack:
        u = stack.pop()
        if u not in reach:
            reach.add(u)
            stack.extend(v for v, _ in wadj[u])
    for s in reach:
        # simple paths s -> ... -> u, then an edge u -> s
        def dfs(u, cost, seen):
            for v, w in wadj[u]:
                if v == s and cost + w < 0:
                    return True
                if v not in seen and dfs(v, cost + w, seen | {v}):
                    return True
            return False

        if dfs(s, 0, {s}):
            return True
    return False


def oracle_dijkstra(wadj, start):
    assert all(w >= 0 for row in wadj for _, w in row)
    return [-1 if d is None else d for d in spec_dist(wadj, start)]


def oracle_bellman_ford(wadj, start):
    """Distances with 'x' for unreachable, or None exactly when
    a negative cycle is reachable from start (both directions
    asserted against the enumeration oracle)."""
    if has_negative_cycle(wadj, [start]):
        return None
    return ["x" if d is None else d for d in spec_dist(wadj, start)]


def oracle_floyd(wadj):
    """One row per source (per-source specification), or None
    exactly when a negative cycle exists anywhere."""
    if has_negative_cycle(wadj, list(range(len(wadj)))):
        return None
    return [["x" if d is None else d for d in spec_dist(wadj, i)]
            for i in range(len(wadj))]


def oracle_astar(wadj, start, goal, heur):
    """Exact surface path via textbook heap (f, then node id),
    validated against the proved specification: heuristic
    admissible, path a valid walk, cost optimal by enumeration
    (and, for zero heuristic, equal to the Dijkstra distance)."""
    import heapq

    assert all(w >= 0 for row in wadj for _, w in row)
    for v in range(len(wadj)):
        rest = spec_dist(wadj, v)[goal]
        if rest is not None:
            assert heur[v] <= rest, f"inadmissible h: {wadj} {heur}"
    dist = spec_dist(wadj, start)[goal]
    g = {start: 0}
    parent = {start: -1}
    heap = [(heur[start], start)]
    path = None
    while heap:
        f, u = heapq.heappop(heap)
        if g[u] + heur[u] != f:
            continue
        if u == goal:
            path = []
            cur = goal
            while cur != -1:
                path.append(cur)
                cur = parent[cur]
            path.reverse()
            break
        for v, w in wadj[u]:
            ng = g[u] + w
            if v not in g or ng < g[v]:
                g[v] = ng
                parent[v] = u
                heapq.heappush(heap, (ng + heur[v], v))
    if dist is None:
        assert path is None, f"astar path to unreachable goal: {wadj}"
        return None
    assert path is not None and path[0] == start and path[-1] == goal
    cost = 0
    for a, b in zip(path, path[1:]):
        ws = [w for v, w in wadj[a] if v == b]
        assert ws, f"astar path uses non-edge {a}->{b}: {wadj}"
        cost += min(ws)
    assert cost == dist, f"astar cost {cost} != optimal {dist}: {wadj}"
    if all(h == 0 for h in heur):
        assert cost == oracle_dijkstra(wadj, start)[goal]
    return path



# (node count, undirected edges (u, v, weight))
KRUSKAL_CASES = [
    (4, [(0, 1, 4), (0, 2, 1), (2, 1, 2), (1, 3, 1), (2, 3, 5)]),
    (6, [(0, 1, 5), (2, 3, 7), (3, 4, 1)]),  # forest + isolated
    (4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1),
         (0, 2, 1)]),                        # all ties
    (3, [(0, 0, -10), (0, 1, -2), (1, 2, -3),
         (0, 2, 4)]),                        # self-loop, negatives
    (1, []),                                 # single node
    (0, []),                                 # empty
    (1, [(0, 0, 5)]),                        # only a self-loop
    (3, [(2, 0, 3), (0, 2, 1), (2, 1, 2),
         (1, 0, 2)]),                        # duplicates, reversed
]

# (node count, undirected edges, start); adjacency built
# in both directions, as the surface contract requires
PRIM_CASES = [
    (4, [(0, 1, 4), (0, 2, 1), (2, 1, 2), (1, 3, 1),
         (2, 3, 5)], 0),
    (6, [(0, 1, 5), (2, 3, 7), (3, 4, 1)], 2),  # unreachable nodes
    (4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1),
         (0, 2, 1)], 3),                        # all ties
    (3, [(0, 0, -10), (0, 1, -2), (1, 2, -3),
         (0, 2, 4)], 0),                        # self-loop, negatives
    (1, [], 0),                                 # single node
    (3, [(0, 1, 2)], 2),                        # isolated start
]


def dsu_components(n, edges):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u, v, _w in edges:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    return [find(x) for x in range(n)]


def brute_min_forest_weight(n, edges, nodes=None):
    """Minimum weight over all edge subsets that form a
    forest spanning exactly the input components (or, with
    `nodes`, spanning that node set, which must be one
    component).  Independent of any greedy algorithm."""
    from itertools import combinations
    cand = [(u, v, w) for u, v, w in edges if u != v]
    if nodes is not None:
        # Prim optimum is inside the start component only;
        # negative edges elsewhere must not lower it.
        cand = [(u, v, w) for u, v, w in cand
                if u in nodes and v in nodes]
    if nodes is None:
        target = dsu_components(n, edges)
        # component identity up to relabelling: same partition
        def spans(sub):
            comp = dsu_components(n, sub)
            return all((comp[a] == comp[b]) == (target[a] == target[b])
                       for a in range(n) for b in range(n))
    else:
        def spans(sub):
            comp = dsu_components(n, sub)
            return len({comp[x] for x in nodes}) == 1
    best = None
    for r in range(len(cand) + 1):
        for sub in combinations(cand, r):
            # forest: no edge joins already-connected nodes
            parent = list(range(n))

            def find(x):
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            ok = True
            for u, v, _w in sub:
                if find(u) == find(v):
                    ok = False
                    break
                parent[find(u)] = find(v)
            if ok and spans(list(sub)):
                weight = sum(w for _u, _v, w in sub)
                if best is None or weight < best:
                    best = weight
    assert best is not None
    return best


def oracle_kruskal(n, edges):
    """Exact surface order (weight, min endpoint, max
    endpoint; normalised output), validated against the
    proved specification and the brute-force optimum."""
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    out = []
    for u, v, w in sorted(edges,
                          key=lambda e: (e[2], min(e[0], e[1]),
                                         max(e[0], e[1]))):
        if u == v:
            continue
        if find(u) != find(v):
            parent[find(u)] = find(v)
            out.append((min(u, v), max(u, v), w))
    # specification: forest spanning exactly the input
    # components, of brute-force minimum weight
    comp_in = dsu_components(n, edges)
    comp_out = dsu_components(n, out)
    assert all((comp_in[a] == comp_in[b]) ==
               (comp_out[a] == comp_out[b])
               for a in range(n) for b in range(n)), (n, edges, out)
    assert sum(w for _u, _v, w in out) == \
        brute_min_forest_weight(n, edges), (n, edges, out)
    return out


def oracle_prim(n, edges, start):
    """Exact surface frontier discipline (weight, from, to)
    via a textbook heap, validated against the proved
    specification: a spanning tree of the start component
    of brute-force minimum weight (the Kruskal optimum)."""
    import heapq
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        adj[u].append((v, w))
        if v != u:
            adj[v].append((u, w))
    visited = [False] * n
    heap = [(0, start, start)]
    out = []
    while heap:
        w, frm, to = heapq.heappop(heap)
        if visited[to]:
            continue
        visited[to] = True
        if frm != to:
            out.append((frm, to, w))
        for nbr, nw in adj[to]:
            if not visited[nbr]:
                heapq.heappush(heap, (nw, to, nbr))
    comp = [x for x in range(n)
            if dsu_components(n, edges)[x] ==
            dsu_components(n, edges)[start]]
    assert sorted({start} | {x for e in out for x in e[:2]}) == comp, \
        (n, edges, start, out)
    assert len(out) == len(comp) - 1, (n, edges, start, out)
    assert sum(w for _u, _v, w in out) == \
        brute_min_forest_weight(n, edges, nodes=comp), \
        (n, edges, start, out)
    return out



# ------------------------------------------------------------------
# Generated axis: deterministic seeded case family appended to
# every hand-written table above.  Own LCG so the family is
# reproducible across Python versions; XPHAGE_LINKAGE_SEED
# selects a different family (default fixed for CI).
# ------------------------------------------------------------------

def _linkage_seed():
    raw = os.environ.get("XPHAGE_LINKAGE_SEED", "20261225")
    try:
        return int(raw)
    except ValueError:
        print(f"XPHAGE_LINKAGE_SEED not an integer: {raw!r}")
        sys.exit(2)


GENERATED_SEED = _linkage_seed()
GENERATED_CASES = 0


class _Gen:
    """Small deterministic generator (Numerical Recipes LCG
    constants); modulo bias is irrelevant for case shapes."""

    def __init__(self, seed):
        self.state = seed & 0x7FFFFFFF or 1

    def next(self):
        self.state = (1103515245 * self.state + 12345) & 0x7FFFFFFF
        return self.state

    def randint(self, lo, hi):
        return lo + self.next() % (hi - lo + 1)

    def chance(self, num, den):
        return self.next() % den < num

    def word(self, alphabet, lo, hi):
        return "".join(alphabet[self.randint(0, len(alphabet) - 1)]
                       for _ in range(self.randint(lo, hi)))

    def ints(self, lo_len, hi_len, lo, hi):
        return [self.randint(lo, hi)
                for _ in range(self.randint(lo_len, hi_len))]

    def graph(self, lo_n, hi_n, num, den):
        n = self.randint(lo_n, hi_n)
        return [[v for v in range(n) if self.chance(num, den)]
                for _ in range(n)]

    def wgraph(self, lo_n, hi_n, num, den, lo_w, hi_w):
        n = self.randint(lo_n, hi_n)
        return [[(v, self.randint(lo_w, hi_w))
                 for v in range(n) if self.chance(num, den)]
                for _ in range(n)]


def _extend_generated_cases():
    global GENERATED_CASES
    g = _Gen(GENERATED_SEED)
    added = 0

    for _ in range(12):
        PI_PATTERNS.append(g.word("abc", 1, 8)); added += 1
    for _ in range(16):
        KMP_CASES.append((g.word("ab", 0, 12),
                          g.word("ab", 0, 5))); added += 1
    for _ in range(12):
        adj = g.graph(1, 7, 1, 3)
        BFS_CASES.append((adj, g.randint(0, len(adj) - 1)))
        added += 1
    for _ in range(16):
        TOPO_CASES.append(g.graph(0, 7, 1, 4)); added += 1
    for _ in range(16):
        SCC_CASES.append(g.graph(0, 7, 1, 3)); added += 1
    for _ in range(12):
        wadj = g.wgraph(1, 6, 1, 3, 0, 9)
        DIJKSTRA_CASES.append((wadj, g.randint(0, len(wadj) - 1)))
        added += 1
    for _ in range(12):
        wadj = g.wgraph(1, 6, 1, 3, -3, 6)
        BF_CASES.append((wadj, g.randint(0, len(wadj) - 1)))
        added += 1
    for _ in range(8):
        FLOYD_CASES.append(g.wgraph(0, 5, 1, 3, -3, 6))
        added += 1
    for _ in range(16):
        wadj = g.wgraph(1, 6, 1, 3, 0, 9)
        start = g.randint(0, len(wadj) - 1)
        goal = g.randint(0, len(wadj) - 1)
        # admissible by construction: 0 <= h[v] <= exact
        # distance v -> goal (0 where unreachable, and
        # h[goal] = 0); usually inconsistent.
        heur = []
        for v in range(len(wadj)):
            exact = spec_dist(wadj, v)[goal]
            heur.append(0 if exact is None
                        else g.randint(0, exact))
        ASTAR_CASES.append((wadj, start, goal, heur))
        added += 1
    for _ in range(10):
        n = g.randint(0, 6)
        edges = [(g.randint(0, n - 1), g.randint(0, n - 1),
                  g.randint(-3, 9))
                 for _ in range(g.randint(0, 9))] if n else []
        KRUSKAL_CASES.append((n, edges)); added += 1
    for _ in range(10):
        n = g.randint(1, 6)
        edges = [(g.randint(0, n - 1), g.randint(0, n - 1),
                  g.randint(-3, 9))
                 for _ in range(g.randint(0, 9))]
        PRIM_CASES.append((n, edges, g.randint(0, n - 1)))
        added += 1
    for _ in range(10):
        HEAP_CASES.append(g.ints(0, 9, -5, 9)); added += 1
    for _ in range(10):
        vals = sorted(g.ints(0, 9, -5, 9))
        BOUND_CASES.append(
            (vals, [g.randint(-6, 10) for _ in range(3)]))
        added += 1
    for _ in range(8):
        vals = g.ints(0, 8, -5, 9)
        windows = []
        for _ in range(3):
            lo = g.randint(0, len(vals))
            windows.append((lo, g.randint(lo, len(vals))))
        PREFIX_CASES.append((vals, windows)); added += 1
    for _ in range(10):
        EXTREMUM_CASES.append(g.ints(0, 9, -5, 9)); added += 1
    for _ in range(10):
        vals = g.ints(0, 9, -5, 9)
        QUICKSELECT_CASES.append(
            (vals, [g.randint(-1, len(vals)) for _ in range(3)]))
        added += 1
    for _ in range(12):
        NEXTPERM_CASES.append(g.ints(0, 7, -2, 3)); added += 1
    for _ in range(10):
        ROTATE_CASES.append(
            (g.ints(0, 8, -5, 9),
             [g.randint(-10, 10) for _ in range(3)]))
        added += 1
    for _ in range(12):
        MEDIAN_CASES.append(g.ints(0, 9, -5, 9)); added += 1
    GENERATED_CASES = added


_extend_generated_cases()


def fmt(label, vals):
    return label + "".join(f" {v}" for v in vals)


def expected_lines():
    lines = []
    for pat in PI_PATTERNS:
        lines.append(fmt(f"pi_{pat}", oracle_pi(pat)))
    for text, pat in KMP_CASES:
        lines.append(fmt(f"kmp_{text}_{pat}", oracle_kmp(text, pat)))
    for idx, (adj, start) in enumerate(BFS_CASES):
        lines.append(fmt(f"bfs{idx}_{start}", oracle_bfs(adj, start)))
    for idx, adj in enumerate(TOPO_CASES):
        order = oracle_topo(adj)
        if order is None:
            lines.append(f"topo{idx} none")
            lines.append(f"topo{idx}_cyc true")
        else:
            lines.append(fmt(f"topo{idx}", order))
            lines.append(f"topo{idx}_cyc false")
    for idx, adj in enumerate(SCC_CASES):
        comps = oracle_scc(adj)
        if not comps:
            lines.append(f"scc{idx} -")
        else:
            lines.append(f"scc{idx} " + ";".join(
                ",".join(str(x) for x in c) for c in comps))
    for idx, (wadj, start) in enumerate(DIJKSTRA_CASES):
        lines.append(fmt(f"dijkstra{idx}", oracle_dijkstra(wadj, start)))
    for idx, (wadj, start) in enumerate(BF_CASES):
        res = oracle_bellman_ford(wadj, start)
        lines.append(f"bf{idx} none" if res is None
                     else fmt(f"bf{idx}", res))
    for idx, wadj in enumerate(FLOYD_CASES):
        res = oracle_floyd(wadj)
        if res is None:
            lines.append(f"floyd{idx} none")
        elif not res:
            lines.append(f"floyd{idx} -")
        else:
            for i, row in enumerate(res):
                lines.append(fmt(f"floyd{idx}_{i}", row))
    for idx, (wadj, start, goal, heur) in enumerate(ASTAR_CASES):
        path = oracle_astar(wadj, start, goal, heur)
        lines.append(f"astar{idx} none" if path is None
                     else fmt(f"astar{idx}", path))
    for idx, (n, edges) in enumerate(KRUSKAL_CASES):
        out = oracle_kruskal(n, edges)
        lines.append(f"kruskal{idx} " + (" ".join(
            f"{u}-{v}:{w}" for u, v, w in out) if out else "-"))
    for idx, (n, edges, start) in enumerate(PRIM_CASES):
        out = oracle_prim(n, edges, start)
        lines.append(f"prim{idx} " + (" ".join(
            f"{u}-{v}:{w}" for u, v, w in out) if out else "-"))
    for idx, vals in enumerate(HEAP_CASES):
        lines.append(fmt(f"heapmin{idx}", sorted(vals)))
        lines.append(fmt(f"heapmax{idx}", sorted(vals, reverse=True)))
        lines.append(fmt(f"heapify_min{idx}", sorted(vals)))
        lines.append(fmt(f"heapify_max{idx}", sorted(vals, reverse=True)))
    for idx, vals in enumerate(HEAP_CASES):
        lines.append(fmt(f"heapify_layout_min{idx}",
                         oracle_heapify_layout(vals, False)))
        lines.append(fmt(f"heapify_layout_max{idx}",
                         oracle_heapify_layout(vals, True)))
    for idx, vals in enumerate(HEAP_CASES):
        lines.append(fmt(f"heapsort{idx}", sorted(vals)))
        lines.append(fmt(f"heapsort_desc{idx}",
                         sorted(vals, reverse=True)))
    import bisect
    for idx, (vals, queries) in enumerate(BOUND_CASES):
        for q in queries:
            lo = bisect.bisect_left(vals, q)
            hi = bisect.bisect_right(vals, q)
            lines.append(f"bound{idx}_{q} {lo} {hi} {hi - lo}")
    for idx, (vals, windows) in enumerate(PREFIX_CASES):
        pref = [0]
        for v in vals:
            pref.append(pref[-1] + v)
        lines.append(fmt(f"prefix{idx}", pref))
        for lo, hi in windows:
            lines.append(f"range{idx}_{lo}_{hi} {sum(vals[lo:hi])}")
    for idx, vals in enumerate(EXTREMUM_CASES):
        mn = min(vals) if vals else "none"
        mx = max(vals) if vals else "none"
        srt = "true" if vals == sorted(vals) else "false"
        lines.append(f"exmin{idx} {mn}")
        lines.append(f"exmax{idx} {mx}")
        lines.append(f"exsorted{idx} {srt}")
    for idx, (vals, ks) in enumerate(QUICKSELECT_CASES):
        srt = sorted(vals)
        for k in ks:
            want = srt[k] if 0 <= k < len(srt) else "none"
            lines.append(f"kth{idx}_{k} {want}")
    for idx, vals in enumerate(NEXTPERM_CASES):
        # specification oracle: the least distinct
        # permutation lexicographically above the input,
        # else reset to ascending
        above = [list(p) for p in set(permutations(vals))
                 if list(p) > vals]
        if above:
            lines.append(f"np{idx}b true")
            lines.append(fmt(f"np{idx}", min(above)))
        else:
            lines.append(f"np{idx}b false")
            lines.append(fmt(f"np{idx}", sorted(vals)))
    for idx, (vals, ks) in enumerate(ROTATE_CASES):
        for k in ks:
            if vals:
                sh = k % len(vals)
                want = vals[sh:] + vals[:sh]
            else:
                want = []
            lines.append(fmt(f"rot{idx}_{k}", want))
    for idx, vals in enumerate(MEDIAN_CASES):
        if not vals:
            lines.append(f"med{idx} none")
        else:
            srt = sorted(vals)
            mid = len(srt) // 2
            if len(srt) % 2 == 1:
                lines.append(f"med{idx} {srt[mid]}")
            else:
                pair = srt[mid - 1] + srt[mid]
                text = str(pair // 2) if pair % 2 == 0 else str(pair / 2)
                lines.append(f"med{idx} {text}")
    return lines


def gen_program():
    src = ['~link "algo"', ""]
    src.append("pulse show_ints(label: str, v: ref Vec<int>) {")
    src.append("    shadow line = label")
    src.append("    for i in 0..v.len() { line = f\"{line} {v.get(i)}\" }")
    src.append("    beam line")
    src.append("}")
    src.append("pulse show_scc(label: str, comps: ref Vec<Vec<int>>) {")
    src.append("    shadow line = label")
    src.append('    if comps.len() == 0 { line = f"{line} -" }')
    src.append("    for i in 0..comps.len() {")
    src.append("        atom comp = comps.get(i)")
    src.append('        if i == 0 { line = f"{line} " } else { line = f"{line};" }')
    src.append("        for j in 0..comp.len() {")
    src.append('            if j == 0 { line = f"{line}{comp.get(j)}" } else { line = f"{line},{comp.get(j)}" }')
    src.append("        }")
    src.append("    }")
    src.append("    beam line")
    src.append("}")
    src.append("pulse show_mst(label: str, v: ref Vec<(int, int, int)>) {")
    src.append("    if v.len() == 0 { beam f\"{label} -\"; return }")
    src.append("    shadow line = label")
    src.append("    for i in 0..v.len() {")
    src.append("        atom e = v.get(i)")
    src.append("        line = f\"{line} {e.0}-{e.1}:{e.2}\"")
    src.append("    }")
    src.append("    beam line")
    src.append("}")
    src.append("pulse wadj_new(n: int) -> Vec<Vec<(int, int)>> {")
    src.append("    shadow wadj: Vec<Vec<(int, int)>> = spawn Vec<Vec<(int, int)>> { }")
    src.append("    for i in 0..n {")
    src.append("        shadow row: Vec<(int, int)> = spawn Vec<(int, int)> { }")
    src.append("        wadj.push(row)")
    src.append("    }")
    src.append("    return wadj")
    src.append("}")
    src.append("pulse wadj_add(wadj: mut_ref Vec<Vec<(int, int)>>, u: int, v: int, w: int) {")
    src.append("    shadow row = wadj.get(u)")
    src.append("    row.push((v, w))")
    src.append("    wadj.set(u, row)")
    src.append("}")
    src.append("pulse show_dist(label: str, r: Option<GraphDistances>) {")
    src.append("    probe r {")
    src.append("        diverge Option.Some(sp) -> {")
    src.append("            shadow line = label")
    src.append("            for i in 0..sp.dist.len() {")
    src.append("                if sp.reachable.get(i) {")
    src.append('                    line = f"{line} {sp.dist.get(i)}"')
    src.append("                } else {")
    src.append('                    line = f"{line} x"')
    src.append("                }")
    src.append("            }")
    src.append("            beam line")
    src.append("        }")
    src.append('        diverge Option.None -> beam f"{label} none"')
    src.append("    }")
    src.append("}")
    src.append("pulse show_allpairs(label: str, r: Option<GraphAllPairs>) {")
    src.append("    probe r {")
    src.append("        diverge Option.Some(ap) -> {")
    src.append("            if ap.dist.len() == 0 { beam f\"{label} -\" }")
    src.append("            for i in 0..ap.dist.len() {")
    src.append('                shadow line = f"{label}_{i}"')
    src.append("                for j in 0..ap.dist.len() {")
    src.append("                    if ap.reachable.get(i).get(j) {")
    src.append('                        line = f"{line} {ap.dist.get(i).get(j)}"')
    src.append("                    } else {")
    src.append('                        line = f"{line} x"')
    src.append("                    }")
    src.append("                }")
    src.append("                beam line")
    src.append("            }")
    src.append("        }")
    src.append('        diverge Option.None -> beam f"{label} none"')
    src.append("    }")
    src.append("}")
    src.append("pulse show_opt_int(label: str, v: Option<int>) {")
    src.append("    probe v {")
    src.append('        diverge Option.Some(x) -> beam f"{label} {x}"')
    src.append('        diverge Option.None -> beam f"{label} none"')
    src.append("    }")
    src.append("}")
    src.append("pulse show_med(label: str, v: ref Vec<int>) {")
    src.append("    probe algo_median_int(v) {")
    src.append('        diverge Option.Some(m) -> beam f"{label} {m}"')
    src.append('        diverge Option.None -> beam f"{label} none"')
    src.append("    }")
    src.append("}")
    src.append("pulse main() {")
    for pat in PI_PATTERNS:
        src.append(f'    show_ints("pi_{pat}", algo_kmp_table("{pat}"))')
    for text, pat in KMP_CASES:
        src.append(
            f'    show_ints("kmp_{text}_{pat}", '
            f'algo_kmp_search("{text}", "{pat}"))')
    for idx, (adj, start) in enumerate(BFS_CASES):
        src.append(f"    shadow adj{idx}: Vec<Vec<int>> = spawn Vec<Vec<int>> {{ }}")
        for u, nbrs in enumerate(adj):
            src.append(f"    shadow r{idx}_{u}: Vec<int> = spawn Vec<int> {{ }}")
            for w in nbrs:
                src.append(f"    r{idx}_{u}.push({w})")
            src.append(f"    adj{idx}.push(r{idx}_{u})")
        src.append(f'    show_ints("bfs{idx}_{start}", graph_bfs(adj{idx}, {start}))')
    for idx, adj in enumerate(TOPO_CASES):
        src.append(f"    shadow tadj{idx}: Vec<Vec<int>> = spawn Vec<Vec<int>> {{ }}")
        for u, nbrs in enumerate(adj):
            src.append(f"    shadow tr{idx}_{u}: Vec<int> = spawn Vec<int> {{ }}")
            for w in nbrs:
                src.append(f"    tr{idx}_{u}.push({w})")
            src.append(f"    tadj{idx}.push(tr{idx}_{u})")
        src.append(f"    probe graph_topo_sort(tadj{idx}) {{")
        src.append(f'        diverge Option.Some(order) -> show_ints("topo{idx}", order)')
        src.append(f'        diverge Option.None -> beam "topo{idx} none"')
        src.append("    }")
        src.append(f'    beam f"topo{idx}_cyc {{graph_has_cycle(tadj{idx})}}"')
    for idx, adj in enumerate(SCC_CASES):
        src.append(f"    shadow sadj{idx}: Vec<Vec<int>> = spawn Vec<Vec<int>> {{ }}")
        for u, nbrs in enumerate(adj):
            src.append(f"    shadow sr{idx}_{u}: Vec<int> = spawn Vec<int> {{ }}")
            for w in nbrs:
                src.append(f"    sr{idx}_{u}.push({w})")
            src.append(f"    sadj{idx}.push(sr{idx}_{u})")
        src.append(f'    show_scc("scc{idx}", graph_scc(sadj{idx}))')
    for idx, (wadj, start) in enumerate(DIJKSTRA_CASES):
        src.append(f"    shadow dw{idx} = wadj_new({len(wadj)})")
        for u, row in enumerate(wadj):
            for v, w in row:
                src.append(f"    wadj_add(dw{idx}, {u}, {v}, {w})")
        src.append(f'    show_ints("dijkstra{idx}", graph_dijkstra(dw{idx}, {start}))')
    for idx, (wadj, start) in enumerate(BF_CASES):
        src.append(f"    shadow bw{idx} = wadj_new({len(wadj)})")
        for u, row in enumerate(wadj):
            for v, w in row:
                src.append(f"    wadj_add(bw{idx}, {u}, {v}, {w})")
        src.append(f'    show_dist("bf{idx}", graph_bellman_ford(bw{idx}, {start}))')
    for idx, wadj in enumerate(FLOYD_CASES):
        src.append(f"    shadow fw{idx} = wadj_new({len(wadj)})")
        for u, row in enumerate(wadj):
            for v, w in row:
                src.append(f"    wadj_add(fw{idx}, {u}, {v}, {w})")
        src.append(f'    show_allpairs("floyd{idx}", graph_floyd_warshall(fw{idx}))')
    for idx, (wadj, start, goal, heur) in enumerate(ASTAR_CASES):
        src.append(f"    shadow aw{idx} = wadj_new({len(wadj)})")
        for u, row in enumerate(wadj):
            for v, w in row:
                src.append(f"    wadj_add(aw{idx}, {u}, {v}, {w})")
        src.append(f"    shadow ah{idx}: Vec<int> = spawn Vec<int> {{ }}")
        for h in heur:
            src.append(f"    ah{idx}.push({h})")
        src.append(f"    probe graph_astar(aw{idx}, {start}, {goal}, ah{idx}) {{")
        src.append(f'        diverge Option.Some(path) -> show_ints("astar{idx}", path)')
        src.append(f'        diverge Option.None -> beam "astar{idx} none"')
        src.append("    }")
    for idx, (n, edges) in enumerate(KRUSKAL_CASES):
        src.append(
            f"    shadow ke{idx}: Vec<(int, int, int)> = "
            "spawn Vec<(int, int, int)> { }")
        for u, v, w in edges:
            src.append(f"    ke{idx}.push(({u}, {v}, {w}))")
        src.append(
            f'    show_mst("kruskal{idx}", graph_kruskal({n}, ke{idx}))')
    for idx, (n, edges, start) in enumerate(PRIM_CASES):
        src.append(f"    shadow pw{idx} = wadj_new({n})")
        for u, v, w in edges:
            src.append(f"    wadj_add(pw{idx}, {u}, {v}, {w})")
            if v != u:
                src.append(f"    wadj_add(pw{idx}, {v}, {u}, {w})")
        src.append(
            f'    show_mst("prim{idx}", graph_prim(pw{idx}, {start}))')
    for idx, vals in enumerate(HEAP_CASES):
        for kind, push, pop, heapify in [
            ("heapmin", "heap_push", "heap_pop", None),
            ("heapmax", "heap_max_push", "heap_max_pop", None),
            ("heapify_min", None, "heap_pop", "heapify"),
            ("heapify_max", None, "heap_max_pop", "heapify_max"),
        ]:
            src.append(f"    shadow h_{kind}{idx}: Vec<int> = spawn Vec<int> {{ }}")
            for v in vals:
                if push:
                    src.append(f"    {push}(h_{kind}{idx}, {v})")
                else:
                    src.append(f"    h_{kind}{idx}.push({v})")
            if heapify:
                src.append(f"    {heapify}(h_{kind}{idx})")
            src.append(f"    shadow out_{kind}{idx}: Vec<int> = spawn Vec<int> {{ }}")
            src.append(f"    while h_{kind}{idx}.len() > 0 {{")
            src.append(f"        probe {pop}(h_{kind}{idx}) {{")
            src.append(f"            diverge Option.Some(x) -> out_{kind}{idx}.push(x)")
            src.append("            diverge Option.None -> break")
            src.append("        }")
            src.append("    }")
            src.append(f'    show_ints("{kind}{idx}", out_{kind}{idx})')
    for idx, vals in enumerate(HEAP_CASES):
        for kind, heapify in [
            ("heapify_layout_min", "heapify"),
            ("heapify_layout_max", "heapify_max"),
        ]:
            src.append(f"    shadow h_{kind}{idx}: Vec<int> = spawn Vec<int> {{ }}")
            for v in vals:
                src.append(f"    h_{kind}{idx}.push({v})")
            src.append(f"    {heapify}(h_{kind}{idx})")
            src.append(f'    show_ints("{kind}{idx}", h_{kind}{idx})')
    for idx, vals in enumerate(HEAP_CASES):
        src.append(f"    shadow hs{idx}: Vec<int> = spawn Vec<int> {{ }}")
        for v in vals:
            src.append(f"    hs{idx}.push({v})")
        src.append(f'    show_ints("heapsort{idx}", heap_sort(hs{idx}))')
        src.append(
            f'    show_ints("heapsort_desc{idx}", heap_sort_desc(hs{idx}))')
    for idx, (vals, queries) in enumerate(BOUND_CASES):
        src.append(f"    shadow bd{idx}: Vec<int> = spawn Vec<int> {{ }}")
        for v in vals:
            src.append(f"    bd{idx}.push({v})")
        for q in queries:
            src.append(
                f'    beam f"bound{idx}_{q} {{algo_lower_bound(bd{idx}, {q})}}'
                f' {{algo_upper_bound(bd{idx}, {q})}}'
                f' {{algo_count_sorted(bd{idx}, {q})}}"')
    for idx, (vals, windows) in enumerate(PREFIX_CASES):
        src.append(f"    shadow pf{idx}: Vec<int> = spawn Vec<int> {{ }}")
        for v in vals:
            src.append(f"    pf{idx}.push({v})")
        src.append(
            f'    show_ints("prefix{idx}", algo_prefix_sum_int(pf{idx}))')
        for lo, hi in windows:
            src.append(
                f'    beam f"range{idx}_{lo}_{hi} '
                f'{{algo_range_sum_int(algo_prefix_sum_int(pf{idx}), {lo}, {hi})}}"')
    for idx, vals in enumerate(EXTREMUM_CASES):
        src.append(f"    shadow ex{idx}: Vec<int> = spawn Vec<int> {{ }}")
        for v in vals:
            src.append(f"    ex{idx}.push({v})")
        src.append(f'    show_opt_int("exmin{idx}", algo_min(ex{idx}))')
        src.append(f'    show_opt_int("exmax{idx}", algo_max(ex{idx}))')
        src.append(
            f'    beam f"exsorted{idx} {{algo_is_sorted(ex{idx})}}"')
    for idx, (vals, ks) in enumerate(QUICKSELECT_CASES):
        src.append(f"    shadow qs{idx}: Vec<int> = spawn Vec<int> {{ }}")
        for v in vals:
            src.append(f"    qs{idx}.push({v})")
        for k in ks:
            src.append(
                f'    show_opt_int("kth{idx}_{k}", '
                f'algo_kth_smallest(qs{idx}, {k}))')
    for idx, vals in enumerate(NEXTPERM_CASES):
        src.append(f"    shadow np{idx}: Vec<int> = spawn Vec<int> {{ }}")
        for v in vals:
            src.append(f"    np{idx}.push({v})")
        src.append(
            f'    beam f"np{idx}b {{algo_next_permutation_int(np{idx})}}"')
        src.append(f'    show_ints("np{idx}", np{idx})')
    for idx, (vals, ks) in enumerate(ROTATE_CASES):
        src.append(f"    shadow rot{idx}: Vec<int> = spawn Vec<int> {{ }}")
        for v in vals:
            src.append(f"    rot{idx}.push({v})")
        for k in ks:
            src.append(
                f'    show_ints("rot{idx}_{k}", '
                f'algo_rotate_left(rot{idx}, {k}))')
    for idx, vals in enumerate(MEDIAN_CASES):
        src.append(f"    shadow med{idx}: Vec<int> = spawn Vec<int> {{ }}")
        for v in vals:
            src.append(f"    med{idx}.push({v})")
        src.append(f'    show_med("med{idx}", med{idx})')
    src.append("}")
    return "\n".join(src) + "\n"


def compare(expected, got):
    return expected == got


def main():
    expected = expected_lines()
    # mismatch self-test: flipping one expected line must be caught
    flipped = list(expected)
    flipped[0] = flipped[0] + " 999"
    if compare(flipped, expected):
        print("SELF-TEST FAILED: flipped expectation not caught")
        return 1
    with tempfile.TemporaryDirectory() as td:
        prog = Path(td) / "algo_linkage.xp"
        prog.write_text(gen_program())
        env = dict(os.environ, XPHAGE_HOME=str(ROOT))
        run = subprocess.run(
            [XPHAGE, str(prog), "--backend=transpiler"],
            capture_output=True, text=True, env=env, timeout=300)
    got = [ln for ln in run.stdout.splitlines()
           if ln and not ln.startswith("[ok]") and not ln.startswith("[xp ")
           and not ln.startswith("[multi]")]
    if run.returncode != 0:
        print("compiler run failed", run.returncode)
        print(run.stdout[-2000:])
        print(run.stderr[-2000:])
        return 1
    if not compare(expected, got):
        print("MISMATCH: surface vs specification oracle")
        for e, g in zip(expected, got):
            if e != g:
                print(f"  expected: {e}")
                print(f"  got:      {g}")
        if len(expected) != len(got):
            print(f"  line counts: expected {len(expected)}, got {len(got)}")
        return 1
    print(f"algo linkage: {len(expected)} cases agree "
          f"(generated x{GENERATED_CASES} seed "
          f"{GENERATED_SEED}; "
          f"(pi x{len(PI_PATTERNS)}, kmp x{len(KMP_CASES)}, "
          f"bfs x{len(BFS_CASES)}, topo x{len(TOPO_CASES) * 2}, "
          f"scc x{len(SCC_CASES)}, "
          f"dijkstra x{len(DIJKSTRA_CASES)}, "
          f"bellman-ford x{len(BF_CASES)}, "
          f"floyd x{len(FLOYD_CASES)}, "
          f"astar x{len(ASTAR_CASES)}, "
          f"kruskal x{len(KRUSKAL_CASES)}, "
          f"prim x{len(PRIM_CASES)}, "
          f"heap x{len(HEAP_CASES) * 8}, "
          f"bounds x{sum(len(q) for _, q in BOUND_CASES)}, "
          f"prefix x{sum(1 + len(w) for _, w in PREFIX_CASES)}, "
          f"extremum x{len(EXTREMUM_CASES) * 3}, "
          f"quickselect x{sum(len(ks) for _, ks in QUICKSELECT_CASES)}, "
          f"nextperm x{len(NEXTPERM_CASES) * 2}, "
          f"rotate x{sum(len(ks) for _, ks in ROTATE_CASES)}, "
          f"median x{len(MEDIAN_CASES)}); "
          "mismatch self-test caught")
    return 0


if __name__ == "__main__":
    sys.exit(main())
