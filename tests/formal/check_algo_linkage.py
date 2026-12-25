#!/usr/bin/env python3
"""Algo stdlib linkage: Lean model spec vs the real surface.

The Lean formal core (tests/formal/lean/XPhageCore.lean) proves,
for every input, the KMP failure-function/search specification
(AlgoKMP), BFS soundness+completeness (AlgoGraph) and the
heap array-layout invariant in both directions
(AlgoHeapArr, bottom-up heapifyDir included) for functional
models of library/algo/algo.xh.
This check is the mechanical refinement step between that
model and the surface: it generates one XPhage program
exercising algo_kmp_table / algo_kmp_search, graph_bfs and
the min/max heap push/pop/heapify surface on a fixed case
table, runs it with the real compiler, and compares every
line against an independent Python oracle written from the
specification (naive longest-proper-border, naive occurrence
scan, textbook BFS queue, sorted drain) -- not from the
surface algorithm; the exact heapify layout lines restate
the heapify_dir loop itself (i = len/2, decrement, sift
down), since the layout is the specification there.  A case
changed on either side alone fails.  Every run also self-tests the mismatch path:
one expected line is flipped in memory and the comparison
must report a mismatch.

Honest scope: the case table is finite; it ties the surface
to the proved specification on these cases (overlapping
matches, empty pattern, isolated node, duplicate edges,
duplicates and negatives in both heap directions), it is
not a proof that the surface refines the
model on every input (translation-validation spirit: Pnueli,
Siegel & Singerman, TACAS 1998).  No whole-language or
Rust-level claim; the limitations section stays.

Usage: XPHAGE=<compiler> python3 tests/formal/check_algo_linkage.py [repo-root]
Exit: 0 when every case agrees, 1 on any mismatch.
"""

import os
import subprocess
import sys
import tempfile
from collections import deque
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
    return lines


def gen_program():
    src = ['~link "algo"', ""]
    src.append("pulse show_ints(label: str, v: ref Vec<int>) {")
    src.append("    shadow line = label")
    src.append("    for i in 0..v.len() { line = f\"{line} {v.get(i)}\" }")
    src.append("    beam line")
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
          f"(pi x{len(PI_PATTERNS)}, kmp x{len(KMP_CASES)}, "
          f"bfs x{len(BFS_CASES)}, heap x{len(HEAP_CASES) * 6}); "
          "mismatch self-test caught")
    return 0


if __name__ == "__main__":
    sys.exit(main())
