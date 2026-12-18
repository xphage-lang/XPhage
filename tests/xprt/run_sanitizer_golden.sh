#!/usr/bin/env bash
# Sanitizer leg (Stage 1b): the memory-heavy golden programs,
# transpiled and built with ASan+UBSan (+LeakSanitizer), must run
# clean with identical output. A leak, double free, or UB in the
# generated code or xprt fails here even when plain runs pass.
set -u
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
XPHAGE="${XPHAGE:-$ROOT/build/std/xphage}"
# ~link "world" etc. resolve against <repo>/library.
export XPHAGE_HOME="${XPHAGE_HOME:-$ROOT}"
CC="${CC:-cc}"; CXX="${CXX:-c++}"
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
cd "$TMP"
if ! "$CC" -std=c11 -g -O1 -fsanitize=address,undefined \
        -I"$ROOT/xprt" -c "$ROOT/xprt/xprt.c" -o xprt_asan.o 2>/dev/null; then
    echo "sanitizer-golden: sanitizers unavailable with $CC; SKIPPED (loud)"
    exit 0
fi
fail=0
check() { # name source expected
    "$XPHAGE" --emit=cpp "$2" >/dev/null 2>&1 || { echo "FAIL $1: emit"; fail=1; return; }
    "$CXX" -std=c++17 -g -O1 -fsanitize=address,undefined \
        -I"$ROOT/xprt" a.out_gen.cpp xprt_asan.o -lpthread -lm \
        -o "$1.asan" 2>/dev/null || { echo "FAIL $1: build"; fail=1; return; }
    out="$("./$1.asan" 2>&1)"; rc=$?
    if [ $rc -ne 0 ]; then echo "FAIL $1: exit $rc"; echo "$out" | head -20; fail=1
    elif [ "$out" != "$3" ]; then echo "FAIL $1: output [$out] != [$3]"; fail=1
    else echo "ok $1 (ASan/UBSan/LSan clean)"; fi
}
check memory_loops "$ROOT/tests/golden/stage5/memory_loops.xp" "500000
100000
200010000
320000"
check displaced_churn "$ROOT/tests/golden/stage7/displaced_churn.xp" "52000"
check escape_copies "$ROOT/tests/golden/memory/escape_copies.xp" "1
1
11
3
2
1"
check flux_aggregate "$ROOT/tests/golden/memory/flux_aggregate.xp" "2
5
5
hi
42"
check map_clone_remove "$ROOT/tests/golden/memory/map_clone_remove.xp" "1
1
2
1
0
0
1
0
1
1"
check realm_siblings "$ROOT/tests/golden/memory/realm_siblings.xp" "10
20
3
6
6
12
9
0
3
2
5
geo
1"
check temp_shapes "$ROOT/tests/golden/memory/temp_shapes.xp" "literal
1
1
1
1
1
x
2"
check stored_own_and_fn "$ROOT/tests/golden/memory/stored_own_and_fn.xp" "1
1
1
1"
check capsule_basic "$ROOT/tests/golden/memory/capsule_basic.xp" "nahid+aeon
10
nahid+aeon
frame
10"
check region_poly "$ROOT/tests/golden/memory/region_poly.xp" "17
18
3
2
190"
check capsule_nested_loop "$ROOT/tests/golden/memory/capsule_nested_loop.xp" "13
16
outer-inner
outer"
check world_handle_graph "$ROOT/tests/golden/memory/world_handle_graph.xp" "2
b
c
false
true
2
0
false
d
false"
check world_handle_basic "$ROOT/tests/golden/memory/world_handle_basic.xp" "2
100
true
90
50
false
true
true
true
true
enemy2
2"
# Lysogen Phase 5: small-vector inline storage growth/clone/free
# and move-vs-copy aggregate semantics under sanitizers.
check layout_small_vec "$ROOT/tests/golden/memory/layout_small_vec.xp" "20
0
49
64
361
0
999
361
19
0
42
12
33
3
777
p"
check layout_move_copy "$ROOT/tests/golden/memory/layout_move_copy.xp" "21
63
21
21
99
3
4
1
55"
check nested_tuple_vec_elem "$ROOT/tests/golden/parity/nested_tuple_vec_elem.xp" "1
2
3
5
80
9
2
1
2
2
1
7"
# Lysogen Phase 4: clean tri-modular trust-zone program
# (Logic + UI + Engine with Engine-zone FFI) under sanitizers.
"$XPHAGE" --emit=cpp "$ROOT/tests/golden/zone/clean_logic.xh" \
    "$ROOT/tests/golden/zone/clean_ui.xui" \
    "$ROOT/tests/golden/zone/clean_main.xp0" >/dev/null 2>&1
if "$CXX" -std=c++17 -g -O1 -fsanitize=address,undefined \
        -I"$ROOT/xprt" a.out_gen.cpp xprt_asan.o -lpthread -lm \
        -o zone_clean.asan 2>/dev/null; then
    out="$(./zone_clean.asan 2>&1)"; rc=$?
    if [ $rc -ne 0 ] || [ "$out" != "48" ]; then
        echo "FAIL zone_clean: exit $rc output [$out]"; fail=1
    else echo "ok zone_clean (ASan/UBSan/LSan clean)"; fi
else
    echo "FAIL zone_clean: build"; fail=1
fi
# Capsule arena runtime unit test (bump alloc, nesting, growth,
# bulk exit) under the same sanitizers.
if "$CC" -std=c11 -g -O1 -fsanitize=address,undefined \
        -I"$ROOT/xprt" "$ROOT/tests/xprt/test_capsule_arena.c" \
        xprt_asan.o -lpthread -lm -o capsule_arena.asan 2>/dev/null; then
    out="$(./capsule_arena.asan 2>&1)"; rc=$?
    if [ $rc -ne 0 ]; then echo "FAIL capsule_arena: exit $rc"; echo "$out" | head -20; fail=1
    else echo "ok capsule_arena (ASan/UBSan/LSan clean)"; fi
else
    echo "FAIL capsule_arena: build"; fail=1
fi
exit $fail
