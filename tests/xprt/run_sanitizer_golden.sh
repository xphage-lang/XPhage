#!/usr/bin/env bash
# Sanitizer leg (Stage 1b): the memory-heavy golden programs,
# transpiled and built with ASan+UBSan (+LeakSanitizer), must run
# clean with identical output. A leak, double free, or UB in the
# generated code or xprt fails here even when plain runs pass.
set -u
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
XPHAGE="${XPHAGE:-$ROOT/build/std/xphage}"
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
exit $fail
