#!/usr/bin/env bash
# Frontend fuzz campaign (Lysogen Phase 7): build the compiler
# with ASan+UBSan into build/fuzz/ (separate from build/std so
# the normal tree is never clobbered), then run the mutation
# fuzzer over the golden-suite seed corpus.
#
# Usage: bash tests/fuzz/run_fuzz.sh [iterations] [seed]
# Env:   CXX (default g++), FUZZ_TIMEOUT (seconds per input)
set -euo pipefail
cd "$(dirname "$0")/../.."

ITERATIONS="${1:-300}"
SEED="${2:-20261216}"
CXX="${CXX:-g++}"
BIN="build/fuzz/xphage"

# Rebuild only when a compiler/runtime source is newer than the
# sanitizer binary.
need_build=0
if [ ! -x "$BIN" ]; then
    need_build=1
else
    for f in src/runtime/*.cpp compiler/*/src/*.cpp compiler/*/include/*.hpp include/*.hpp xprt/xprt.c xprt/xprt.h; do
        if [ "$f" -nt "$BIN" ]; then need_build=1; break; fi
    done
fi

if [ "$need_build" = 1 ]; then
    if ! echo 'int main(){return 0;}' | "$CXX" -fsanitize=address,undefined -x c++ - -o /tmp/xphage-fuzz-probe 2>/dev/null; then
        echo "== fuzz SKIPPED (ASan/UBSan not available with $CXX) =="
        exit 0
    fi
    rm -f /tmp/xphage-fuzz-probe
    echo "== building sanitizer compiler -> $BIN =="
    mkdir -p build/fuzz/obj
    INCS="-Iinclude -Ixprt"
    for d in compiler/*/include; do INCS="$INCS -I$d"; done
    export CXX INCS
    # Parallel per-file compile: one serial g++ invocation over
    # every TU with sanitizers takes several minutes. Objects
    # are cached; an object rebuilds when its source or any
    # header is newer.
    NEWEST_HDR="$(ls -t compiler/*/include/*.hpp include/*.hpp xprt/xprt.h 2>/dev/null | head -1)"
    export NEWEST_HDR
    ls src/runtime/*.cpp compiler/*/src/*.cpp | \
    xargs -P "$(nproc 2>/dev/null || echo 2)" -I{} sh -c '
        obj="build/fuzz/obj/$(echo "{}" | tr / _).o"
        if [ -f "$obj" ] && [ "$obj" -nt "{}" ] && [ "$obj" -nt "$NEWEST_HDR" ]; then exit 0; fi
        # shellcheck disable=SC2086
        "$CXX" -std=c++17 -O1 -g -fno-omit-frame-pointer \
            -fsanitize=address,undefined \
            -Wno-unused-parameter -Wno-unused-function \
            $INCS -c "{}" -o "$obj"
    '
    # xprt is C11 (_Noreturn), not C++.
    if [ ! -f build/fuzz/obj/xprt_xprt.c.o ] || [ xprt/xprt.c -nt build/fuzz/obj/xprt_xprt.c.o ] || [ xprt/xprt.h -nt build/fuzz/obj/xprt_xprt.c.o ]; then
        "${CC:-gcc}" -std=c11 -O1 -g -fno-omit-frame-pointer \
            -fsanitize=address,undefined -Ixprt \
            -c xprt/xprt.c -o build/fuzz/obj/xprt_xprt.c.o
    fi
    # shellcheck disable=SC2086
    "$CXX" -fsanitize=address,undefined build/fuzz/obj/*.o \
        -lpthread -lm -o "$BIN"
fi

# The Lysogen-build fuzz mode links against the runtime archive.
make --no-print-directory xprt >/dev/null

python3 tests/fuzz/fuzz_frontend.py \
    --iterations "$ITERATIONS" --seed "$SEED" \
    --compiler "$PWD/$BIN" --timeout "${FUZZ_TIMEOUT:-10}"
