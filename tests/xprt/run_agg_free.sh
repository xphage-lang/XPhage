#!/usr/bin/env bash
# xprt_agg_free C-level test under ASan/UBSan (+LeakSanitizer)
# where the toolchain supports it; otherwise a plain build still
# runs the functional checks (loudly noted, never a silent skip
# of the sanitizer leg).
set -eu
DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/../.." && pwd)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
CC="${CC:-cc}"
if "$CC" -std=c11 -g -O1 -fsanitize=address,undefined \
        -I"$ROOT/xprt" "$ROOT/xprt/xprt.c" "$DIR/test_agg_free.c" \
        -o "$WORK/test_agg_free" -lm -lpthread 2>"$WORK/build.log"; then
    echo "agg_free: ASan/UBSan build"
    ASAN_OPTIONS=detect_leaks=1 "$WORK/test_agg_free"
else
    echo "agg_free: sanitizers unavailable with $CC; plain build (functional checks only)"
    sed 's/^/    /' "$WORK/build.log" | head -5
    "$CC" -std=c11 -g -O1 -I"$ROOT/xprt" \
        "$ROOT/xprt/xprt.c" "$DIR/test_agg_free.c" \
        -o "$WORK/test_agg_free" -lm -lpthread
    "$WORK/test_agg_free"
fi
