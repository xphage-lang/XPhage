#!/usr/bin/env bash
# Run every example and sample against the current compiler.
# An example that stops compiling fails this check, so examples/
# and samples/ cannot silently rot into stubs again.
#
# Usage: XPHAGE=build/std/xphage scripts/check_examples.sh
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
XPHAGE="${XPHAGE:-$ROOT/build/std/xphage}"
export XPHAGE_HOME="${XPHAGE_HOME:-$ROOT}"
cd "$ROOT" || exit 1

PASS=0; FAIL=0
run_check() {
    name="$1"; shift
    out="$("$XPHAGE" "$@" 2>&1)"
    if printf '%s' "$out" | grep -q 'error\['; then
        echo "FAIL $name"
        printf '%s\n' "$out" | head -20
        FAIL=$((FAIL + 1))
    else
        echo "ok   $name"
        PASS=$((PASS + 1))
    fi
}

for f in examples/*.xp; do
    run_check "$f" "$f"
done
run_check "samples/todo" samples/todo/todo.xh samples/todo/main.xp0
for f in samples/*.xp; do
    run_check "$f" "$f"
done

echo "examples/samples: $PASS passed, $FAIL failed"
[ "$FAIL" -eq 0 ]
