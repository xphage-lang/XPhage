#!/usr/bin/env bash
# XIL native backend tests (--backend=xil-native).
# Each case in cases/*.xp is built with the transpiler backend
# (independent oracle) and with xil-native; stdout and exit code
# must match exactly. A case with a sibling .expected file is
# compared against that instead (used where the oracle backend
# itself cannot build the program, e.g. mutable globals / extern
# declarations that collide with libc headers in generated C++);
# a sibling .exit file pins the expected exit code.
# Each program in errors/*.xp must FAIL to build natively with an
# "unsupported" diagnostic and produce no binary (hard error,
# never a silent fallback to another backend).
set -u
DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/../.." && pwd)"
XPHAGE="${XPHAGE:-$ROOT/build/std/xphage}"
export XPHAGE_HOME="${XPHAGE_HOME:-$ROOT}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
PASS=0; FAIL=0
G="\033[1;32m"; R="\033[1;31m"; Y="\033[1;33m"; X="\033[0m"

if [ ! -x "$XPHAGE" ]; then echo "compiler not found: $XPHAGE (run make first)"; exit 1; fi
if [ ! -f "$ROOT/xprt/libxprt.a" ]; then echo "xprt/libxprt.a missing (run make xprt)"; exit 1; fi

for src in "$DIR"/cases/*.xp; do
    name="$(basename "$src" .xp)"
    # native build + run
    if ! "$XPHAGE" build --backend=xil-native -o "$WORK/${name}_native" "$src" >"$WORK/build.log" 2>&1; then
        echo -e "  ${R}✗${X} $name (native build failed)"; sed 's/^/      /' "$WORK/build.log"
        FAIL=$((FAIL+1)); continue
    fi
    native_out="$("$WORK/${name}_native" 2>"$WORK/native.err")"; native_exit=$?
    if [ -f "$DIR/cases/$name.expected" ]; then
        exp_out="$(cat "$DIR/cases/$name.expected")"
        exp_exit=0
        [ -f "$DIR/cases/$name.exit" ] && exp_exit="$(cat "$DIR/cases/$name.exit")"
        oracle="expected file"
    else
        if ! "$XPHAGE" build --backend=transpiler -o "$WORK/${name}_oracle" "$src" >"$WORK/build.log" 2>&1; then
            echo -e "  ${R}✗${X} $name (oracle build failed)"; sed 's/^/      /' "$WORK/build.log"
            FAIL=$((FAIL+1)); continue
        fi
        exp_out="$("$WORK/${name}_oracle" 2>/dev/null)"; exp_exit=$?
        oracle="transpiler oracle"
    fi
    if [ "$native_out" = "$exp_out" ] && [ "$native_exit" = "$exp_exit" ]; then
        echo -e "  ${G}✓${X} $name ($oracle, exit $native_exit)"; PASS=$((PASS+1))
    else
        echo -e "  ${R}✗${X} $name ($oracle)"
        echo -e "    ${Y}expected (exit $exp_exit):${X}"; echo "$exp_out" | sed 's/^/      /'
        echo -e "    ${Y}got (exit $native_exit):${X}"; echo "$native_out" | sed 's/^/      /'
        sed 's/^/      stderr: /' "$WORK/native.err"
        FAIL=$((FAIL+1))
    fi
done

for src in "$DIR"/errors/*.xp; do
    name="$(basename "$src" .xp)"
    rm -f "$WORK/${name}_native"
    if "$XPHAGE" build --backend=xil-native -o "$WORK/${name}_native" "$src" >"$WORK/build.log" 2>&1; then
        echo -e "  ${R}✗${X} errors/$name (built successfully; expected hard error)"
        FAIL=$((FAIL+1)); continue
    fi
    if [ -e "$WORK/${name}_native" ]; then
        echo -e "  ${R}✗${X} errors/$name (binary produced despite error — silent fallback?)"
        FAIL=$((FAIL+1)); continue
    fi
    if grep -qi "unsupported" "$WORK/build.log"; then
        echo -e "  ${G}✓${X} errors/$name (hard error: $(grep -oi 'unsupported[^)]*' "$WORK/build.log" | head -1))"
        PASS=$((PASS+1))
    else
        echo -e "  ${R}✗${X} errors/$name (failed without naming the unsupported construct)"
        sed 's/^/      /' "$WORK/build.log"
        FAIL=$((FAIL+1))
    fi
done

echo
echo "xil-native: $PASS passed, $FAIL failed"
[ "$FAIL" -eq 0 ]
