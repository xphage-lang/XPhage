#!/usr/bin/env bash
# WASM (wasm32-wasi) smoke suite. Needs an LLVM-backend compiler
# ($XPHAGE, default build/llvm/xphage), a wasi-sdk
# ($XPHAGE_WASI_SDK or $WASI_SDK_PATH), the wasm32 runtime archive
# (make xprt-wasm) and Node.js (WASI host). Without the SDK or
# Node it SKIPS LOUDLY (exit 0) so local runs without the
# toolchain stay green; CI provides both and the suite must pass.
set -u
DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/../.." && pwd)"
XPHAGE="${XPHAGE:-$ROOT/build/llvm/xphage}"
SDK="${XPHAGE_WASI_SDK:-${WASI_SDK_PATH:-}}"
export XPHAGE_HOME="${XPHAGE_HOME:-$ROOT}"
if [ -z "$SDK" ] || [ ! -x "$SDK/bin/clang" ]; then
    echo "SKIP wasm suite: no wasi-sdk (set XPHAGE_WASI_SDK)"
    exit 0
fi
if ! command -v node >/dev/null 2>&1; then
    echo "SKIP wasm suite: node not on PATH"
    exit 0
fi
export XPHAGE_WASI_SDK="$SDK"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
cd "$WORK"
PASS=0; FAIL=0
check() { # name expected actual
    if [ "$2" = "$3" ]; then echo "PASS $1"; PASS=$((PASS+1));
    else echo "FAIL $1"; echo "  expected: $2"; echo "  actual:   $3"; FAIL=$((FAIL+1)); fi
}
build_wasm() { # out sources...
    local out=$1; shift
    "$XPHAGE" build --backend=llvm --target=wasm32-wasi "$@" -o "$out" >/dev/null 2>&1
}
run_wasm() { node "$DIR/run_wasm.mjs" "$1" 2>/dev/null; echo "exit=$?"; }

# 1. hello + exit code propagation
build_wasm hello "$DIR/hello.xp" || { echo "FAIL hello build"; FAIL=$((FAIL+1)); }
check hello "$(printf 'hello wasm\nexit=42')" "$(run_wasm hello.wasm)"

# 2. broader program: output identical to the native build
"$XPHAGE" build --backend=llvm "$DIR/prog.xp" -o prog_native >/dev/null 2>&1
native_out="$(./prog_native; echo "exit=$?")"
native_file="$(cat out.txt)"
build_wasm prog "$DIR/prog.xp" || { echo "FAIL prog build"; FAIL=$((FAIL+1)); }
wasm_out="$(run_wasm prog.wasm)"
check prog-stdout "$native_out" "$wasm_out"
check prog-file "$native_file" "$(cat out.txt)"

# 3. declarative .xui + flux observer under wasm (golden screen)
build_wasm screen "$ROOT/tests/golden/xui/screen.xui" \
    "$ROOT/tests/golden/xui/engine_stub.xp" \
    "$ROOT/tests/golden/xui/driver.xp0" || { echo "FAIL screen build"; FAIL=$((FAIL+1)); }
"$XPHAGE" build --backend=llvm "$ROOT/tests/golden/xui/screen.xui" \
    "$ROOT/tests/golden/xui/engine_stub.xp" \
    "$ROOT/tests/golden/xui/driver.xp0" -o screen_native >/dev/null 2>&1
check xui-flux "$(./screen_native; echo "exit=$?")" "$(run_wasm screen.wasm)"

echo "wasm suite: PASS=$PASS FAIL=$FAIL"
[ "$FAIL" -eq 0 ]
