#!/bin/sh
# BSD smoke: build the compiler + runtime with the system
# clang and run real programs on transpiler and XIL.
# Usage: sh scripts/bsd-smoke.sh [full]
#   full  also run the golden suite (transpiler backend)
set -eu
cd "$(dirname "$0")/.."
MAKE="${MAKE:-gmake}"
command -v "$MAKE" >/dev/null 2>&1 || MAKE=make
# FreeBSD/OpenBSD ship clang; NetBSD/DragonFly base is gcc (c++).
if [ -z "${CXX:-}" ]; then
    if command -v clang++ >/dev/null 2>&1; then CXX=clang++; CC=clang;
    else CXX=c++; CC=cc; fi
fi
export CXX CC="${CC:-cc}"
echo "== uname"; uname -a
echo "== compiler"; $CXX --version | head -1
"$MAKE" -j2
"$MAKE" xprt
export XPHAGE_HOME="$PWD"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cat > "$TMP/hello.xp" <<'XP'
~link "os"
~link "task"
pulse main() {
    beam "hello from xphage"
    beam os_platform()
    beam os_arch()
    atom e = echo_agg_spawn<Vec<str>>(|| -> Vec<str> {
        shadow v: Vec<str> = spawn Vec<str> {}
        v.push("bsd")
        return v
    })
    beam echo_agg_wait(e).get(0)
    echo_agg_free(e)
}
XP
for be in transpiler xil; do
    echo "== $be"
    (cd "$TMP" && "$OLDPWD/build/std/xphage" --backend=$be hello.xp)
done
if [ "${1:-}" = "full" ]; then
    echo "== golden (transpiler)"
    XPHAGE="$PWD/build/std/xphage" bash tests/golden/run_golden.sh --backend=transpiler
fi
echo "BSD SMOKE OK"
