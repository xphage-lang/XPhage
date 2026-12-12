#!/usr/bin/env bash
# AArch64 xil-native scalar-subset tests.
# Each listed case must emit an AArch64 ELF64 relocatable object
# (e_machine = EM_AARCH64) via --target=aarch64-linux-gnu
# --emit=obj. Where llvm-objdump is available the object must
# disassemble as AArch64 with a frame prologue and ret; where
# ld.lld is available one object must link (unresolved libc/xprt
# symbols ignored: there is no AArch64 sysroot here, so execution
# is NOT verified by this script — that needs qemu-aarch64 or
# ARM64 hardware with an AArch64 libxprt.a). Aggregate programs
# must hard-error naming the scalar subset, with no object.
set -u
DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/../.." && pwd)"
XPHAGE="${XPHAGE:-$ROOT/build/std/xphage}"
export XPHAGE_HOME="${XPHAGE_HOME:-$ROOT}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
PASS=0; FAIL=0

if [ ! -x "$XPHAGE" ]; then echo "compiler not found: $XPHAGE (run make first)"; exit 1; fi

CASES="01_arith 02_loops_recursion 03_strings 04_float_bool_char
05_sized_cast 06_globals_compound 07_many_args 08_control
09_exit_nested 11_toplevel 12_inference 13_extern 14_div_zero
21_char_methods 23_chained_str"

for name in $CASES; do
    if ! "$XPHAGE" build --backend=xil-native \
            --target=aarch64-linux-gnu --emit=obj \
            -o "$WORK/$name" "$DIR/cases/$name.xp" >"$WORK/build.log" 2>&1; then
        echo "  FAIL $name (AArch64 emit failed)"; sed 's/^/      /' "$WORK/build.log"
        FAIL=$((FAIL+1)); continue
    fi
    if python3 - "$WORK/$name.o" <<'PYEOF'
import struct, sys
data = open(sys.argv[1], "rb").read(20)
assert data[:4] == b"\x7fELF" and data[4] == 2, "not ELF64"
machine = struct.unpack("<H", data[18:20])[0]
assert machine == 183, f"e_machine={machine}, want EM_AARCH64 (183)"
PYEOF
    then
        echo "  ok   $name (AArch64 ELF object)"
        PASS=$((PASS+1))
    else
        echo "  FAIL $name (not an AArch64 ELF64 object)"
        FAIL=$((FAIL+1))
    fi
done

# Disassembly sanity where llvm-objdump exists.
OBJDUMP=""
for c in llvm-objdump llvm-objdump-23 llvm-objdump-18; do
    command -v "$c" >/dev/null 2>&1 && { OBJDUMP="$c"; break; }
done
if [ -n "$OBJDUMP" ]; then
    if "$OBJDUMP" -d "$WORK/02_loops_recursion.o" 2>/dev/null | grep -q "stp.*x29, x30" &&
       "$OBJDUMP" -d "$WORK/02_loops_recursion.o" 2>/dev/null | grep -q "ret"; then
        echo "  ok   disassembly ($OBJDUMP: AArch64 frame + ret)"
        PASS=$((PASS+1))
    else
        echo "  FAIL disassembly ($OBJDUMP did not decode AArch64 frame/ret)"
        FAIL=$((FAIL+1))
    fi
else
    echo "  note disassembly skipped: no llvm-objdump on PATH (object header still verified)"
fi

# Link sanity where ld.lld exists (relocation processing only;
# unresolved symbols ignored, nothing is executed).
if command -v ld.lld >/dev/null 2>&1; then
    if ld.lld -o "$WORK/linked.elf" "$WORK/02_loops_recursion.o" \
            --unresolved-symbols=ignore-all -e main 2>"$WORK/lld.log"; then
        echo "  ok   ld.lld link (AArch64 relocations resolve)"
        PASS=$((PASS+1))
    else
        echo "  FAIL ld.lld link"; sed 's/^/      /' "$WORK/lld.log"
        FAIL=$((FAIL+1))
    fi
else
    echo "  note ld.lld link skipped: ld.lld not on PATH"
fi

# Execution leg: only on a real AArch64 host (the Linux ARM64 CI
# runner). Each scalar case is built to a native executable
# (host cc + host libxprt.a) and run; stdout and exit code must
# match the transpiler oracle (or the case's .expected/.exit).
if [ "$(uname -m)" = "aarch64" ] || [ "$(uname -m)" = "arm64" ]; then
    for name in $CASES; do
        if ! "$XPHAGE" build --backend=xil-native \
                --target=aarch64-linux-gnu \
                -o "$WORK/${name}_exe" "$DIR/cases/$name.xp" \
                >"$WORK/build.log" 2>&1; then
            echo "  FAIL $name (AArch64 native build/link failed)"
            sed 's/^/      /' "$WORK/build.log"
            FAIL=$((FAIL+1)); continue
        fi
        native_out="$("$WORK/${name}_exe" 2>/dev/null)"; native_exit=$?
        if [ -f "$DIR/cases/$name.expected" ]; then
            exp_out="$(cat "$DIR/cases/$name.expected")"; exp_exit=0
            [ -f "$DIR/cases/$name.exit" ] && exp_exit="$(cat "$DIR/cases/$name.exit")"
        else
            if ! "$XPHAGE" build --backend=transpiler \
                    -o "$WORK/${name}_oracle" "$DIR/cases/$name.xp" \
                    >"$WORK/build.log" 2>&1; then
                echo "  FAIL $name (oracle build failed)"
                sed 's/^/      /' "$WORK/build.log"
                FAIL=$((FAIL+1)); continue
            fi
            exp_out="$("$WORK/${name}_oracle" 2>/dev/null)"; exp_exit=$?
        fi
        if [ "$native_out" = "$exp_out" ] && [ "$native_exit" = "$exp_exit" ]; then
            echo "  ok   $name (executed on AArch64, exit $native_exit)"
            PASS=$((PASS+1))
        else
            echo "  FAIL $name (executed output/exit mismatch)"
            echo "      expected (exit $exp_exit): $exp_out"
            echo "      got      (exit $native_exit): $native_out"
            FAIL=$((FAIL+1))
        fi
    done
else
    echo "  note execution leg skipped: host is $(uname -m), not AArch64 (runs in Linux ARM64 CI)"
fi

# Outside the scalar subset: hard error, no object, no fallback.
rm -f "$WORK/agg.o"
if "$XPHAGE" build --backend=xil-native --target=aarch64-linux-gnu \
        --emit=obj -o "$WORK/agg" "$DIR/cases/27_vec_collection.xp" \
        >"$WORK/build.log" 2>&1; then
    echo "  FAIL aggregate case emitted on AArch64 (expected hard error)"
    FAIL=$((FAIL+1))
elif [ -e "$WORK/agg.o" ]; then
    echo "  FAIL aggregate case produced an object despite error"
    FAIL=$((FAIL+1))
elif grep -q "AArch64 native scalar subset" "$WORK/build.log"; then
    echo "  ok   aggregate case hard-errors naming the scalar subset"
    PASS=$((PASS+1))
else
    echo "  FAIL aggregate case failed without naming the subset"
    sed 's/^/      /' "$WORK/build.log"
    FAIL=$((FAIL+1))
fi

echo
echo "xil-native AArch64 subset: $PASS passed, $FAIL failed"
if [ "$(uname -m)" != "aarch64" ] && [ "$(uname -m)" != "arm64" ]; then
    echo "note: execution not verified on this host (the AArch64 execution leg runs in Linux ARM64 CI)"
fi
[ "$FAIL" -eq 0 ]
