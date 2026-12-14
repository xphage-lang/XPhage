#!/usr/bin/env bash
# AArch64 lysogen tests: the full native case list (the same
# cases the x86_64 harness runs — scalars, aggregates, closures,
# enum probe, ref/mut_ref, flux, collections, task/Echo).
# Each case must emit an AArch64 ELF64 relocatable object
# (e_machine = EM_AARCH64) via --target=aarch64-linux-gnu
# --emit=obj. Where llvm-objdump is available the object must
# disassemble as AArch64 with a frame prologue and ret; where
# ld.lld is available one object must link (unresolved libc/xprt
# symbols ignored). The Lysogen linker itself must also link
# an AArch64 XCU object into an AArch64 ELF executable (own
# linker, no cross toolchain) on any host, and must hard-error
# on mixed-architecture inputs. Execution is NOT verified on
# an x86_64 host by this script — the execution leg below
# runs on a real AArch64 host (the Linux ARM64 CI runner),
# where the same own-linker path produces the executables.
# Unsupported constructs must hard-error naming the construct,
# with no object.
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
09_exit_nested 10_math_link 11_toplevel 12_inference 13_extern
14_div_zero 15_closures_scalar 16_closures_counter
17_probe_patterns 18_memory_str_closure 19_div_overflow
20_mod_zero 21_char_methods 22_crypt_hash 23_chained_str
24_task 25_gfx 26_extern_pointers 27_vec_collection
28_forge_struct 29_enum_probe 30_tuple_value
31_closure_vec_capture 32_closure_vec_store 33_map_set_copy
34_forge_method_defaults 35_agg_free_churn 36_task_echo
37_ref_mut_ref 38_flux_global 39_core_map_keys 40_regex 41_datetime 42_ref_field_args 43_displaced_churn 44_composite_keys 45_agg_ordering 46_echo_typed 47_ws_loopback 48_realm_qualified 49_stage1_perf 50_memory_safety"

for name in $CASES; do
    if ! "$XPHAGE" build --backend=lysogen \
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

# Encoding regressions (no objdump needed: parse .text words,
# .symtab and .rela.text directly). Each group pins a bug that
# only AArch64 execution exposed in CI, so a non-ARM64 host
# catches it too:
#  prologue: slot zeroing must not clobber x0 (first int/str
#    argument, or main's argc) before it is stored — no
#    `mov x0, #0` ahead of the first call. Zeroing is selective
#    (only owned or possibly-read-before-def slots, via xzr), so
#    a prologue may legitimately contain no zeroing store.
#  float: fadd/fsub/fmul/fdiv/fcmp must read d1 as Rm, not d3
#    (encoding bases once had bit 17 set: Rm=d3, uninitialised).
#  bitwise-not: `beam ~5` is an int beam, not bool (no and#1,
#    no xprt_beam_bool relocation, mvn present).
#  cast-clamp: float->narrow-int casts saturate to the target
#    width via csel clamps, not to 64 bits then wrap.
for group in prologue float bitwise-not cast-clamp; do
    if python3 - "$WORK" "$group" $CASES <<'PYEOF'
import struct, sys
work, group, cases = sys.argv[1], sys.argv[2], sys.argv[3:]

def load(name):
    data = open(f"{work}/{name}.o", "rb").read()
    shoff = struct.unpack("<Q", data[0x28:0x30])[0]
    shentsize, shnum, shstrndx = struct.unpack("<HHH", data[0x3A:0x40])
    secs = []
    for i in range(shnum):
        o = shoff + i * shentsize
        nm, typ = struct.unpack("<II", data[o:o+8])
        off, size = struct.unpack("<QQ", data[o+24:o+40])
        link = struct.unpack("<I", data[o+40:o+44])[0]
        secs.append((nm, typ, off, size, link))
    shstr = secs[shstrndx]
    def secname(s):
        start = shstr[2] + s[0]
        return data[start:data.index(b"\0", start)].decode()
    by_name = {secname(s): s for s in secs}
    text = by_name[".text"]
    words = list(struct.unpack(f"<{text[3]//4}I",
                               data[text[2]:text[2]+text[3]]))
    syms, reloc_syms = {}, set()
    if ".symtab" in by_name:
        st = by_name[".symtab"]; strtab = secs[st[4]]
        names = []
        for i in range(st[3] // 24):
            o = st[2] + i * 24
            nm = struct.unpack("<I", data[o:o+4])[0]
            value, size = struct.unpack("<QQ", data[o+8:o+24])
            s = data[strtab[2]+nm:data.index(b"\0", strtab[2]+nm)].decode() \
                if nm else ""
            names.append(s)
            if s: syms[s] = (value, size)
        if ".rela.text" in by_name:
            rt = by_name[".rela.text"]
            for i in range(rt[3] // 24):
                info = struct.unpack("<Q", data[rt[2]+i*24+8:rt[2]+i*24+16])[0]
                reloc_syms.add(names[info >> 32])
    return words, syms, reloc_syms

def fn_words(words, syms, sym):
    value, size = syms[sym]
    return words[value//4:(value+size)//4]

if group == "prologue":
    for case, sym in [("12_inference", "xp_twice"),
                      ("21_char_methods", "xp_char__is_upper"),
                      ("11_toplevel", "main")]:
        words, syms, _ = load(case)
        pro = []
        for w in fn_words(words, syms, sym):
            if w >> 26 == 0x25: break  # bl
            pro.append(w)
        assert 0xD2800000 not in pro, \
            f"{case}/{sym}: mov x0,#0 in prologue clobbers first arg/argc"
elif group == "float":
    words, _, _ = load("04_float_bool_char")
    for w, mnem in [(0x1E612800, "fadd d0,d0,d1"),
                    (0x1E613800, "fsub d0,d0,d1"),
                    (0x1E610800, "fmul d0,d0,d1"),
                    (0x1E611800, "fdiv d0,d0,d1"),
                    (0x1E612000, "fcmp d0,d1")]:
        assert w in words, f"04_float_bool_char: missing {mnem} ({w:#x})"
    bad = {0x1E632800, 0x1E633800, 0x1E630800, 0x1E631800, 0x1E632000}
    for case in cases:
        words, _, _ = load(case)
        hit = bad.intersection(words)
        assert not hit, f"{case}: float op reads d3 ({[hex(h) for h in hit]})"
elif group == "bitwise-not":
    words, _, reloc_syms = load("01_arith")
    assert 0xAA2003E0 in words, "01_arith: missing mvn x0,x0 for ~5"
    assert 0x92400000 not in words, "01_arith: and x0,x0,#1 (~5 as bool?)"
    assert "xprt_beam_bool" not in reloc_syms, \
        "01_arith: beams a bool (~5 inferred bool?)"
elif group == "cast-clamp":
    words, _, _ = load("05_sized_cast")
    for w, what in [(0x9A80C120, "csel gt (i32 max clamp)"),
                    (0x9A80B120, "csel lt (i32 min clamp)"),
                    (0x9A808120, "csel hi (u8 max clamp)")]:
        assert w in words, f"05_sized_cast: missing {what} ({w:#x})"
PYEOF
    then
        echo "  ok   encoding regression: $group"
        PASS=$((PASS+1))
    else
        echo "  FAIL encoding regression: $group"
        FAIL=$((FAIL+1))
    fi
done

# Own-linker leg (any host): an AArch64 XCU object links with
# `xphage link` alone into an AArch64 ELF executable — no cross
# toolchain. Undefined xprt symbols become PLT entries, so the
# result is checked structurally (e_machine, PT_INTERP, AArch64
# dynamic relocation types), not executed here. Mixed-arch
# inputs must hard-error naming both architectures.
if "$XPHAGE" build --backend=lysogen --target=aarch64-linux-gnu \
        --emit=xcu -o "$WORK/ownlink" "$DIR/cases/02_loops_recursion.xp" \
        >"$WORK/build.log" 2>&1 &&
   "$XPHAGE" link -o "$WORK/ownlink_exe" "$WORK/ownlink.xcu" \
        >"$WORK/build.log" 2>&1 &&
   python3 - "$WORK/ownlink_exe" <<'PYEOF'
import struct, sys
d = open(sys.argv[1], "rb").read()
assert d[:4] == b"\x7fELF" and d[4] == 2, "not ELF64"
assert struct.unpack("<H", d[16:18])[0] == 2, "not ET_EXEC"
assert struct.unpack("<H", d[18:20])[0] == 183, "not EM_AARCH64"
phoff = struct.unpack("<Q", d[32:40])[0]
phentsize, phnum = struct.unpack("<HH", d[54:58])
interp = None; dyn = None
for i in range(phnum):
    o = phoff + i * phentsize
    ptype, _flags = struct.unpack("<II", d[o:o+8])
    off, _va, _pa, filesz = struct.unpack("<QQQQ", d[o+8:o+40])
    if ptype == 3: interp = d[off:off+filesz].rstrip(b"\0").decode()
    if ptype == 2: dyn = (off, filesz)
assert interp == "/lib/ld-linux-aarch64.so.1", f"interp={interp}"
# Walk PT_DYNAMIC for DT_RELA/DT_RELASZ; every dynamic reloc
# type must be an AArch64 type (COPY/GLOB_DAT/JUMP_SLOT/...).
tags = {}
off, filesz = dyn
for o in range(off, off + filesz, 16):
    tag, val = struct.unpack("<qQ", d[o:o+16])
    if tag == 0: break
    tags[tag] = val
rela_va, relasz = tags[7], tags[8]
# ET_EXEC image is loaded at 0x400000 with file offset = va-0x400000
# for the RX segment holding .rela.dyn.
rela_off = rela_va - 0x400000
types = set()
for o in range(rela_off, rela_off + relasz, 24):
    info = struct.unpack("<Q", d[o+8:o+16])[0]
    types.add(info & 0xffffffff)
assert types and types <= {257, 1024, 1025, 1026, 1030}, types
assert 1026 in types, "no R_AARCH64_JUMP_SLOT dynamic relocs"
PYEOF
then
    echo "  ok   own linker: AArch64 XCU -> AArch64 ELF executable (interp + JUMP_SLOT relocs)"
    PASS=$((PASS+1))
else
    echo "  FAIL own linker AArch64 link"; sed 's/^/      /' "$WORK/build.log"
    FAIL=$((FAIL+1))
fi
if "$XPHAGE" build --backend=lysogen --target=x86_64-linux-gnu \
        --emit=xcu -o "$WORK/ownlink_x86" "$DIR/cases/02_loops_recursion.xp" \
        >"$WORK/build.log" 2>&1 &&
   "$XPHAGE" link -o "$WORK/mixed_exe" "$WORK/ownlink.xcu" \
        "$WORK/ownlink_x86.xcu" >"$WORK/build.log" 2>&1; then
    echo "  FAIL mixed-architecture link succeeded (expected hard error)"
    FAIL=$((FAIL+1))
elif grep -qi "mixed architectures" "$WORK/build.log"; then
    echo "  ok   own linker: mixed-architecture inputs hard-error"
    PASS=$((PASS+1))
else
    echo "  FAIL mixed-architecture link failed without naming it"
    sed 's/^/      /' "$WORK/build.log"
    FAIL=$((FAIL+1))
fi

# Execution leg: only on a real AArch64 host (the Linux ARM64 CI
# runner). Each case is built to a native executable by the
# Lysogen linker itself (XCU + host libxprt.a, no cc/ld) and
# run; stdout and exit code must match the transpiler oracle
# (or the case's .expected/.exit).
if [ "$(uname -m)" = "aarch64" ] || [ "$(uname -m)" = "arm64" ]; then
    for name in $CASES; do
        if ! "$XPHAGE" build --backend=lysogen \
                --target=aarch64-linux-gnu \
                -o "$WORK/${name}_exe" "$DIR/cases/$name.xp" \
                >"$WORK/build.log" 2>&1; then
            echo "  FAIL $name (AArch64 native build/link failed)"
            sed 's/^/      /' "$WORK/build.log"
            FAIL=$((FAIL+1)); continue
        fi
        native_out="$("$WORK/${name}_exe" 2>"$WORK/native.err")"; native_exit=$?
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
            sed 's/^/      stderr: /' "$WORK/native.err"
            FAIL=$((FAIL+1))
        fi
    done
else
    echo "  note execution leg skipped: host is $(uname -m), not AArch64 (runs in Linux ARM64 CI)"
fi

# Unsupported construct: hard error, no object, no fallback.
rm -f "$WORK/agg.o"
if "$XPHAGE" build --backend=lysogen --target=aarch64-linux-gnu \
        --emit=obj -o "$WORK/agg" "$DIR/errors/event_emit.xp" \
        >"$WORK/build.log" 2>&1; then
    echo "  FAIL unsupported case emitted on AArch64 (expected hard error)"
    FAIL=$((FAIL+1))
elif [ -e "$WORK/agg.o" ]; then
    echo "  FAIL unsupported case produced an object despite error"
    FAIL=$((FAIL+1))
elif grep -qi "unsupported" "$WORK/build.log"; then
    echo "  ok   unsupported case hard-errors naming the construct"
    PASS=$((PASS+1))
else
    echo "  FAIL unsupported case failed without naming the construct"
    sed 's/^/      /' "$WORK/build.log"
    FAIL=$((FAIL+1))
fi

echo
echo "lysogen AArch64: $PASS passed, $FAIL failed"
if [ "$(uname -m)" != "aarch64" ] && [ "$(uname -m)" != "arm64" ]; then
    echo "note: execution not verified on this host (the AArch64 execution leg runs in Linux ARM64 CI)"
fi
[ "$FAIL" -eq 0 ]
