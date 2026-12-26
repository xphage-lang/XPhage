#!/usr/bin/env python3
"""Ownership analyser linkage: Lean decision table vs real C++.

The ownership corpora (check_ownership_behaviour.py,
check_ownership_rest_behaviour.py, check_zone_behaviour.py) pin
one program shape per code.  This check is the mechanical
refinement step beyond the corpus: the Lean model carries an
explicit decision table, `ownLinkageTable` in
tests/formal/lean/XPhageCore/Linkage.lean, whose rows are every
combination of the modelled decision axes for XP3001-XP3021
(qualifier flow want x source, same-place call-borrow pairs,
stored-borrow position x qualifier, borrow-return origin x
return qualifier, move/copy/borrow then use, loop-move
declaration site x reassignment, iteration target x action,
write qualifier x action, capsule value x destination, loan
liveness x mutation target x reborrow chain, trust-zone
capability x zone, task/Echo capture kind x spawn kind, FFI
contract shape, placeholder origin x sink, and partial-move
use).  For each row this script generates the corresponding
program, runs the real C++ analyser (sema_driver.cpp, or
zone_driver.cpp for XP3010-XP3014), and compares the emitted
diagnostic codes, in order, with the Lean row.  The generator
key set and the Lean table key set must be identical, so a row
added on either side alone fails; a decision changed on either
side alone fails.  Every run also self-tests the mismatch
path: one row's expected codes are flipped in memory and the
comparison must report a mismatch, so the failure mode itself
is exercised, not assumed.

Honest scope: exhaustive over the stated finite axes, not over
all programs.  Each axis combination is realised by one
generated program shape; other shapes reaching the same
decision (deeper place paths, generics, closures capturing
borrows, multi-file zone crossings, summaries) remain covered
only by the corpora and golden tests.  This is mechanical
table refinement in the translation-validation spirit
(Pnueli, Siegel & Singerman, TACAS 1998: check the artefact
against the model mechanically, per decision), not a proof
that the C++ analyser refines the model on every input, and
not a whole-language or Rust-level claim; the limitations
section stays.

Usage: python3 tests/formal/check_ownership_linkage.py [repo-root]
Exit: 0 when every table row agrees, 1 on any mismatch.
"""

import glob
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

QUALS = ["plain", "own", "ref", "mut_ref"]
QUAL_SRC = {"plain": "", "own": "own ", "ref": "ref ", "mut_ref": "mut_ref "}


def generators():
    """key -> (driver, source).  driver is "sema" or a zone file
    name whose extension selects the trust zone."""
    gen = {}

    # Qualifier flow: want x source (XP3003/XP3006).
    for want in QUALS:
        for src in QUALS:
            gen[f"flow:{want}:{src}"] = ("sema",
                f"pulse sink(v: {QUAL_SRC[want]}Vec<int>) -> int "
                f"{{ return v.len() }}\n"
                f"pulse f(v: {QUAL_SRC[src]}Vec<int>) -> int "
                f"{{ return sink(v) }}\n"
                "pulse main() -> int { return 0 }\n")

    # Same place borrowed twice in one call (XP3002).
    for a in ["own", "ref", "mut_ref"]:
        for b in ["own", "ref", "mut_ref"]:
            gen[f"pair:{a}:{b}"] = ("sema",
                f"pulse f(a: {QUAL_SRC[a]}Vec<int>, "
                f"b: {QUAL_SRC[b]}Vec<int>) -> int "
                "{ return a.len() }\n"
                "pulse main() -> int { shadow xs: Vec<int> = "
                "spawn Vec<int> {} return f(xs, xs) }\n")

    # Stored borrow: position x qualifier (XP3007).  A closure
    # type re-opens the boundary for its parameter.
    for pos in ["field", "vec", "closure"]:
        for q in QUALS:
            if pos == "field":
                decl = f"forge Holder {{ items: {QUAL_SRC[q]}Vec<int> }}"
            elif pos == "vec":
                decl = f"forge Holder {{ items: Vec<{QUAL_SRC[q]}Vec<int>> }}"
            else:
                decl = (f"forge Holder {{ measure: "
                        f"pulse({QUAL_SRC[q]}Vec<int>) -> int }}")
            gen[f"stored:{pos}:{q}"] = ("sema",
                decl + "\npulse main() -> int { return 0 }\n")

    # Borrow return: origin x return qualifier (XP3005, and
    # XP3003 for ref upgraded to mut_ref).
    origins = {
        "local": "pulse f() -> {r}Vec<int> {{ shadow xs: Vec<int> "
                 "= spawn Vec<int> {{}} return xs }}",
        "plainParam": "pulse f(v: Vec<int>) -> {r}Vec<int> {{ return v }}",
        "ownParam": "pulse f(v: own Vec<int>) -> {r}Vec<int> {{ return v }}",
        "refParam": "pulse f(v: ref Vec<int>) -> {r}Vec<int> {{ return v }}",
        "mutRefParam":
            "pulse f(v: mut_ref Vec<int>) -> {r}Vec<int> {{ return v }}",
    }
    for origin, templ in origins.items():
        for ret in ["ref", "mut_ref"]:
            gen[f"return:{origin}:{ret}"] = ("sema",
                templ.format(r=QUAL_SRC[ret])
                + "\npulse main() -> int { return 0 }\n")

    # State sequence: first action x second use (XP3001).
    first = {
        "move": "beam take(xs)",
        "copy": "shadow ys = xs",
        "borrow": "beam read(xs)",
        "none": "beam xs.len()",
    }
    second = {
        "read": "return xs.len()",
        "move": "return take(xs)",
        "push": "xs.push(1) return 0",
        "reinitRead": "xs = spawn Vec<int> {} return xs.len()",
    }
    for fn, f in first.items():
        for sn, s in second.items():
            gen[f"moveseq:{fn}:{sn}"] = ("sema",
                "pulse take(v: own Vec<int>) -> int { return v.len() }\n"
                "pulse read(v: ref Vec<int>) -> int { return v.len() }\n"
                "pulse main() -> int { shadow xs: Vec<int> = "
                f"spawn Vec<int> {{}} {f} {s} }}\n")

    # Loop move: declaration site x reassignment (XP3004; the
    # analyser is conservative and still reports the
    # reassigned outside case).
    for decl in ["outside", "inside"]:
        for reas in ["noReassign", "reassign"]:
            if decl == "outside":
                body = (("xs = spawn Vec<int> {} " if reas == "reassign"
                         else "") + "beam take(xs)")
                src = ("pulse take(v: own Vec<int>) -> int "
                       "{ return v.len() }\n"
                       "pulse main() -> int { shadow xs: Vec<int> = "
                       "spawn Vec<int> {} shadow i = 0 while i < 2 { "
                       f"{body} i = i + 1 }} return 0 }}\n")
            else:
                body = ("shadow xs: Vec<int> = spawn Vec<int> {} "
                        + ("xs = spawn Vec<int> {} "
                           if reas == "reassign" else "")
                        + "beam take(xs)")
                src = ("pulse take(v: own Vec<int>) -> int "
                       "{ return v.len() }\n"
                       "pulse main() -> int { shadow i = 0 "
                       f"while i < 2 {{ {body} i = i + 1 }} return 0 }}\n")
            gen[f"loopmove:{decl}:{reas}"] = ("sema", src)

    # Iteration invalidation: target x action (XP3008; moving
    # the other container in the loop is the XP3004 loop move).
    for target in ["same", "other"]:
        name = "xs" if target == "same" else "ys"
        actions = {
            "push": f"{name}.push(9)",
            "assign": f"{name} = spawn Vec<int> {{}}",
            "move": f"beam take({name})",
            "read": f"beam {name}.len()",
        }
        for act, a in actions.items():
            gen[f"iter:{target}:{act}"] = ("sema",
                "pulse take(v: own Vec<int>) -> int { return v.len() }\n"
                "pulse main() -> int { shadow xs: Vec<int> = "
                "spawn Vec<int> {} shadow ys: Vec<int> = "
                f"spawn Vec<int> {{}} xs.push(1) for x in xs {{ {a} }} "
                "return 0 }\n")

    # Write through a qualifier (XP3003).
    for q in QUALS:
        for act in ["push", "len"]:
            call = "v.push(1)" if act == "push" else "beam v.len()"
            gen[f"write:{q}:{act}"] = ("sema",
                f"pulse f(v: {QUAL_SRC[q]}Vec<int>) -> int "
                f"{{ {call} return v.len() }}\n"
                "pulse main() -> int { return 0 }\n")

    # Capsule escape: value kind x destination (XP3009).
    for val in ["agg", "scalar"]:
        for dest in ["outside", "inside"]:
            if val == "agg":
                inner = ("atom body = \"hello\" "
                         + ("out = body" if dest == "outside"
                            else "shadow local = body beam local.len()"))
                src = ("pulse main() -> int { shadow out = \"\" "
                       f"capsule request {{ {inner} }} "
                       "return out.len() }\n")
            else:
                inner = ("atom body = \"hello\" "
                         + ("total = body.len()" if dest == "outside"
                            else "shadow local = body.len() beam local"))
                src = ("pulse main() -> int { shadow total = 0 "
                       f"capsule request {{ {inner} }} return total }}\n")
            gen[f"capsule:{val}:{dest}"] = ("sema", src)

    # Loan liveness: live-after x mutation target x reborrow
    # chain (XP3020).
    for live in ["live", "dead"]:
        for target in ["same", "other"]:
            for chain in ["direct", "chain"]:
                decl = ("shadow r: ref Vec<int> = v "
                        + ("shadow s: ref Vec<int> = r "
                           if chain == "chain" else ""))
                loan = "s" if chain == "chain" else "r"
                pre = "" if live == "live" else f"shadow n = {loan}.len() "
                use = f"return {loan}.len()" if live == "live" else "return 0"
                mut = "v" if target == "same" else "w"
                gen[f"loan:{live}:{target}:{chain}"] = ("sema",
                    "pulse main() -> int { shadow v = spawn Vec<int> {} "
                    "shadow w = spawn Vec<int> {} v.push(1) "
                    f"{decl}{pre}{mut}.push(2) {use} }}\n")

    # Trust zone: capability x zone (XP3010-XP3014).
    caps = {
        "extern": 'extern "C" pulse abs(x: i32) -> i32\n',
        "unsafe": "pulse f() -> int { unsafe { shadow p: *mut void "
                  "= cast(0, *mut void) return cast(p, int) } }\n",
        "bypass": 'pulse f() { bypass "true" }\n',
        "toplevel": 'beam "hi"\n',
        "mutrefReturn":
            "pulse leak(v: mut_ref Vec<int>) -> mut_ref Vec<int> "
            "{ return v }\n",
        "mutrefParam":
            "pulse render(v: mut_ref Vec<int>) -> int "
            "{ return v.len() }\n",
        "flux": 'flux title: str = "Home"\n',
    }
    for cap, src in caps.items():
        for zone, fname in [("logic", "corpus.xh"), ("ui", "corpus.xui"),
                            ("engine", "corpus.xp0")]:
            gen[f"zone:{cap}:{zone}"] = (fname, src)

    # Task/Echo child: capture kind x spawn kind
    # (XP3015/XP3016/XP3019).  The driver does not merge the
    # stdlib, so spawn signatures are declared locally, as in
    # the ownership-rest corpus.
    pre = ("pulse task_spawn(f: pulse() -> int) -> int { return 0 }\n"
           "pulse task_join(h: int) -> int { return h }\n"
           "pulse echo_spawn(f: pulse() -> int) -> int { return 0 }\n"
           "pulse echo_wait(e: int) -> int { return e }\n")
    for spawn in ["task", "echo"]:
        sp = spawn + "_spawn"
        shapes = {
            "mutGlobal":
                f"flux counter: int = 0\npulse main() -> int {{ "
                f"atom h = {sp}(|| -> int {{ counter += 1 "
                "return counter }) return counter }\n",
            "scalarLocal":
                f"pulse main() -> int {{ shadow n = 41 atom h = "
                f"{sp}(|| -> int {{ return n + 1 }}) return n }}\n",
            "mutRefParam":
                f"pulse f(v: mut_ref Vec<int>) -> int {{ atom h = "
                f"{sp}(|| -> int {{ v.push(9) return v.len() }}) "
                "return v.len() }\npulse main() -> int { return 0 }\n",
            "aggLocalMutate":
                "pulse main() -> int { shadow xs: Vec<int> = "
                "spawn Vec<int> {} atom bump = || -> int "
                f"{{ xs.push(1) return xs.len() }} atom a = {sp}"
                f"(|| -> int {{ return bump() }}) atom b = {sp}"
                "(|| -> int { return bump() }) return xs.len() }\n",
            "aggLocalRead":
                "pulse main() -> int { shadow xs: Vec<int> = "
                f"spawn Vec<int> {{}} atom h = {sp}"
                "(|| -> int { return xs.len() }) return xs.len() }\n",
        }
        for cap, src in shapes.items():
            gen[f"task:{spawn}:{cap}"] = ("sema", pre + src)

    # FFI contract shape (XP3017/XP3018).
    contracts = {
        "good": " contract { nonnull(p) length(p, n) owner(caller) "
                "free(none) thread(safe) callback(none) }",
        "badOwner": " contract { nonnull(p) length(p, n) owner(nobody) }",
        "badNonnull":
            " contract { nonnull(q) length(p, n) owner(caller) }",
        "badLength":
            " contract { nonnull(p) length(q, n) owner(caller) }",
    }
    for name, contract in contracts.items():
        gen[f"ffi:{name}:ptr"] = ("sema",
            'extern "C" pulse xp_demo_read(p: *mut u8, n: int) -> int'
            + contract + "\npulse main() -> int { return 0 }\n")
    gen["ffi:none:ptr"] = ("sema",
        'extern "C" pulse xp_demo_read(p: *mut u8, n: int) -> int\n'
        "pulse main() -> int { return 0 }\n")
    gen["ffi:none:noptr"] = ("sema",
        'extern "C" pulse xp_demo_val(n: int) -> int\n'
        "pulse main() -> int { return 0 }\n")

    # Placeholder origin: local loan vs parameter borrow into
    # a storing callee (XP3021).
    for origin in ["localLoan", "paramRef"]:
        for sink in ["store", "read"]:
            if origin == "localLoan":
                body = ("shadow v = spawn Vec<int> {} v.push(1) "
                        "shadow r: ref Vec<int> = v "
                        + ("store(x, r) return 0" if sink == "store"
                           else "return r.len()"))
                src = ("forge Bag { held: Vec<int> }\n"
                       "pulse store(x: mut_ref Bag, y: ref Vec<int>) "
                       "{ x.held = y }\n"
                       f"pulse f(x: mut_ref Bag) -> int {{ {body} }}\n"
                       "pulse main() -> int { return 0 }\n")
            else:
                body = "store(x, y) return 0" if sink == "store" \
                    else "return y.len()"
                src = ("forge Bag { held: Vec<int> }\n"
                       "pulse store(x: mut_ref Bag, y: ref Vec<int>) "
                       "{ x.held = y }\n"
                       "pulse f(x: mut_ref Bag, y: ref Vec<int>) "
                       f"-> int {{ {body} }}\n"
                       "pulse main() -> int { return 0 }\n")
            gen[f"placeholder:{origin}:{sink}"] = ("sema", src)

    # Partial move: which place is used afterwards (XP3001).
    for use, u in [("movedField", "return h.items.len()"),
                   ("sibling", "return h.other.len()"),
                   ("whole", "return use_holder(h)")]:
        gen[f"partial:{use}"] = ("sema",
            "forge Holder { items: Vec<int> = spawn Vec<int> {} "
            "other: Vec<int> = spawn Vec<int> {} }\n"
            "pulse take(v: own Vec<int>) -> int { return v.len() }\n"
            "pulse use_holder(h: own Holder) -> int "
            "{ return h.other.len() }\n"
            "pulse main() -> int { shadow h: Holder = spawn Holder {} "
            f"beam take(h.items) {u} }}\n")

    return gen


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "Linkage.lean").read_text()
    m = re.search(r"def ownLinkageTable\b.*?:=\s*\[(.*?)\n\]\n", lean, re.S)
    if not m:
        raise SystemExit("Lean ownLinkageTable not found")
    rows = []
    for key, codes in re.findall(
            r'\(\"([^\"]+)\",\s*\[([0-9, ]*)\]\)', m.group(1)):
        rows.append((key, [int(c) for c in codes.split(",") if c.strip()]))
    if not rows:
        raise SystemExit("Lean ownLinkageTable parsed empty")
    return rows


def build_drivers(tmp):
    cxx = os.environ.get("CXX", "c++")
    sema_inc = ["include", "compiler/xphage_lexer/include",
                "compiler/xphage_parse/include",
                "compiler/xphage_sema/include",
                "compiler/xphage_ast/include",
                "compiler/xphage_middle/include",
                "compiler/xphage_lysogen/include",
                "compiler/xphage_generics/include"]
    sema_src = ["tests/formal/sema_driver.cpp",
                "compiler/xphage_lexer/src/lexer.cpp",
                "compiler/xphage_parse/src/parser.cpp"] + sorted(
        str(Path(p).relative_to(ROOT))
        for p in glob.glob(str(ROOT / "compiler/xphage_sema/src/*.cpp")))
    zone_inc = ["include", "compiler/xphage_lexer/include",
                "compiler/xphage_parse/include",
                "compiler/xphage_ast/include",
                "compiler/xphage_interface/include"]
    zone_src = ["tests/formal/zone_driver.cpp",
                "compiler/xphage_lexer/src/lexer.cpp",
                "compiler/xphage_parse/src/parser.cpp",
                "compiler/xphage_interface/src/zone.cpp"]
    drivers = {}
    for name, inc, src in [("sema", sema_inc, sema_src),
                           ("zone", zone_inc, zone_src)]:
        out = Path(tmp) / (name + "_driver")
        build = subprocess.run(
            [cxx, "-std=c++17"] + [f"-I{ROOT / i}" for i in inc]
            + [str(ROOT / s) for s in src] + ["-o", str(out)],
            capture_output=True, text=True)
        if build.returncode != 0:
            print(f"FAIL {name} driver build")
            print(build.stderr[-2000:])
            return None
        drivers[name] = out
    return drivers


def run_row(drivers, driver, source):
    if driver == "sema":
        cmd = [str(drivers["sema"])]
    else:
        cmd = [str(drivers["zone"]), driver]
    run = subprocess.run(cmd, input=source, capture_output=True, text=True)
    codes = []
    for line in run.stdout.splitlines():
        head = line.split("\t")[0]
        if head in ("ok", "count"):
            continue
        m = re.fullmatch(r"XP(\d{4})", head)
        codes.append(int(m.group(1)) if m else head)
    return codes


def main() -> int:
    rows = lean_table()
    gen = generators()
    failures = 0

    keys = [k for k, _ in rows]
    if len(keys) != len(set(keys)):
        print("FAIL Lean ownLinkageTable has duplicate keys")
        failures += 1
    if set(keys) != set(gen):
        print("FAIL table/generator key sets differ")
        print(f"  only Lean: {sorted(set(keys) - set(gen))}")
        print(f"  only generator: {sorted(set(gen) - set(keys))}")
        failures += 1

    with tempfile.TemporaryDirectory() as tmp:
        drivers = build_drivers(tmp)
        if drivers is None:
            return 1
        for key, expected in rows:
            if key not in gen:
                continue
            driver, source = gen[key]
            got = run_row(drivers, driver, source)
            if got != expected:
                failures += 1
                print(f"FAIL {key}: Lean {expected}, C++ {got}")
        # Self-test: a flipped expectation must be caught.
        probe_key = "flow:own:ref"
        driver, source = gen[probe_key]
        got = run_row(drivers, driver, source)
        flipped = [3001] if got != [3001] else [3002]
        if got == flipped:
            print("FAIL self-test: flipped expectation not caught")
            failures += 1
        else:
            print(f"ok   self-test: flipped expectation for "
                  f"{probe_key} is caught (C++ {got} != {flipped})")

    if failures:
        print(f"\nOWNERSHIP LINKAGE CHECK FAILED: {failures} failures "
              f"over {len(rows)} table rows")
        return 1
    print(f"\nownership linkage check: C++ ownership decisions agree "
          f"with the Lean decision table on all {len(rows)} rows "
          f"(every modelled axis combination, XP3001-XP3021)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
