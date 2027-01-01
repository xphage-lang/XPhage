#!/usr/bin/env python3
"""Backend-parity gate (XP2080) + --message-format=json regression."""
import json, os, subprocess, sys, tempfile
X = os.environ.get("XPHAGE", "build/std/xphage")
env = dict(os.environ, XPHAGE_HOME=os.getcwd())
cases = {
 "err.xp": "pulse main() -> int {\n    atom x = undefined_thing\n    return 0\n}\n",
 "catch.xp": 'pulse main() -> int {\n    vortex { beam "t" } catch (e) { beam "c" } finally { beam "f" }\n    return 0\n}\n',
 "quantum.xp": 'pulse main() -> int {\n    quantum { beam "q" }\n    return 0\n}\n',
 "yield.xp": "pulse gen() -> int {\n    yield 1\n    return 0\n}\npulse main() -> int { return gen() }\n",
}
fails = []
def run(args, cwd):
    return subprocess.run([os.path.abspath(X)] + args, cwd=cwd, env=env,
                          capture_output=True, text=True)
with tempfile.TemporaryDirectory() as td:
    for name, src in cases.items():
        open(os.path.join(td, name), "w").write(src)
    r = run(["--message-format=json", "build", "err.xp"], td)
    try:
        d = json.loads(r.stderr.strip().splitlines()[0])
        assert r.returncode == 1 and d["code"]["code"] == "XP2001"
        assert d["level"] == "error" and d["spans"][0]["line_start"] == 2
        assert "undefined_thing" in d["rendered"]
    except Exception as e:
        fails.append(f"json diagnostics: {e}: {r.stderr!r}")
    for name, backend in [("catch.xp", "xil"), ("catch.xp", "lysogen"),
                          ("quantum.xp", "xil"), ("quantum.xp", "lysogen"),
                          ("yield.xp", None)]:
        args = (["--backend=" + backend] if backend else []) + ["build", name]
        r = run(args, td)
        if r.returncode == 0 or "XP2080" not in r.stderr:
            fails.append(f"{name} backend={backend}: rc={r.returncode} {r.stderr!r}")
    r = run(["build", "catch.xp", "-o", "catchbin"], td)
    if r.returncode != 0:
        fails.append(f"catch transpiler build: {r.stderr!r}")
    else:
        out = subprocess.run(["./catchbin"], cwd=td, capture_output=True, text=True)
        if out.stdout != "t\nf\n":
            fails.append(f"catch transpiler run: {out.stdout!r}")
if fails:
    print("FAIL"); [print(" -", f) for f in fails]; sys.exit(1)
print("parity+json: ALL PASS")
