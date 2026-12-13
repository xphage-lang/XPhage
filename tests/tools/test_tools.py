#!/usr/bin/env python3
"""Tooling tests: fmt idempotence/check, doc generation + example
verification, LSP protocol (diagnostics/completion/hover/definition).

Usage: python3 tests/tools/test_tools.py [path-to-xphage]
"""
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
XPHAGE = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "build/std/xphage")
ENV = dict(os.environ, XPHAGE_HOME=ROOT)
FAILURES = []

def check(name, cond, detail=""):
    if cond:
        print(f"  ok {name}")
    else:
        print(f"  FAIL {name} {detail}")
        FAILURES.append(name)

def run(args, **kw):
    return subprocess.run([XPHAGE] + args, env=ENV, capture_output=True,
                          text=True, **kw)

# ── fmt ──────────────────────────────────────────────────────
messy = 'pulse   main( ) {\nshadow x=1+2;\nbeam f"x={x} ; not a semicolon";\nif x>2{beam "big"}\n}\n'
r = run(["fmt"], input=messy)
check("fmt stdin", r.returncode == 0, r.stderr)
once = r.stdout
r2 = run(["fmt"], input=once)
check("fmt idempotent", r2.stdout == once, repr(once))
check("fmt semicolon-less", "shadow x = 1+2\n" in once, repr(once))
check("fmt preserves string", 'f"x={x} ; not a semicolon"' in once, repr(once))
check("fmt indent", "\n    shadow" in once, repr(once))

with tempfile.TemporaryDirectory() as td:
    # stdlib + examples: format twice, second pass must be a no-op,
    # and --check must agree the result is formatted.
    import glob
    files = sorted(glob.glob(os.path.join(ROOT, "library/*/*.xh")))[:4]
    files += sorted(glob.glob(os.path.join(ROOT, "tests/golden/stage9/*.xp")))
    for src in files:
        text = open(src).read()
        a = run(["fmt"], input=text).stdout
        b = run(["fmt"], input=a).stdout
        check(f"fmt idempotent {os.path.basename(src)}", a == b)
    p = os.path.join(td, "m.xp")
    open(p, "w").write(messy)
    r = run(["fmt", "--check", p])
    check("fmt --check flags messy", r.returncode == 1, r.stdout)
    run(["fmt", p])
    r = run(["fmt", "--check", p])
    check("fmt --check passes formatted", r.returncode == 0, r.stdout)

# ── doc ──────────────────────────────────────────────────────
sample = '''/// Adds two numbers.
///
/// ```xphage
/// pulse main() { beam add(2, 3) }
/// // expect: 5
/// ```
pulse add(a: int, b: int) -> int { return a + b }

/// A point in 2D.
forge Point {\n    x: int\n    y: int\n}
'''
with tempfile.TemporaryDirectory() as td:
    src = os.path.join(td, "sample.xp")
    open(src, "w").write(sample)
    out = os.path.join(td, "out")
    r = run(["doc", f"--out={out}", "--check-examples", src])
    check("doc runs + examples verified", r.returncode == 0, r.stdout + r.stderr)
    index = json.load(open(os.path.join(out, "index.json")))
    names = [i["name"] for i in index["items"]]
    check("doc index.json items", names == ["add", "Point"], str(names))
    html = open(os.path.join(out, "sample_xp.html")).read()
    check("doc html signature", "pulse add(a: int, b: int)" in html)
    check("doc html example", "beam add(2, 3)" in html)
    bad = os.path.join(td, "bad.xp")
    open(bad, "w").write(sample.replace("// expect: 5", "// expect: 6"))
    r = run(["doc", f"--out={out}", "--check-examples", bad])
    check("doc example mismatch fails", r.returncode == 1, r.stdout + r.stderr)

# ── LSP ──────────────────────────────────────────────────────
class Lsp:
    def __init__(self):
        self.proc = subprocess.Popen([XPHAGE, "lsp"], env=ENV,
                                     stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE)
        self.buf = b""
    def send(self, obj):
        body = json.dumps(obj).encode()
        self.proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.proc.stdin.flush()
    def recv(self):
        while b"\r\n\r\n" not in self.buf:
            chunk = self.proc.stdout.read1(4096)
            if not chunk:
                raise EOFError("lsp closed")
            self.buf += chunk
        head, self.buf = self.buf.split(b"\r\n\r\n", 1)
        length = int(head.split(b":")[1].strip())
        while len(self.buf) < length:
            chunk = self.proc.stdout.read1(4096)
            if not chunk:
                raise EOFError("lsp closed")
            self.buf += chunk
        body, self.buf = self.buf[:length], self.buf[length:]
        return json.loads(body)

lsp = Lsp()
lsp.send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})
resp = lsp.recv()
caps = resp["result"]["capabilities"]
check("lsp initialize capabilities",
      caps.get("hoverProvider") and caps.get("definitionProvider")
      and "completionProvider" in caps, json.dumps(resp))

uri = "file:///tmp/lsp_test.xp"
bad_src = "pulse add(a: int, b: int) -> int { return a + b }\npulse main() { beam add(1) }\n"
lsp.send({"jsonrpc": "2.0", "method": "textDocument/didOpen",
          "params": {"textDocument": {"uri": uri, "languageId": "xphage",
                                      "version": 1, "text": bad_src}}})
note = lsp.recv()
diags = note["params"]["diagnostics"]
check("lsp diagnostics from sema", len(diags) >= 1
      and diags[0]["severity"] == 1 and diags[0]["code"].startswith("XP"),
      json.dumps(note))

good_src = "pulse add(a: int, b: int) -> int { return a + b }\npulse main() { beam add(1, 2) }\n"
lsp.send({"jsonrpc": "2.0", "method": "textDocument/didChange",
          "params": {"textDocument": {"uri": uri, "version": 2},
                     "contentChanges": [{"text": good_src}]}})
note = lsp.recv()
check("lsp diagnostics clear on fix", note["params"]["diagnostics"] == [],
      json.dumps(note))

lsp.send({"jsonrpc": "2.0", "id": 2, "method": "textDocument/completion",
          "params": {"textDocument": {"uri": uri},
                     "position": {"line": 1, "character": 20}}})
resp = lsp.recv()
labels = [i["label"] for i in resp["result"]]
check("lsp completion keywords+decls", "pulse" in labels and "add" in labels,
      str(labels[:10]))

lsp.send({"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
          "params": {"textDocument": {"uri": uri},
                     "position": {"line": 1, "character": 21}}})
resp = lsp.recv()
value = resp["result"]["contents"]["value"]
check("lsp hover signature", "pulse add(a: int, b: int) -> int" in value, value)

lsp.send({"jsonrpc": "2.0", "id": 4, "method": "textDocument/definition",
          "params": {"textDocument": {"uri": uri},
                     "position": {"line": 1, "character": 21}}})
resp = lsp.recv()
check("lsp go-to-definition", resp["result"]["range"]["start"]["line"] == 0,
      json.dumps(resp))

# Incremental sync: ranged edit breaks then fixes the call.
lsp.send({"jsonrpc": "2.0", "method": "textDocument/didChange",
          "params": {"textDocument": {"uri": uri, "version": 3},
                     "contentChanges": [{"range": {
                         "start": {"line": 1, "character": 22},
                         "end": {"line": 1, "character": 23}},
                         "text": "x"}]}})
note = lsp.recv()
check("lsp incremental change diagnostics",
      len(note["params"]["diagnostics"]) >= 1, json.dumps(note))
lsp.send({"jsonrpc": "2.0", "method": "textDocument/didChange",
          "params": {"textDocument": {"uri": uri, "version": 4},
                     "contentChanges": [{"range": {
                         "start": {"line": 1, "character": 22},
                         "end": {"line": 1, "character": 23}},
                         "text": "d"}]}})
note = lsp.recv()
check("lsp incremental fix clears diagnostics",
      note["params"]["diagnostics"] == [], json.dumps(note))

lsp.send({"jsonrpc": "2.0", "id": 6, "method": "textDocument/documentSymbol",
          "params": {"textDocument": {"uri": uri}}})
resp = lsp.recv()
names = [i["name"] for i in resp["result"]]
check("lsp document symbols", "add" in names and "main" in names, str(names))

lsp.send({"jsonrpc": "2.0", "id": 7, "method": "workspace/symbol",
          "params": {"query": "add"}})
resp = lsp.recv()
check("lsp workspace symbols",
      any(i["name"] == "add" for i in resp["result"]), json.dumps(resp))

lsp.send({"jsonrpc": "2.0", "id": 8, "method": "textDocument/formatting",
          "params": {"textDocument": {"uri": uri}, "options": {}}})
resp = lsp.recv()
check("lsp formatting edit",
      len(resp["result"]) == 1 and "pulse add" in resp["result"][0]["newText"],
      json.dumps(resp)[:200])

# Tri-modular sibling definition: geo.xp0 calls a pulse declared
# in geo.xh on disk (not opened).
with tempfile.TemporaryDirectory() as td:
    open(os.path.join(td, "geo.xh"), "w").write(
        "forge Vec2 { x: int = 0  y: int = 0 }\n"
        "pulse vec_len2(v: Vec2) -> int { return v.x * v.x + v.y * v.y }\n")
    xp0 = os.path.join(td, "geo.xp0")
    src = "pulse main() {\n    beam vec_len2(spawn Vec2 { x: 3  y: 4 })\n}\n"
    open(xp0, "w").write(src)
    suri = "file://" + xp0
    lsp.send({"jsonrpc": "2.0", "method": "textDocument/didOpen",
              "params": {"textDocument": {"uri": suri, "languageId": "xphage",
                                          "version": 1, "text": src}}})
    lsp.recv()  # diagnostics (single-file view)
    lsp.send({"jsonrpc": "2.0", "id": 9, "method": "textDocument/definition",
              "params": {"textDocument": {"uri": suri},
                         "position": {"line": 1, "character": 10}}})
    resp = lsp.recv()
    check("lsp sibling definition crosses .xp0 -> .xh",
          resp["result"]["uri"].endswith("geo.xh")
          and resp["result"]["range"]["start"]["line"] == 1,
          json.dumps(resp))

lsp.send({"jsonrpc": "2.0", "id": 5, "method": "shutdown", "params": None})
resp = lsp.recv()
check("lsp shutdown", resp["result"] is None)
lsp.send({"jsonrpc": "2.0", "method": "exit"})
rc = lsp.proc.wait(timeout=10)
check("lsp exit code", rc == 0, str(rc))

print()
if FAILURES:
    print(f"tools: {len(FAILURES)} FAILED: {FAILURES}")
    sys.exit(1)
print("tools: all passed")
