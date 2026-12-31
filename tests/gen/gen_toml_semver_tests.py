#!/usr/bin/env python3
"""Generate tests/golden/stdlib/toml_semver.{xp,expected}.

Oracle: Python's tomllib validates every document (valid ones must
parse there, invalid ones must be rejected there, except the few
marked ours-only where TOML/Python are more permissive than the
module contract: i64 overflow, float overflow, nesting depth).
The expected serializer output is computed here from the tomllib
value using the module's documented deterministic rules (sorted
keys, scalars before [tables] before [[arrays]], 6-significant-
digit floats). SemVer expectations come from an independent
implementation of SemVer 2.0.0 precedence + the documented
constraint rules.
"""
import datetime
import math
import pathlib
import re
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_XP = ROOT / "tests/golden/stdlib/toml_semver.xp"
OUT_EXP = ROOT / "tests/golden/stdlib/toml_semver.expected"

# ---------------------------------------------------------------- TOML oracle

def quote(s):
    out = '"'
    for ch in s:
        o = ord(ch)
        if ch == '"':
            out += '\\"'
        elif ch == "\\":
            out += "\\\\"
        elif o == 8:
            out += "\\b"
        elif o == 9:
            out += "\\t"
        elif o == 10:
            out += "\\n"
        elif o == 12:
            out += "\\f"
        elif o == 13:
            out += "\\r"
        elif o < 32 or o == 127:
            out += "\\u00%02x" % o
        else:
            out += ch
    return out + '"'


def key_str(k):
    if k and re.fullmatch(r"[A-Za-z0-9_-]+", k):
        return k
    return quote(k)


def float_str(x):
    if math.isnan(x):
        return "nan"
    if math.isinf(x):
        return "inf" if x > 0 else "-inf"
    if x == 0:
        x = 0.0  # -0.0 parses to 0.0 in the module
    s = format(x, ".6g")
    if "." not in s and "e" not in s and "E" not in s:
        s += ".0"
    return s


def datetime_str(v):
    if isinstance(v, datetime.datetime):
        base = v.strftime("%Y-%m-%dT%H:%M:%S")
        if v.microsecond:
            base += (".%06d" % v.microsecond).rstrip("0")
        if v.tzinfo is not None:
            off = v.utcoffset()
            if off == datetime.timedelta(0):
                return base + "Z"
            total = int(off.total_seconds())
            sign = "+" if total >= 0 else "-"
            total = abs(total)
            return base + "%s%02d:%02d" % (sign, total // 3600, (total % 3600) // 60)
        return base
    if isinstance(v, datetime.date):
        return v.isoformat()
    if isinstance(v, datetime.time):
        base = v.strftime("%H:%M:%S")
        if v.microsecond:
            base += (".%06d" % v.microsecond).rstrip("0")
        return base
    raise TypeError(v)


def is_aot(v):
    return isinstance(v, list) and len(v) > 0 and all(isinstance(e, dict) for e in v)


def value_str(v):
    if isinstance(v, str):
        return quote(v)
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, float):
        return float_str(v)
    if isinstance(v, (datetime.datetime, datetime.date, datetime.time)):
        return datetime_str(v)
    if isinstance(v, list):
        return "[" + ", ".join(value_str(e) for e in v) + "]"
    if isinstance(v, dict):
        ks = sorted(v, key=lambda k: k.encode())
        return "{" + ", ".join(key_str(k) + " = " + value_str(v[k]) for k in ks) + "}"
    raise TypeError(v)


def emit_table(table, path):
    ks = sorted(table, key=lambda k: k.encode())
    out = ""
    for k in ks:
        v = table[k]
        if not isinstance(v, dict) and not is_aot(v):
            out += key_str(k) + " = " + value_str(v) + "\n"
    for k in ks:
        v = table[k]
        if isinstance(v, dict):
            child = path + [k]
            out += "[" + ".".join(key_str(c) for c in child) + "]\n"
            out += emit_table(v, child)
    for k in ks:
        v = table[k]
        if is_aot(v):
            child = path + [k]
            for el in v:
                out += "[[" + ".".join(key_str(c) for c in child) + "]]\n"
                out += emit_table(el, child)
    return out


VALID_DOCS = [
    # manifest shape: package table, dotted deps, array of bins
    'title = "xpm manifest"\n'
    "[package]\nname = \"demo\"\nversion = \"0.3.4\"\nedition = 2026\n"
    "[dependencies]\njson = \"^1.2.0\"\n"
    "[[bin]]\nname = \"demo\"\npath = \"src/main.xp\"\n"
    "[[bin]]\nname = \"demo-tool\"\n",
    # every scalar kind
    "dec = 1_000_000\nhex = 0xDEAD_BEEF\noct = 0o755\nbin = 0b1010\n"
    "neg = -42\nplus = +99\nzero = -0\n"
    "pi = 3.14159\nexp = 1e6\nsmall = 6.626e-34\nnegf = -0.01\n"
    "truth = true\nlie = false\n"
    "odt = 1979-05-27T07:32:00Z\noff = 1979-05-27 07:32:00.999-08:00\n"
    "ldt = 1979-05-27T07:32:00\nld = 1979-05-27\nlt = 07:32:00.5\n",
    # string forms
    'basic = "tab\\tnl\\nquote\\" uni\\u00e9 \\U0001F600"\n'
    "literal = 'C:\\path\\no\\escapes'\n"
    'ml = """\nfirst line\nsecond "quoted" and "" pair\n"""\n'
    'joined = """abc \\\n    def"""\n'
    "mllit = '''\nraw \\ text\n'''\n",
    # arrays and inline tables
    "ints = [1, 2, 3]\nnested = [[1, 2], [\"a\", \"b\"]]\n"
    "mixed = [1, \"a\", [true], { x = 1 }]\n"
    "point = { x = 1, y = 2 }\n"
    "points = [{ x = 1 }, { x = 2 }]\n"
    "empty_arr = []\nempty_inline = {}\n"
    "multi = [\n  1, # one\n  2,\n]\n",
    # quoted and dotted keys
    '"dotted.key" = 1\n\'literal key\' = 2\n"" = 3\n'
    "a.b.c = 4\na.b.d = 5\na.e = 6\n",
    # super-table after sub-table, sub-table under dotted
    "[x.y.z]\nw = 1\n[x]\nv = 2\n"
    "fruit.apple.color = \"red\"\n[fruit.apple.texture]\nsmooth = true\n",
    # arrays of tables with repeated sub-tables
    "[[fruits]]\nname = \"apple\"\n[fruits.physical]\ncolor = \"red\"\n"
    "[[fruits.varieties]]\nname = \"fuji\"\n"
    "[[fruits]]\nname = \"banana\"\n[fruits.physical]\ncolor = \"yellow\"\n",
    # comments and CRLF
    "# heading\r\nkey = \"value\" # trailing\r\n\r\n[table] # t\r\nother = 1\r\n",
    # empty and comment-only
    "",
    "# nothing here\n",
    # float rendering
    "a = 1.0\nb = 1e20\nc = 0.1\nd = 123456.0\ne = inf\nf = -inf\ng = nan\n",
    # integer extremes
    "max = 9223372036854775807\nmin = -9223372036854775808\n",
    # sorting: case, digits, underscore
    "zebra = 1\nApple = 2\napple = 3\n_underscore = 4\n\"9lives\" = 5\n",
    # unicode and control escapes round-trip
    'emoji = "héllo 😀"\nctrl = "a\\u0001b\\u007fc"\n',
    # inline dotted keys
    "a = { b.c = 1, b.d = 2, e = 3 }\n",
    # deep tables and an aot-only table
    "[a.b.c.d]\nleaf = true\n[only]\n[[only.items]]\nn = 1\n[[only.items]]\nn = 2\n",
    # datetime offsets
    "a = 2026-12-31T23:59:59+05:30\nb = 2024-02-29\nc = 00:00:00\n",
]

INVALID_DOCS = [
    "a = 1\na = 2\n",                                  # duplicate key
    "[t]\na = 1\n[t]\nb = 2\n",                        # table twice
    "a.b = 1\n[a]\nc = 2\n",                           # dotted then header
    "[a.b]\nx = 1\n[a]\nb.c = 2\n",                    # header then dotted
    "a = { b = 1 }\na.c = 2\n",                        # extend inline
    "a = []\n[[a]]\nb = 1\n",                          # aot over static array
    "[[a]]\nb = 1\n[a]\nc = 2\n",                      # table after aot
    "a = 2023-02-29\n",                                # not a leap year
    "a = 24:00:00\n",                                  # hour out of range
    "a = 01\n",                                        # leading zero
    "a = 1__2\n",                                      # underscore placement
    "a = _1\n",
    "a = 1_\n",
    'a = "bad \\q escape"\n',
    'a = "unterminated\n',
    "a 1\n",                                           # missing =
    "a = junk\n",                                      # bare junk value
    "a = [1 2]\n",                                     # missing comma
    "a = { b = 1, }\n",                                # inline trailing comma
    "a = { b = 1,\nc = 2 }\n",                         # inline newline
    "a = 0xZZ\n",                                      # bad hex digit
    "a = 1.\n",                                        # missing frac digits
    "a = .5\n",                                        # missing int part
    "= 1\n",                                           # missing key
    "a = { b = 1, b = 2 }\n",                          # duplicate in inline
    "a = 1\n[[a]]\nb = 2\n",                           # aot over scalar
    "a = 1979-05-27T07:32:00+24:00\n",                 # offset out of range
    "[a]\nb = 1\n[a.b]\nc = 2\n[a]\nd = 3\n",          # redeclare after sub
    "a.b = 1\na = 2\n",                                # dotted then leaf
    'a = """unterminated\n',
]

# Rejected by the module contract but accepted by tomllib/Python.
OURS_ONLY_INVALID = [
    "a = 9223372036854775808\n",                       # i64 overflow
    "a = 0xFFFFFFFFFFFFFFFF\n",                        # i64 overflow (hex)
    "a = 1e999\n",                                     # float overflow
    "a = " + "[" * 600 + "]" * 600 + "\n",             # nesting depth
]

# ---------------------------------------------------------------- SemVer oracle

SEMVER_RE = re.compile(
    r"^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)"
    r"(?:-((?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*)"
    r"(?:\.(?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*))*))?"
    r"(?:\+([0-9a-zA-Z-]+(?:\.[0-9a-zA-Z-]+)*))?$"
)


def sv_parse(s):
    m = SEMVER_RE.match(s)
    if not m:
        return None
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)),
            m.group(4) or "", m.group(5) or "")


def sv_format(v):
    out = "%d.%d.%d" % v[:3]
    if v[3]:
        out += "-" + v[3]
    if v[4]:
        out += "+" + v[4]
    return out


def sv_compare(a, b):
    if a[:3] != b[:3]:
        return -1 if a[:3] < b[:3] else 1
    pa, pb = a[3], b[3]
    if not pa and not pb:
        return 0
    if not pa:
        return 1
    if not pb:
        return -1
    ia, ib = pa.split("."), pb.split(".")
    for x, y in zip(ia, ib):
        if x == y:
            continue
        xn, yn = x.isdigit(), y.isdigit()
        if xn and yn:
            return -1 if int(x) < int(y) else 1
        if xn:
            return -1
        if yn:
            return 1
        return -1 if x < y else 1
    if len(ia) == len(ib):
        return 0
    return -1 if len(ia) < len(ib) else 1


def sv_partial(text):
    """(given, major, minor, patch, prerelease) or None if malformed."""
    rest = text
    if "+" in rest:
        rest, build = rest.split("+", 1)
        if not re.fullmatch(r"[0-9a-zA-Z-]+(\.[0-9a-zA-Z-]+)*", build):
            return None
    pre = ""
    if "-" in rest:
        rest, pre = rest.split("-", 1)
        if not re.fullmatch(
                r"(0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*)"
                r"(\.(0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*))*", pre):
            return None
    parts = rest.split(".")
    if len(parts) > 3:
        return None
    values, given, seen_wild = [], 0, False
    for part in parts:
        if part in ("x", "X", "*"):
            seen_wild = True
            values.append(0)
        elif seen_wild:
            return None
        elif re.fullmatch(r"0|[1-9]\d*", part):
            values.append(int(part))
            given += 1
        else:
            return None
    while len(values) < 3:
        values.append(0)
    if pre and given != 3:
        return None
    return (given, values[0], values[1], values[2], pre)


def sv_satisfies(v, constraint):
    """True/False, or None for a malformed constraint."""
    constraint = constraint.strip()
    if not constraint:
        return True
    for clause in constraint.split(","):
        clause = clause.strip()
        if not clause:
            return None
        op, rest = "=", clause
        for cand in (">=", "<=", "!=", ">", "<", "=", "^", "~"):
            if clause.startswith(cand):
                op, rest = cand, clause[len(cand):].strip()
                break
        if not rest:
            return None
        p = sv_partial(rest)
        if p is None:
            return None
        given, major, minor, patch, pre = p
        base = (major, minor, patch, pre, "")
        cmp = sv_compare(v, base)
        ceiling = None
        if given == 1:
            ceiling = (major + 1, 0, 0, "", "")
        elif given == 2:
            ceiling = (major, minor + 1, 0, "", "")
        if op == "=":
            ok = cmp == 0 if given == 3 else True if given == 0 else \
                cmp >= 0 and sv_compare(v, ceiling) < 0
        elif op == "!=":
            ok = cmp != 0 if given == 3 else False if given == 0 else \
                cmp < 0 or sv_compare(v, ceiling) >= 0
        elif op == ">=":
            ok = cmp >= 0
        elif op == "<":
            ok = cmp < 0
        elif op == ">":
            ok = cmp > 0 if given == 3 else False if given == 0 else \
                sv_compare(v, ceiling) >= 0
        elif op == "<=":
            ok = cmp <= 0 if given == 3 else True if given == 0 else \
                sv_compare(v, ceiling) < 0
        elif op == "^":
            if major > 0 or given == 1:
                ceil = (major + 1, 0, 0, "", "")
            elif minor > 0 or given == 2:
                ceil = (0, minor + 1, 0, "", "")
            else:
                ceil = (0, 0, patch + 1, "", "")
            ok = cmp >= 0 and sv_compare(v, ceil) < 0
        elif op == "~":
            ceil = (major + 1, 0, 0, "", "") if given <= 1 else \
                (major, minor + 1, 0, "", "")
            ok = cmp >= 0 and sv_compare(v, ceil) < 0
        else:
            return None
        if not ok:
            return False
    return True


SV_VALID = ["0.0.0", "1.2.3", "10.20.30", "1.0.0-alpha", "1.0.0-alpha.1",
            "1.0.0-alpha.beta", "1.0.0-beta", "1.0.0-beta.2", "1.0.0-beta.11",
            "1.0.0-rc.1", "1.0.0", "1.2.3+build.42", "0.3.4",
            "1.0.0-x-y-z.-", "999999999.0.0"]
SV_INVALID = ["", "1", "1.2", "01.2.3", "1.02.3", "1.2.03", "1.2.3-",
              "1.2.3-alpha..1", "1.2.3-alpha.01", "v1.2.3", "1.2.3+",
              "1.2.x", " 1.2.3", "1.2.3 ", "1.2.3-alpha_beta", "1.2.3.4",
              "-1.2.3", "1.2.3-+build"]
SV_CHAIN = ["1.0.0-alpha", "1.0.0-alpha.1", "1.0.0-alpha.beta",
            "1.0.0-beta", "1.0.0-beta.2", "1.0.0-beta.11", "1.0.0-rc.1",
            "1.0.0"]
SV_CMP = [(SV_CHAIN[i], SV_CHAIN[i + 1]) for i in range(len(SV_CHAIN) - 1)] + [
    ("1.0.0", "1.0.0"), ("2.1.1", "2.1.0"), ("0.1.10", "0.1.9"),
    ("1.0.0+build", "1.0.0+other"), ("1.0.0-1", "1.0.0-alpha"),
    ("1.0.0-99999999999999999999", "1.0.0-100000000000000000000"),
    ("1.0.0-alpha", "1.0.0-alpha.1"),
]
SV_SAT = [
    ("1.9.9", "^1.2.3"), ("2.0.0", "^1.2.3"), ("1.2.2", "^1.2.3"),
    ("0.2.9", "^0.2.3"), ("0.3.0", "^0.2.3"),
    ("0.0.3", "^0.0.3"), ("0.0.4", "^0.0.3"),
    ("0.3.9", "^0.3.4"), ("0.4.0", "^0.3.4"),
    ("1.2.9", "~1.2.3"), ("1.3.0", "~1.2.3"), ("1.9.0", "~1"),
    ("2.0.0", "~1"), ("1.2.7", "1.2.x"), ("1.3.0", "1.2.x"),
    ("1.99.0", "1.x"), ("2.0.0", "1.*"), ("9.9.9", "*"),
    ("1.5.0", ">=1.2, <2.0.0"), ("2.0.0", ">=1.2, <2.0.0"),
    ("1.3.0", ">1.2"), ("1.2.9", ">1.2"), ("1.2.9", "<=1.2"),
    ("1.3.0", "<=1.2"), ("1.2.4", "!=1.2.3"), ("1.2.3", "!=1.2.3"),
    ("1.2.0", "=1.2"), ("1.0.0-alpha", "<1.0.0"),
    ("1.2.3", "1.2.3"), ("1.2.3", ""), ("0.1.0", "^0"),
    ("1.0.0", "^0"), ("0.0.9", "~0.0"), ("0.1.0", "~0.0"),
]
SV_SAT_INVALID = ["^", ">=", "1.2.3.4", "^01.2", ">=1.2,,<2", "x.2",
                  "1.x.3", "=>1.2.3", "~1.2.3-", ">=1.2-alpha"]

# ---------------------------------------------------------------- generation

def xp_str(s):
    out = '"'
    for ch in s:
        o = ord(ch)
        if ch == '"':
            out += '\\"'
        elif ch == "\\":
            out += "\\\\"
        elif ch == "\n":
            out += "\\n"
        elif ch == "\r":
            out += "\\r"
        elif ch == "\t":
            out += "\\t"
        elif o < 32 or o == 127:
            out += "\\u%04x" % o
        else:
            out += ch
    return out + '"'


def main():
    lines = []
    body = []

    for i, doc in enumerate(VALID_DOCS):
        value = tomllib.loads(doc)  # oracle must accept
        lines.append("== doc %d" % i)
        lines.append(emit_table(value, []))
        lines.append("roundtrip=true")
        body.append("    show_doc(%d, %s)" % (i, xp_str(doc)))

    for i, doc in enumerate(INVALID_DOCS):
        try:
            tomllib.loads(doc)
        except Exception:
            pass
        else:
            raise AssertionError("tomllib accepts invalid doc %d: %r" % (i, doc))
        lines.append("== bad %d invalid" % i)
        body.append("    show_bad(%d, %s)" % (i, xp_str(doc)))

    for i, doc in enumerate(OURS_ONLY_INVALID):
        lines.append("== ours %d invalid" % i)
        body.append("    show_ours(%d, %s)" % (i, xp_str(doc)))

    # accessor checks on a manifest document
    manifest = VALID_DOCS[0]
    mv = tomllib.loads(manifest)
    lines.append("accessor name=%s version=%s edition=%d bins=%d kind=%s missing=%s" % (
        mv["package"]["name"], mv["package"]["version"],
        mv["package"]["edition"], len(mv["bin"]), "array", "none"))
    body.append("    show_accessors(%s)" % xp_str(manifest))

    for s in SV_VALID:
        v = sv_parse(s)
        assert v is not None, s
        lines.append("sv %s -> %s pre=%s" % (s, sv_format(v),
                                             "true" if v[3] else "false"))
        body.append("    show_sv(%s)" % xp_str(s))
    for s in SV_INVALID:
        assert sv_parse(s) is None, s
        lines.append("sv %s -> invalid" % s)
        body.append("    show_sv(%s)" % xp_str(s))
    for a, b in SV_CMP:
        lines.append("cmp %s %s = %d" % (a, b, sv_compare(sv_parse(a), sv_parse(b))))
        body.append("    show_cmp(%s, %s)" % (xp_str(a), xp_str(b)))
    for v, c in SV_SAT:
        r = sv_satisfies(sv_parse(v), c)
        assert r is not None, (v, c)
        lines.append("sat %s [%s] = %s" % (v, c, "true" if r else "false"))
        body.append("    show_sat(%s, %s)" % (xp_str(v), xp_str(c)))
    for c in SV_SAT_INVALID:
        assert sv_satisfies(sv_parse("1.2.3"), c) is None, c
        lines.append("sat 1.2.3 [%s] = err" % c)
        body.append("    show_sat(%s, %s)" % (xp_str("1.2.3"), xp_str(c)))

    base = sv_parse("1.2.3-rc.1+build")
    lines.append("bump %s %s %s" % (
        sv_format((base[0] + 1, 0, 0, "", "")),
        sv_format((base[0], base[1] + 1, 0, "", "")),
        sv_format((base[0], base[1], base[2] + 1, "", ""))))
    body.append('    show_bumps("1.2.3-rc.1+build")')

    program = '''~link "toml"
~link "semver"

// Generated by tests/gen/gen_toml_semver_tests.py -- do not edit
// by hand. Expected output: Python tomllib + documented serializer
// rules for TOML, an independent SemVer 2.0.0 oracle for semver.

pulse show_doc(idx: int, doc: str) {
    atom parsed = toml_parse(doc)
    probe parsed {
        diverge Result.Ok(v) -> {
            beam f"== doc {idx}"
            atom text = toml_stringify(v)
            beam text
            atom again = toml_parse(text)
            probe again {
                diverge Result.Ok(v2) -> { beam f"roundtrip={toml_equal(v, v2)}" }
                diverge Result.Err(e) -> { beam f"roundtrip=reparse-err {e.position} {e.message}" }
            }
        }
        diverge Result.Err(e) -> { beam f"== doc {idx} UNEXPECTED-ERR {e.position} {e.message}" }
    }
}

pulse show_bad(idx: int, doc: str) {
    atom parsed = toml_parse(doc)
    probe parsed {
        diverge Result.Ok(v) -> { beam f"== bad {idx} UNEXPECTED-OK" }
        diverge Result.Err(e) -> { beam f"== bad {idx} invalid" }
    }
}

pulse show_ours(idx: int, doc: str) {
    atom parsed = toml_parse(doc)
    probe parsed {
        diverge Result.Ok(v) -> { beam f"== ours {idx} UNEXPECTED-OK" }
        diverge Result.Err(e) -> { beam f"== ours {idx} invalid" }
    }
}

pulse opt_toml_str(o: Option<Toml>) -> str {
    probe o {
        diverge Option.Some(v) -> {
            atom s = toml_as_string(v)
            probe s {
                diverge Option.Some(text) -> { return text }
                diverge Option.None -> { return "<not-string>" }
            }
        }
        diverge Option.None -> { return "<none>" }
    }
    return "<none>"
}

pulse show_accessors(doc: str) {
    atom parsed = toml_parse(doc)
    probe parsed {
        diverge Result.Ok(v) -> {
            atom name = opt_toml_str(toml_get_path(v, "package.name"))
            atom version = opt_toml_str(toml_get_path(v, "package.version"))
            shadow edition = -1
            atom ed = toml_get_path(v, "package.edition")
            probe ed {
                diverge Option.Some(ev) -> {
                    atom n = toml_as_int(ev)
                    probe n {
                        diverge Option.Some(nv) -> { edition = nv }
                        diverge Option.None -> { }
                    }
                }
                diverge Option.None -> { }
            }
            shadow bins = -1
            shadow kind = "?"
            atom bin = toml_get(v, "bin")
            probe bin {
                diverge Option.Some(bv) -> {
                    kind = toml_kind(bv)
                    atom ln = toml_len(bv)
                    probe ln {
                        diverge Option.Some(nv) -> { bins = nv }
                        diverge Option.None -> { }
                    }
                }
                diverge Option.None -> { }
            }
            shadow missing = opt_toml_str(toml_get_path(v, "package.nope"))
            if missing == "<none>" { missing = "none" }
            beam f"accessor name={name} version={version} edition={edition} bins={bins} kind={kind} missing={missing}"
        }
        diverge Result.Err(e) -> { beam f"accessor UNEXPECTED-ERR {e.position} {e.message}" }
    }
}

pulse show_sv(s: str) {
    atom parsed = semver_parse(s)
    probe parsed {
        diverge Result.Ok(v) -> { beam f"sv {s} -> {semver_format(v)} pre={semver_is_prerelease(v)}" }
        diverge Result.Err(e) -> { beam f"sv {s} -> invalid" }
    }
}

pulse show_cmp(a: str, b: str) {
    atom pa = semver_parse(a)
    atom pb = semver_parse(b)
    probe pa {
        diverge Result.Ok(va) -> {
            probe pb {
                diverge Result.Ok(vb) -> { beam f"cmp {a} {b} = {semver_compare(va, vb)}" }
                diverge Result.Err(e) -> { beam f"cmp {a} {b} = UNEXPECTED-ERR" }
            }
        }
        diverge Result.Err(e) -> { beam f"cmp {a} {b} = UNEXPECTED-ERR" }
    }
}

pulse show_sat(v: str, c: str) {
    atom pv = semver_parse(v)
    probe pv {
        diverge Result.Ok(parsed) -> {
            atom r = semver_satisfies(parsed, c)
            probe r {
                diverge Result.Ok(yes) -> { beam f"sat {v} [{c}] = {yes}" }
                diverge Result.Err(e) -> { beam f"sat {v} [{c}] = err" }
            }
        }
        diverge Result.Err(e) -> { beam f"sat {v} [{c}] = UNEXPECTED-ERR" }
    }
}

pulse show_bumps(s: str) {
    atom pv = semver_parse(s)
    probe pv {
        diverge Result.Ok(v) -> {
            beam f"bump {semver_format(semver_bump_major(v))} {semver_format(semver_bump_minor(v))} {semver_format(semver_bump_patch(v))}"
        }
        diverge Result.Err(e) -> { beam "bump UNEXPECTED-ERR" }
    }
}

pulse main() -> int {
''' + "\n".join(body) + '''
    return 0
}
'''
    OUT_XP.write_text(program)
    # beam adds a newline after the stringified document, which
    # itself ends with one; emit_table already carries that, and
    # the join below adds the beam newline.
    OUT_EXP.write_text("\n".join(lines) + "\n")
    print("wrote", OUT_XP, "and", OUT_EXP)


if __name__ == "__main__":
    main()
