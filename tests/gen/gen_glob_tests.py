#!/usr/bin/env python3
"""Generate tests/golden/stdlib/glob.{xp,expected}.

Oracle: an independent Python implementation of the glob module's
documented contract. Matching is done by translating a pattern to a
regular expression and using `re` -- a different mechanism from the
module's star-backtracking scan and memoised segment DP, so a bug
in one does not hide in the other. Where the documented semantics
coincide with Python's own libraries, the generator also
cross-checks against them and refuses to emit a suite that
disagrees:

  * name matching (no braces/escapes/'^'-negation/POSIX classes)
    against fnmatch.fnmatchcase;
  * filesystem expansion (no braces) against glob.glob with
    recursive=True on a real tree mirroring the one the generated
    program builds (hidden-file and '**' rules coincide there).

The generated program builds its tree under io_make_temp_dir() and
prints results with the root replaced by "<root>", so the expected
output is machine-independent.
"""
import fnmatch
import glob as pyglob
import os
import pathlib
import re
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_XP = ROOT / "tests/golden/stdlib/glob.xp"
OUT_EXP = ROOT / "tests/golden/stdlib/glob.expected"

POSIX_CLASSES = {
    "alnum": "A-Za-z0-9", "alpha": "A-Za-z", "blank": " \t",
    "cntrl": "\x00-\x1f\x7f", "digit": "0-9", "graph": "!-~",
    "lower": "a-z", "print": " -~", "punct": r"!-/:-@\[-`{-~",
    "space": r" \t\n\v\f\r", "upper": "A-Z", "xdigit": "A-Fa-f0-9",
}


class GlobError(Exception):
    def __init__(self, pos, message):
        self.pos = pos
        self.message = message


def class_end(s, i):
    j = i + 1
    if j < len(s) and s[j] in "!^":
        j += 1
    if j < len(s) and s[j] == "]":
        j += 1
    while j < len(s):
        if s[j] == "\\":
            j += 2
            continue
        if s[j] == "[" and j + 1 < len(s) and s[j + 1] == ":":
            close = s.find(":]", j + 2)
            if close >= 0:
                j = close + 2
                continue
        if s[j] == "]":
            return j + 1
        j += 1
    return -1


def validate_class(s, i):
    end = class_end(s, i)
    if end < 0:
        raise GlobError(len(s[:i].encode()), "unterminated character class")
    j = i + 1
    if j < len(s) and s[j] in "!^":
        j += 1
    if j >= end - 1:
        raise GlobError(len(s[:i].encode()), "empty character class")
    first = True
    while j < end - 1:
        if s[j] == "]" and first:
            first = False
            j += 1
            continue
        first = False
        if s[j] == "[" and j + 1 < len(s) and s[j + 1] == ":":
            close = s.find(":]", j + 2)
            if close >= 0 and close + 2 <= end - 1:
                name = s[j + 2:close]
                if name not in POSIX_CLASSES:
                    raise GlobError(
                        len(s[:j].encode()),
                        f"unknown POSIX character class [:{name}:]")
                j = close + 2
                continue
        if s[j] == "\\":
            if j + 1 >= end - 1:
                raise GlobError(len(s[:j].encode()),
                                "trailing escape in character class")
            lo = s[j + 1]
            j += 2
        else:
            lo = s[j]
            j += 1
        if j + 1 < end and s[j] == "-" and s[j + 1] != "]":
            if s[j + 1] == "\\":
                if j + 2 >= end - 1:
                    raise GlobError(
                        len(s[:j + 1].encode()),
                        "trailing escape in character class")
                hi = s[j + 2]
                j += 3
            else:
                hi = s[j + 1]
                j += 2
            if ord(hi) < ord(lo):
                raise GlobError(len(s[:i].encode()),
                                "reversed range in character class")
    return end


def validate(pattern):
    stack = []
    i = 0
    while i < len(pattern):
        c = pattern[i]
        if c == "\\":
            if i + 1 >= len(pattern):
                raise GlobError(len(pattern[:i].encode()), "trailing escape")
            i += 2
            continue
        if c == "[":
            i = validate_class(pattern, i)
            continue
        if c == "{":
            if len(stack) >= 64:
                raise GlobError(len(pattern[:i].encode()),
                                "brace nesting deeper than 64")
            stack.append(i)
        elif c == "}":
            if not stack:
                raise GlobError(len(pattern[:i].encode()), "unmatched '}'")
            stack.pop()
        i += 1
    if stack:
        raise GlobError(len(pattern[:stack[0]].encode()), "unterminated '{'")


def first_brace(s):
    i = 0
    while i < len(s):
        if s[i] == "\\":
            i += 2
            continue
        if s[i] == "[":
            end = class_end(s, i)
            if end < 0:
                return -1
            i = end
            continue
        if s[i] == "{":
            return i
        i += 1
    return -1


def brace_close(s, open_):
    depth = 0
    i = open_
    while i < len(s):
        if s[i] == "\\":
            i += 2
            continue
        if s[i] == "[":
            end = class_end(s, i)
            if end < 0:
                return -1
            i = end
            continue
        if s[i] == "{":
            depth += 1
        elif s[i] == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def expand_braces(pattern):
    validate(pattern)
    out = []

    def rec(pat):
        open_ = first_brace(pat)
        if open_ < 0:
            if len(out) >= 512:
                raise GlobError(0, "brace expansion exceeds 512 alternatives")
            out.append(pat)
            return
        close = brace_close(pat, open_)
        prefix, suffix = pat[:open_], pat[close + 1:]
        alts, depth, start, i = [], 0, open_ + 1, open_ + 1
        while i < close:
            c = pat[i]
            if c == "\\":
                i += 2
                continue
            if c == "[":
                end = class_end(pat, i)
                if end < 0 or end > close:
                    break
                i = end
                continue
            if c == "{":
                depth += 1
            elif c == "}":
                depth -= 1
            elif c == "," and depth == 0:
                alts.append(pat[start:i])
                start = i + 1
            i += 1
        alts.append(pat[start:close])
        for alt in alts:
            rec(prefix + alt + suffix)

    rec(pattern)
    return out


def class_regex(s, i):
    """Regex fragment for the validated class at i; (fragment, end)."""
    end = class_end(s, i)
    j = i + 1
    negate = False
    if j < len(s) and s[j] in "!^":
        negate = True
        j += 1
    parts = []
    first = True
    while j < end - 1:
        if s[j] == "]" and first:
            first = False
            parts.append(re.escape("]"))
            j += 1
            continue
        first = False
        if s[j] == "[" and j + 1 < len(s) and s[j + 1] == ":":
            close = s.find(":]", j + 2)
            if close >= 0 and close + 2 <= end - 1:
                parts.append(POSIX_CLASSES[s[j + 2:close]])
                j = close + 2
                continue
        if s[j] == "\\":
            lo = s[j + 1]
            j += 2
        else:
            lo = s[j]
            j += 1
        if j + 1 < end and s[j] == "-" and s[j + 1] != "]":
            if s[j + 1] == "\\":
                hi = s[j + 2]
                j += 3
            else:
                hi = s[j + 1]
                j += 2
            parts.append(re.escape(lo) + "-" + re.escape(hi))
        else:
            parts.append(re.escape(lo))
    return "[" + ("^" if negate else "") + "".join(parts) + "]", end


def flat_regex(pattern):
    out = []
    i = 0
    while i < len(pattern):
        c = pattern[i]
        if c == "*":
            out.append(".*")
            i += 1
        elif c == "?":
            out.append(".")
            i += 1
        elif c == "[":
            frag, i = class_regex(pattern, i)
            out.append(frag)
        elif c == "\\":
            out.append(re.escape(pattern[i + 1]))
            i += 2
        else:
            out.append(re.escape(c))
            i += 1
    return "".join(out)


def match_flat(pattern, name, ci=False):
    flags = re.DOTALL | (re.IGNORECASE | re.ASCII if ci else 0)
    return re.fullmatch(flat_regex(pattern), name, flags) is not None


def match_name(pattern, name, ci=False):
    try:
        alts = expand_braces(pattern)
    except GlobError:
        return False
    return any(match_flat(a, name, ci) for a in alts)


def split_path(s):
    out = []
    i = 0
    if s.startswith("/"):
        out.append("")
        i = 1
    for seg in s[i:].split("/"):
        if seg == "":
            continue
        if seg == "." and (len(out) == 0 or out == [""]):
            continue
        out.append(seg)
    return out


def match_path_alt(pattern, path, ci=False):
    pats, segs = split_path(pattern), split_path(path)
    memo = {}

    def rec(pi, si):
        if (pi, si) not in memo:
            if pi >= len(pats):
                r = si >= len(segs)
            elif pats[pi] == "**":
                r = any(rec(pi + 1, k) for k in range(si, len(segs) + 1))
            elif si < len(segs) and match_flat(pats[pi], segs[si], ci):
                r = rec(pi + 1, si + 1)
            else:
                r = False
            memo[(pi, si)] = r
        return memo[(pi, si)]

    return rec(0, 0)


def match_path(pattern, path, ci=False):
    try:
        alts = expand_braces(pattern)
    except GlobError:
        return False
    return any(match_path_alt(a, path, ci) for a in alts)


def is_pattern(pattern):
    i = 0
    while i < len(pattern):
        if pattern[i] == "\\":
            i += 2
            continue
        if pattern[i] in "*?[{":
            return True
        i += 1
    return False


def escape(s):
    return "".join("\\" + c if c in "*?[]{},\\" else c for c in s)


def unescape(s):
    out, i = "", 0
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s):
            out += s[i + 1]
            i += 2
        else:
            out += s[i]
            i += 1
    return out


def static_prefix(pattern):
    head = pattern
    brace = first_brace(pattern)
    if brace >= 0:
        cut = brace
        while cut > 0 and pattern[cut - 1] != "/":
            cut -= 1
        if cut == 0:
            return "/" if pattern.startswith("/") else ""
        head = pattern[:cut - 1]
        if head == "":
            return "/"
    out = ""
    for k, seg in enumerate(split_path(head)):
        if k == 0 and seg == "":
            out = "/"
            continue
        if is_pattern(seg):
            break
        lit = unescape(seg)
        if out == "":
            out = lit
        elif out == "/":
            out = "/" + lit
        else:
            out = out + "/" + lit
    return out


# ---------------------------------------------------------------- tree
# Relative paths; trailing '/' marks a directory.
TREE = [
    "main.xp", "lib.xh", "README.md", ".gitignore",
    "src/", "src/main.xp", "src/util.xh", "src/notes.txt",
    "src/deep/", "src/deep/mod.xp", "src/deep/mod.xh",
    "src/.hidden.xp", ".config/", ".config/settings.toml",
    "tests/", "tests/a_test.xp", "tests/b_test.xp",
    "docs/", "docs/guide.md", "docs/api.md",
    "file1.txt", "file2.txt", "file10.txt",
]
DIRS = {p.rstrip("/") for p in TREE if p.endswith("/")}
FILES = [p for p in TREE if not p.endswith("/")]
ALL_ENTRIES = sorted(DIRS | set(FILES))


def expand_oracle(pattern, ci=False, include_hidden=False):
    """Expansion over TREE, relative to the tree root."""
    if pattern == "":
        return ("err", 7)
    try:
        validate(pattern)
        alts = expand_braces(pattern)
    except GlobError as e:
        return ("err", 7)
    results = set()
    for alt in alts:
        dirs_only = len(alt) > 1 and alt.endswith("/")
        pat = alt.rstrip("/") if dirs_only else alt
        if pat == "":
            return ("err", 7)
        segs = split_path(pat)
        for entry in ALL_ENTRIES:
            if dirs_only and entry not in DIRS:
                continue
            if not match_path_alt(pat, entry, ci):
                continue
            # Hidden rule: a segment not starting with '.' must not
            # match a dot-entry; '**' must not consume one either.
            if not include_hidden and hidden_blocked(segs, entry):
                continue
            results.add(entry)
        # A literal pattern naming a directory itself is in
        # ALL_ENTRIES already; nothing else can match.
    return ("ok", sorted(results))


def hidden_blocked(pat_segs, entry):
    """True when the only ways pat matches entry pass a dot-entry
    through a segment that does not start with '.'. Computed by
    re-running the segment match with that rule enforced."""
    segs = split_path(entry)
    memo = {}

    def seg_ok(pat, seg):
        if seg.startswith(".") and len(seg) > 1 and not pat.startswith("."):
            return False
        return match_flat(pat, seg)

    def rec(pi, si):
        if (pi, si) not in memo:
            if pi >= len(pat_segs):
                r = si >= len(segs)
            elif pat_segs[pi] == "**":
                r = rec(pi + 1, si) or (
                    si < len(segs)
                    and not (segs[si].startswith(".") and len(segs[si]) > 1)
                    and rec(pi, si + 1))
            elif si < len(segs) and seg_ok(pat_segs[pi], segs[si]):
                r = rec(pi + 1, si + 1)
            else:
                r = False
            memo[(pi, si)] = r
        return memo[(pi, si)]

    return not rec(0, 0)


def cross_check_expand(pattern):
    """Compare the oracle with Python glob on a real tree, for the
    subset where the semantics coincide (no braces)."""
    if "{" in pattern or "\\" in pattern:
        return
    with tempfile.TemporaryDirectory() as td:
        for d in DIRS:
            os.makedirs(os.path.join(td, d), exist_ok=True)
        for f in FILES:
            p = os.path.join(td, f)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            pathlib.Path(p).write_text("x")
        got = sorted(
            os.path.relpath(p, td)
            for p in pyglob.glob(os.path.join(td, pattern), recursive=True))
        # Python returns directories with the pattern's trailing
        # slash preserved in some versions; normalise.
        got = sorted(g.rstrip("/") for g in got if g != ".")
        want = expand_oracle(pattern)[1]
        assert got == want, f"glob cross-check {pattern!r}: py={got} oracle={want}"


def cross_check_name(pattern, name):
    if any(c in pattern for c in "{}\\") or "[^" in pattern or "[:" in pattern:
        return
    try:
        validate(pattern)
    except GlobError:
        return
    want = fnmatch.fnmatchcase(name, pattern)
    got = match_name(pattern, name)
    assert got == want, f"fnmatch cross-check {pattern!r} {name!r}: {got} != {want}"


# ---------------------------------------------------------------- cases
NAME_CASES = [
    ("*.xp", "main.xp"), ("*.xp", "main.xh"), ("*.xp", ".xp"),
    ("*", ""), ("*", "anything/at/all"), ("?", "a"), ("?", ""),
    ("?", "ab"), ("?", "é"), ("?", "ক"), ("??", "éক"),
    ("file?.txt", "file1.txt"), ("file?.txt", "file10.txt"),
    ("file*.txt", "file10.txt"), ("a*b*c", "aXXbYYc"),
    ("a*b*c", "acb"), ("*a*a*a*b", "aaaaaaaaaaaaaaaaaaaaab"),
    ("*a*a*a*b", "aaaaaaaaaaaaaaaaaaaaaa"),
    ("[abc].xp", "b.xp"), ("[abc].xp", "d.xp"),
    ("[a-z].xp", "m.xp"), ("[a-z].xp", "M.xp"),
    ("[!a-z].xp", "M.xp"), ("[!a-z].xp", "m.xp"),
    ("[^a-z].xp", "5.xp"), ("[]a].xp", "].xp"), ("[]a].xp", "a.xp"),
    ("[a-].xp", "-.xp"), ("[-a].xp", "-.xp"),
    ("[0-9][0-9]", "42"), ("[0-9][0-9]", "4x"),
    ("[[:digit:]][[:alpha:]]", "3q"), ("[[:digit:]][[:alpha:]]", "q3"),
    ("[[:upper:]]*", "Hello"), ("[[:upper:]]*", "hello"),
    ("[![:digit:]]", "x"), ("[![:digit:]]", "7"),
    (r"\*.xp", "*.xp"), (r"\*.xp", "a.xp"), (r"a\?b", "a?b"),
    (r"\[abc\]", "[abc]"), ("*.{xp,xh}", "a.xh"),
    ("*.{xp,xh}", "a.md"), ("{src,lib}.xp", "lib.xp"),
    ("{a,{b,c}}d", "cd"), ("{a,}b", "b"), ("{a,}b", "ab"),
    ("x{a,b}{1,2}y", "xb2y"), ("x{a,b}{1,2}y", "xb3y"),
    ("", ""), ("", "a"), ("main.xp", "main.xp"),
    ("*.XP", "main.xp"), ("src/*.xp", "src/main.xp"),
    ("src/*.xp", "src/deep/mod.xp"),
]

PATH_CASES = [
    ("*.xp", "main.xp"), ("*.xp", "src/main.xp"),
    ("src/*.xp", "src/main.xp"), ("src/*.xp", "src/deep/mod.xp"),
    ("src/**/*.xp", "src/main.xp"), ("src/**/*.xp", "src/deep/mod.xp"),
    ("src/**/*.xp", "main.xp"), ("**/*.xp", "main.xp"),
    ("**/*.xp", "a/b/c.xp"), ("**", "a/b/c"), ("**", ""),
    ("a/**/b", "a/b"), ("a/**/b", "a/x/y/b"), ("a/**/b", "a/x/y/c"),
    ("a/**/**/b", "a/b"), ("**/b/**", "b"), ("**/b/**", "x/b/y/z"),
    ("/src/*.xp", "/src/main.xp"), ("/src/*.xp", "src/main.xp"),
    ("src/*.xp", "/src/main.xp"), ("./src/*.xp", "src/main.xp"),
    ("src//*.xp", "src/main.xp"), ("src/*.xp/", "src/main.xp"),
    ("{src,tests}/**/*.xp", "tests/a_test.xp"),
    ("{src,tests}/**/*.xp", "docs/guide.md"),
    ("**/*.{xp,xh}", "src/deep/mod.xh"),
    ("src/?.xp", "src/a.xp"), ("src/?.xp", "src/ab.xp"),
    ("a**b/c", "axxb/c"), ("a**b/c", "a/b/c"),
    ("*", ".gitignore"), ("**", ".config/settings.toml"),
    ("../*.xp", "../main.xp"), ("src/../*.xp", "src/../main.xp"),
    ("", ""), ("", "a"), ("/", "/"), ("/", ""),
]

VALIDATE_CASES = [
    "*.xp", "src/**/*.xp", "[a-z]", "{a,{b,c}}", r"\*", "[]a]",
    "[[:alpha:]]", "[abc", "src/[", "{a,b", "a}b", "abc\\",
    "[]", "[!]", "[z-a]", "[[:word:]]", "[a-\\]", "{a,[}]",
    "[{]", "a{b}c{d", "[\\]", "{" * 70 + "a" + "}" * 70,
]

BRACE_CASES = [
    "*.{xp,xh}", "{src,lib}/{main,util}.xp", "plain.xp",
    "{a,{b,c}}d", "x{a,}y", "{a,b}{1,2}{p,q}",
]

ESCAPE_CASES = ["main.xp", "*.xp", "a?b[c]{d,e}\\f", "plain", "a,b]c"]

STATIC_CASES = [
    "src/lib/**/*.xp", "*.xp", "/a/b/*.xp", "src/main.xp",
    "src/{a,b}/*.xp", "{src,lib}/*.xp", "/{a,b}/*.xp",
    "src/*/mod.xp", r"src/\*.xp", "/", "a/b/c",
]

EXPAND_CASES = [
    "*.xp", "*.{xp,xh}", "src/*.xp", "src/**/*.xp", "**/*.xp",
    "**/*.md", "src/**", "**", "*", ".*", "src/.*", ".config/*",
    "**/*.toml", "tests/*_test.xp", "file?.txt", "file*.txt",
    "docs/", "*/", "**/", "src", "src/", "missing/*.xp",
    "nope.xp", "main.xp", "{src,tests}/**/*.xp", "src/*.{xp,xh,txt}",
    "src/deep/*", "[a-z]*.md", "[!a-z]*", "src/**/*.xh",
]

FILTER_PATHS = ["src/main.xp", "src/deep/mod.xp", "docs/guide.md",
                "main.xp", "tests/a_test.xp"]


def disp(s):
    return "'" + s.replace("\\", "\\\\").replace("\n", "\\n") + "'"


def xp_str(s):
    out = '"'
    for ch in s:
        if ch == '"':
            out += '\\"'
        elif ch == "\\":
            out += "\\\\"
        elif ch == "\n":
            out += "\\n"
        else:
            out += ch
    return out + '"'


def b(v):
    return "true" if v else "false"


def main():
    xp = []
    exp = []
    xp.append('~link "glob"')
    xp.append("")
    xp.append("// Generated by tests/gen/gen_glob_tests.py -- do not edit")
    xp.append("// by hand. Expected output: an independent Python oracle")
    xp.append("// (pattern -> regex translation, cross-checked against")
    xp.append("// fnmatch and glob where the semantics coincide).")
    xp.append("")
    xp.append("pulse esc(s: str) -> str {")
    xp.append('    return "\'" + str_replace(s, "\\\\", "\\\\\\\\") + "\'"')
    xp.append("}")
    xp.append("")
    xp.append("pulse show_name(pattern: str, name: str) {")
    xp.append('    beam f"name {esc(pattern)} {esc(name)} -> {glob_match_name(pattern, name)}"')
    xp.append("}")
    xp.append("pulse show_name_ci(pattern: str, name: str) {")
    xp.append("    atom opts = spawn GlobOptions { case_insensitive: true, include_hidden: false }")
    xp.append('    beam f"name-ci {esc(pattern)} {esc(name)} -> {glob_match_name_with(pattern, name, opts)}"')
    xp.append("}")
    xp.append("pulse show_path(pattern: str, path: str) {")
    xp.append('    beam f"path {esc(pattern)} {esc(path)} -> {glob_match_path(pattern, path)}"')
    xp.append("}")
    xp.append("pulse show_validate(pattern: str) {")
    xp.append("    probe glob_validate(pattern) {")
    xp.append('        diverge Result.Ok(_) -> { beam f"validate {esc(pattern)} -> ok" }')
    xp.append('        diverge Result.Err(e) -> { beam f"validate {esc(pattern)} -> err @{e.pos} {e.message}" }')
    xp.append("    }")
    xp.append("}")
    xp.append("pulse show_escape(s: str) {")
    xp.append('    beam f"escape {esc(s)} -> {esc(glob_escape(s))} match={glob_match_name(glob_escape(s), s)}"')
    xp.append("}")
    xp.append("pulse show_static(pattern: str) {")
    xp.append('    beam f"static {esc(pattern)} -> {esc(glob_static_prefix(pattern))} is_pattern={glob_is_pattern(pattern)}"')
    xp.append("}")
    xp.append("pulse show_braces(pattern: str) {")
    xp.append("    probe glob_expand_braces(pattern) {")
    xp.append('        diverge Result.Ok(alts) -> { atom joined = str_join(alts, ", ") beam f"braces {esc(pattern)} -> {alts.len()} [{joined}]" }')
    xp.append('        diverge Result.Err(e) -> { beam f"braces {esc(pattern)} -> err @{e.pos} {e.message}" }')
    xp.append("    }")
    xp.append("}")
    xp.append("pulse rel_all(root: str, paths: ref Vec<str>) -> Vec<str> {")
    xp.append("    shadow out: Vec<str> = spawn Vec<str> { }")
    xp.append("    shadow k = 0")
    xp.append("    while k < paths.len() {")
    xp.append('        out.push(str_replace(paths.get(k), root, "<root>"))')
    xp.append("        k += 1")
    xp.append("    }")
    xp.append("    return out")
    xp.append("}")
    xp.append("pulse show_expand(root: str, pattern: str) {")
    xp.append("    probe glob_expand_in(root, pattern) {")
    xp.append('        diverge Result.Ok(paths) -> { atom joined = str_join(rel_all(root, paths), ", ") beam f"expand {esc(pattern)} -> {paths.len()} [{joined}]" }')
    xp.append('        diverge Result.Err(e) -> { beam f"expand {esc(pattern)} -> err kind={e.kind} {e.message}" }')
    xp.append("    }")
    xp.append("}")
    xp.append("pulse show_expand_hidden(root: str, pattern: str) {")
    xp.append("    atom opts = spawn GlobOptions { case_insensitive: false, include_hidden: true }")
    xp.append("    probe glob_expand_in_with(root, pattern, opts) {")
    xp.append('        diverge Result.Ok(paths) -> { atom joined = str_join(rel_all(root, paths), ", ") beam f"expand-hidden {esc(pattern)} -> {paths.len()} [{joined}]" }')
    xp.append('        diverge Result.Err(e) -> { beam f"expand-hidden {esc(pattern)} -> err kind={e.kind} {e.message}" }')
    xp.append("    }")
    xp.append("}")
    xp.append("")
    xp.append("pulse main() -> int {")

    for pattern, name in NAME_CASES:
        cross_check_name(pattern, name)
        xp.append(f"    show_name({xp_str(pattern)}, {xp_str(name)})")
        exp.append(f"name {disp(pattern)} {disp(name)} -> {b(match_name(pattern, name))}")

    for pattern, name in [("*.XP", "main.xp"), ("[A-Z]*", "hello"),
                          ("[a-z]*", "Hello"), ("README.*", "readme.md"), ("[[:lower:]]*", "Hello")]:
        xp.append(f"    show_name_ci({xp_str(pattern)}, {xp_str(name)})")
        exp.append(f"name-ci {disp(pattern)} {disp(name)} -> {b(match_name(pattern, name, ci=True))}")

    for pattern, path in PATH_CASES:
        xp.append(f"    show_path({xp_str(pattern)}, {xp_str(path)})")
        exp.append(f"path {disp(pattern)} {disp(path)} -> {b(match_path(pattern, path))}")

    for pattern in VALIDATE_CASES:
        xp.append(f"    show_validate({xp_str(pattern)})")
        try:
            validate(pattern)
            exp.append(f"validate {disp(pattern)} -> ok")
        except GlobError as e:
            exp.append(f"validate {disp(pattern)} -> err @{e.pos} {e.message}")

    for pattern in BRACE_CASES:
        xp.append(f"    show_braces({xp_str(pattern)})")
        alts = expand_braces(pattern)
        exp.append(f"braces {disp(pattern)} -> {len(alts)} [{', '.join(alts)}]")

    # Brace cap: 2^10 = 1024 > 512.
    big = "".join("{a,b}" for _ in range(10))
    xp.append(f"    show_braces({xp_str(big)})")
    exp.append(f"braces {disp(big)} -> err @0 brace expansion exceeds 512 alternatives")
    xp.append(f"    show_name({xp_str(big)}, {xp_str('a' * 10)})")
    exp.append(f"name {disp(big)} {disp('a' * 10)} -> false")

    for s in ESCAPE_CASES:
        xp.append(f"    show_escape({xp_str(s)})")
        exp.append(f"escape {disp(s)} -> {disp(escape(s))} match={b(match_name(escape(s), s))}")

    for pattern in STATIC_CASES:
        xp.append(f"    show_static({xp_str(pattern)})")
        exp.append(f"static {disp(pattern)} -> {disp(static_prefix(pattern))} is_pattern={b(is_pattern(pattern))}")

    # Filter.
    xp.append("    shadow paths: Vec<str> = spawn Vec<str> { }")
    for p in FILTER_PATHS:
        xp.append(f"    paths.push({xp_str(p)})")
    xp.append('    atom kept = glob_filter("**/*.xp", paths)')
    xp.append('    atom kept_joined = str_join(kept, ", ")')
    xp.append('    beam f"filter **/*.xp -> [{kept_joined}]"')
    kept = [p for p in FILTER_PATHS if match_path("**/*.xp", p)]
    exp.append(f"filter **/*.xp -> [{', '.join(kept)}]")
    xp.append('    atom kept_names = glob_filter_names("*.xp", paths)')
    xp.append('    atom kept_names_joined = str_join(kept_names, ", ")')
    xp.append('    beam f"filter-names *.xp -> [{kept_names_joined}]"')
    kept = [p for p in FILTER_PATHS if match_name("*.xp", p)]
    exp.append(f"filter-names *.xp -> [{', '.join(kept)}]")

    # Filesystem expansion over a real tree under a temp root.
    xp.append("    shadow root = \"\"")
    xp.append("    probe io_make_temp_dir() {")
    xp.append("        diverge Result.Ok(d) -> { root = d }")
    xp.append('        diverge Result.Err(e) -> { beam f"tempdir err {e.message}" }')
    xp.append("    }")
    for d in sorted(DIRS):
        xp.append(f'    io_mkdir_all(root + {xp_str("/" + d)})')
    for f in FILES:
        xp.append(f'    io_write(root + {xp_str("/" + f)}, "x")')
    # Print with the root spelled "<root>": expand_in prefixes the
    # root, so strip it back off for display.
    xp.append("    shadow disp_root = root")
    for pattern in EXPAND_CASES:
        cross_check_expand(pattern)
        xp.append(f"    show_expand(disp_root, {xp_str(pattern)})")
        status, value = expand_oracle(pattern)
        assert status == "ok", pattern
        shown = [f"<root>/{p}" for p in value]
        exp.append(f"expand {disp(pattern)} -> {len(shown)} [{', '.join(shown)}]")
    for pattern in ["**/*.xp", "*", "**"]:
        xp.append(f"    show_expand_hidden(disp_root, {xp_str(pattern)})")
        status, value = expand_oracle(pattern, include_hidden=True)
        shown = [f"<root>/{p}" for p in value]
        exp.append(f"expand-hidden {disp(pattern)} -> {len(shown)} [{', '.join(shown)}]")

    # Invalid pattern expansion and empty pattern: Err kind 7.
    for pattern in ["[abc", ""]:
        xp.append(f"    show_expand(disp_root, {xp_str(pattern)})")
        if pattern == "":
            msg = "glob: empty pattern"
        else:
            msg = "glob: unterminated character class at byte 0 in pattern"
        exp.append(f"expand {disp(pattern)} -> err kind=7 {msg}")

    xp.append("    io_remove_all(root)")
    xp.append('    beam "done"')
    exp.append("done")
    xp.append("    return 0")
    xp.append("}")
    xp.append("")

    OUT_XP.write_text("\n".join(xp))
    OUT_EXP.write_text("\n".join(exp) + "\n")
    print(f"wrote {OUT_XP} ({len(xp)} lines) and {OUT_EXP} ({len(exp)} lines)")


if __name__ == "__main__":
    main()
