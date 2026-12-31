#!/usr/bin/env python3
"""Generate tests/golden/stdlib/diagnostics.{xp,expected}.

Oracle: an independent Python implementation of the module's
documented contract -- byte-offset spans, 1-based byte columns,
the stage-0 diagnostic block (compiler/xphage_sema/src/
diagnostic.cpp plain-text form) and xpcompiler's one-line form
(bootstrap/compiler/xpcompiler_errors/diagnostics.xh). Expected
line/column/caret positions are computed here from the source
bytes, never copied from the module's own output.
"""
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_XP = ROOT / "tests/golden/stdlib/diagnostics.xp"
OUT_EXP = ROOT / "tests/golden/stdlib/diagnostics.expected"


def disp(s):
    """How the generated program's esc() prints a string."""
    return "'" + s.replace("\\", "\\\\").replace("\n", "\\n").replace("\r", "\\r").replace("\t", "\\t") + "'"


def xp_str(s):
    out = '"'
    for ch in s:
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
        else:
            out += ch
    return out + '"'


# ---------------------------------------------------------------- oracle
# All positions are byte offsets into source.encode(); line/col are
# 1-based, columns count bytes.

def line_starts(b):
    starts = [0]
    for i, byte in enumerate(b):
        if byte == 10:
            starts.append(i + 1)
    return starts


def clamp(b, offset):
    return max(0, min(len(b), offset))


def pos_at(source, offset):
    b = source.encode()
    at = clamp(b, offset)
    starts = line_starts(b)
    line = 1
    for idx, start in enumerate(starts):
        if start <= at:
            line = idx + 1
    return line, at - starts[line - 1] + 1, at


def line_text(source, line):
    b = source.encode()
    starts = line_starts(b)
    if line < 1 or line > len(starts):
        return None
    start = starts[line - 1]
    end = starts[line] - 1 if line < len(starts) else len(b)
    if end > start and b[end - 1] == 13:
        end -= 1
    return b[start:end].decode()


def offset_at(source, line, col):
    b = source.encode()
    starts = line_starts(b)
    if line < 1 or line > len(starts) or col < 1:
        return None
    start = starts[line - 1]
    line_end = starts[line] - 1 if line < len(starts) else len(b)
    if start + col - 1 > line_end:
        return None
    return start + col - 1


def norm_span(lo, hi):
    lo = max(0, lo)
    return lo, max(lo, hi)


def header(code, severity, message):
    if code == "":
        return "%s: %s" % (severity, message)
    return "%s[%s]: %s" % (severity, code, message)


def underline(gutter, col, markers, marker):
    return " " * gutter + " | " + " " * max(0, col - 1) + marker * max(1, markers)


def snippet(source, lo, hi, marker):
    lo, hi = norm_span(lo, hi)
    line, col, _ = pos_at(source, lo)
    first = line_text(source, line)
    if not first:
        return ""
    last_at = hi - 1 if hi > lo else lo
    last_line, last_col, _ = pos_at(source, last_at)
    multi = last_line > line
    gutter = len(str(line))
    if multi:
        gutter = max(gutter, len(str(last_line)))
    out = " " * gutter + " |\n"
    out += str(line).rjust(gutter) + " | " + first + "\n"
    if not multi:
        out += underline(gutter, col, hi - lo, marker) + "\n"
    else:
        to_eol = len(first.encode()) - (col - 1)
        out += underline(gutter, col, max(1, to_eol), marker) + "\n"
        if last_line > line + 1:
            out += " " * gutter + " ...\n"
        out += str(last_line).rjust(gutter) + " | " + (line_text(source, last_line) or "") + "\n"
        out += underline(gutter, 1, last_col, marker) + "\n"
    out += " " * gutter + " |\n"
    return out


def fmt(source, file, code, severity, message, lo, hi,
        secondary=None, secondary_label="", suggestion="", help_text=""):
    line, col, _ = pos_at(source, lo)
    name = file or "<unknown>"
    out = header(code, severity, message) + "\n"
    out += "  --> %s:%d:%d\n" % (name, line, col)
    out += snippet(source, lo, hi, "^")
    if secondary is not None:
        sline, scol, _ = pos_at(source, secondary[0])
        out += "  --> %s:%d:%d" % (name, sline, scol)
        if secondary_label:
            out += " (%s)" % secondary_label
        out += "\n"
        out += snippet(source, secondary[0], secondary[1], "-")
    if suggestion:
        out += "  = suggestion: replace with `%s`\n" % suggestion
    if help_text:
        out += "  = help: %s\n" % help_text
    return out


def fmt_oneline(source, file, code, severity, message, lo, hi):
    line, col, _ = pos_at(source, lo)
    return "%s:%d:%d: %s" % (file or "<unknown>", line, col,
                             header(code, severity, message))


def caret_line(source, lo, hi):
    lo, hi = norm_span(lo, hi)
    line, col, _ = pos_at(source, lo)
    gutter = len(str(line))
    last_at = hi - 1 if hi > lo else lo
    last_line, _, _ = pos_at(source, last_at)
    if last_line > line:
        markers = len((line_text(source, line) or "").encode()) - (col - 1)
    else:
        markers = hi - lo
    return underline(gutter, col, markers, "^")


# ---------------------------------------------------------------- cases

SRC = "pulse main() -> int {\n    atom x = undefined_thing\n    return 0\n}\n"
# byte offset of `undefined_thing`: line 1 is 22 bytes with \n,
# then 13 bytes of "    atom x = " -> 35, column 14, length 15.
assert SRC.encode().index(b"undefined_thing") == 35

POS_CASES = [
    ("", 0), ("", 5), ("", -3),
    ("abc", 0), ("abc", 2), ("abc", 3), ("abc", 99), ("abc", -1),
    ("a\nbc\ndef", 0), ("a\nbc\ndef", 1), ("a\nbc\ndef", 2),
    ("a\nbc\ndef", 4), ("a\nbc\ndef", 5), ("a\nbc\ndef", 8),
    ("a\n", 2), ("\n", 0), ("\n", 1), ("\n\n\n", 2),
    ("ab\r\ncd\r\n", 2), ("ab\r\ncd\r\n", 4), ("ab\r\ncd\r\n", 6),
    ("café x", 3), ("café x", 5), ("café x", 6),
    ("x\U0001f600y", 1), ("x\U0001f600y", 5), ("x\U0001f600y", 6),
    ("\tx", 1), (SRC, 35), (SRC, 50), (SRC, len(SRC.encode())),
]

LINE_TEXT_CASES = [
    ("", 1), ("", 2), ("abc", 1), ("abc", 0), ("abc", -1),
    ("a\n\nc\n", 1), ("a\n\nc\n", 2), ("a\n\nc\n", 3), ("a\n\nc\n", 4),
    ("a\n\nc\n", 5), ("ab\r\ncd", 1), ("ab\r\ncd", 2),
    ("a\rb", 1), ("café\nx", 1),
]

OFFSET_CASES = [
    ("abc", 1, 1), ("abc", 1, 3), ("abc", 1, 4), ("abc", 1, 5),
    ("abc", 2, 1), ("abc", 0, 1), ("abc", 1, 0), ("abc", -1, 1),
    ("a\nbc\n", 2, 3), ("a\nbc\n", 2, 4), ("a\nbc\n", 3, 1),
    ("a\nbc\n", 3, 2), ("", 1, 1), ("", 1, 2),
    ("ab\r\ncd", 1, 3), ("ab\r\ncd", 1, 4), ("ab\r\ncd", 1, 5),
    ("ab\r\ncd", 2, 1),
]

SPAN_CASES = [  # lo, hi, probe offset
    (2, 5, 2), (2, 5, 4), (2, 5, 5), (2, 5, 1),
    (3, 3, 3), (3, 3, 4), (5, 2, 5), (-4, 2, 0), (0, 0, 0),
]

MERGE_CASES = [(2, 5, 4, 9), (4, 9, 2, 5), (0, 0, 3, 3), (7, 7, 7, 7)]

SLICE_CASES = [
    ("hello world", 0, 5), ("hello world", 6, 99),
    ("hello", -2, 3), ("hello", 3, 2), ("café", 3, 5), ("", 0, 0),
]

# (label, xp expression building the Diagnostic, oracle fmt kwargs)
def diag_expr(code, severity_pulse, message, lo, hi, extra=""):
    base = 'diagnostic_new(%s, Severity.%s, %s, source_span(%d, %d))' % (
        xp_str(code), severity_pulse, xp_str(message), lo, hi)
    return base + extra


FORMAT_CASES = [
    # stage-0's own example shape: error + code + help
    ("stage0-example", SRC, "main.xp",
     'diagnostic_with_help(diagnostic_error("XP2001", "cannot find value `undefined_thing` in this scope", 35, 50), "did you mean `defined_thing`?")',
     dict(code="XP2001", severity="error",
          message="cannot find value `undefined_thing` in this scope",
          lo=35, hi=50, help_text="did you mean `defined_thing`?")),
    ("warning-no-code", SRC, "main.xp",
     diag_expr("", "Warning", "unused binding `x`", 26, 27),
     dict(code="", severity="warning", message="unused binding `x`", lo=26, hi=27)),
    ("note-empty-file", "abc\ndef\n", "",
     diag_expr("XP7001", "Note", "see here", 4, 7),
     dict(code="XP7001", severity="note", message="see here", lo=4, hi=7)),
    ("help-severity-point", "abc", "a.xp",
     diag_expr("", "Help", "try this", 1, 1),
     dict(code="", severity="help", message="try this", lo=1, hi=1)),
    ("empty-source", "", "empty.xp",
     diag_expr("XP1000", "Error", "expected expression", 0, 0),
     dict(code="XP1000", severity="error", message="expected expression", lo=0, hi=0)),
    ("empty-line", "a\n\nc\n", "a.xp",
     diag_expr("XP1000", "Error", "blank", 2, 2),
     dict(code="XP1000", severity="error", message="blank", lo=2, hi=2)),
    ("suggestion-and-help", SRC, "main.xp",
     'diagnostic_with_help(diagnostic_with_suggestion(diagnostic_error("XP2001", "cannot find value `undefined_thing` in this scope", 35, 50), "defined_thing"), "a similar name exists")',
     dict(code="XP2001", severity="error",
          message="cannot find value `undefined_thing` in this scope",
          lo=35, hi=50, suggestion="defined_thing",
          help_text="a similar name exists")),
    ("secondary-labelled", "atom x = 1\natom x = 2\n", "dup.xp",
     'diagnostic_with_secondary(diagnostic_error("XP2010", "duplicate definition of `x`", 16, 17), source_span(5, 6), "first defined here")',
     dict(code="XP2010", severity="error",
          message="duplicate definition of `x`", lo=16, hi=17,
          secondary=(5, 6), secondary_label="first defined here")),
    ("secondary-unlabelled", "atom x = 1\natom x = 2\n", "dup.xp",
     'diagnostic_with_secondary(diagnostic_error("XP2010", "duplicate definition of `x`", 16, 17), source_span(5, 6), "")',
     dict(code="XP2010", severity="error",
          message="duplicate definition of `x`", lo=16, hi=17,
          secondary=(5, 6))),
    ("multiline-adjacent", "pulse f() -> int {\n    return 2\n}\n", "f.xp",
     diag_expr("XP3005", "Error", "return type mismatch", 0, 34),
     dict(code="XP3005", severity="error", message="return type mismatch", lo=0, hi=34)),
    ("multiline-skipped", "one\ntwo\nthree\nfour\nfive\n", "n.xp",
     diag_expr("XP9000", "Error", "whole span", 1, 22),
     dict(code="XP9000", severity="error", message="whole span", lo=1, hi=22)),
    ("ends-at-line-start", "abc\ndef\n", "a.xp",
     diag_expr("XP1000", "Error", "first line only", 0, 4),
     dict(code="XP1000", severity="error", message="first line only", lo=0, hi=4)),
    ("past-eof", "abc", "a.xp",
     diag_expr("XP1000", "Error", "beyond", 2, 99),
     dict(code="XP1000", severity="error", message="beyond", lo=2, hi=99)),
    ("crlf", "ab\r\ncd\r\n", "c.xp",
     diag_expr("XP2001", "Error", "here", 4, 6),
     dict(code="XP2001", severity="error", message="here", lo=4, hi=6)),
    ("tab-before-span", "\tatom x\n", "t.xp",
     diag_expr("XP2001", "Error", "tabbed", 6, 7),
     dict(code="XP2001", severity="error", message="tabbed", lo=6, hi=7)),
    ("unicode-span", "café x\n", "u.xp",
     diag_expr("XP2001", "Error", "accented", 3, 5),
     dict(code="XP2001", severity="error", message="accented", lo=3, hi=5)),
]

# gutter width: span on line 12, and a multi-line span 9 -> 12
MANY = "".join("line%d\n" % i for i in range(1, 13))
FORMAT_CASES.append(
    ("gutter-two-digit", MANY, "many.xp",
     diag_expr("XP2001", "Error", "deep", MANY.encode().index(b"line12"), MANY.encode().index(b"line12") + 6),
     dict(code="XP2001", severity="error", message="deep",
          lo=MANY.encode().index(b"line12"), hi=MANY.encode().index(b"line12") + 6)))
FORMAT_CASES.append(
    ("gutter-multiline-pad", MANY, "many.xp",
     diag_expr("XP9000", "Error", "wide", MANY.encode().index(b"line9") + 2, MANY.encode().index(b"line12") + 3),
     dict(code="XP9000", severity="error", message="wide",
          lo=MANY.encode().index(b"line9") + 2, hi=MANY.encode().index(b"line12") + 3)))

ONELINE_CASES = [
    (SRC, "main.xp", "XP2001", "Error", "error",
     "cannot find value `undefined_thing` in this scope", 35, 50),
    ("abc\ndef\n", "a.xp", "XP4001", "Warning", "warning", "unused binding", 4, 7),
    ("abc", "", "", "Note", "note", "plain", 0, 1),
]

CARET_CASES = [
    (SRC, 35, 50), ("abc", 1, 1), ("one\ntwo\nthree\n", 2, 9),
    ("café x", 3, 5), (MANY, MANY.encode().index(b"line12") + 1,
     MANY.encode().index(b"line12") + 4),
]


def main():
    body = []
    lines = []

    for source, offset in POS_CASES:
        line, col, at = pos_at(source, offset)
        lines.append("pos %s @%d -> %d:%d@%d lines=%d text_at=%s" % (
            disp(source), offset, line, col, at,
            len(line_starts(source.encode())),
            disp(line_text(source, line) or "")))
        body.append("    show_pos(%s, %d)" % (xp_str(source), offset))

    for source, line in LINE_TEXT_CASES:
        text = line_text(source, line)
        lines.append("line_text %s %d -> %s" % (
            disp(source), line, "<none>" if text is None else disp(text)))
        body.append("    show_line_text(%s, %d)" % (xp_str(source), line))

    for source, line, col in OFFSET_CASES:
        off = offset_at(source, line, col)
        lines.append("offset %s %d:%d -> %s" % (
            disp(source), line, col, "<none>" if off is None else off))
        body.append("    show_offset(%s, %d, %d)" % (xp_str(source), line, col))

    for lo, hi, probe in SPAN_CASES:
        nlo, nhi = norm_span(lo, hi)
        contains = (probe == nlo) if nhi <= nlo else (nlo <= probe < nhi)
        lines.append("span %d..%d -> %d..%d len=%d empty=%s contains %d=%s" % (
            lo, hi, nlo, nhi, nhi - nlo, str(nhi <= nlo).lower(),
            probe, str(contains).lower()))
        body.append("    show_span(%d, %d, %d)" % (lo, hi, probe))

    for alo, ahi, blo, bhi in MERGE_CASES:
        a = norm_span(alo, ahi)
        b = norm_span(blo, bhi)
        merged = norm_span(min(a[0], b[0]), max(a[1], b[1]))
        lines.append("merge %d..%d %d..%d -> %d..%d" % (
            alo, ahi, blo, bhi, merged[0], merged[1]))
        body.append("    show_merge(%d, %d, %d, %d)" % (alo, ahi, blo, bhi))

    for source, lo, hi in SLICE_CASES:
        b = source.encode()
        clo, chi = clamp(b, lo), clamp(b, hi)
        if chi < clo:
            chi = clo
        lines.append("slice %s %d..%d -> %s" % (
            disp(source), lo, hi, disp(b[clo:chi].decode())))
        body.append("    show_slice(%s, %d, %d)" % (xp_str(source), lo, hi))

    # severity names + constructors + immutability of with_*
    lines.append("severity error warning note help")
    body.append('    beam f"severity {severity_name(Severity.Error)} {severity_name(Severity.Warning)} {severity_name(Severity.Note)} {severity_name(Severity.Help)}"')
    lines.append("ctor warn is_error=false code=XP4001")
    body.append('    atom w = diagnostic_warning("XP4001", "unused", 0, 1)')
    body.append('    beam f"ctor warn is_error={diagnostic_is_error(w)} code={w.code}"')
    lines.append("with_help original help=[] copy help=[hint]")
    body.append('    atom d0 = diagnostic_error("XP2001", "boom", 0, 1)')
    body.append('    atom d1 = diagnostic_with_help(d0, "hint")')
    body.append('    beam f"with_help original help=[{d0.help}] copy help=[{d1.help}]"')

    for label, source, file, expr, kwargs in FORMAT_CASES:
        lines.append("== format %s" % label)
        # beam adds one newline after the block's own final newline
        lines.extend(fmt(source, file, **kwargs).split("\n"))
        body.append('    beam "== format %s"' % label)
        body.append("    beam diagnostic_format(%s, %s, %s)" % (
            xp_str(source), xp_str(file), expr))

    for source, file, code, sev_pulse, sev_name, message, lo, hi in ONELINE_CASES:
        lines.append("oneline " + fmt_oneline(source, file, code, sev_name, message, lo, hi))
        body.append("    show_oneline(%s, %s, %s)" % (
            xp_str(source), xp_str(file),
            diag_expr(code, sev_pulse, message, lo, hi)))

    for source, lo, hi in CARET_CASES:
        lines.append("caret [%s]" % caret_line(source, lo, hi))
        body.append("    show_caret(%s, %d, %d)" % (xp_str(source), lo, hi))

    # emit / count / format_all over a Vec<Diagnostic>
    batch_src = "atom a = 1\natom b = nope\n"
    batch = [
        dict(code="XP4001", severity="warning", message="unused binding `a`", lo=5, hi=6),
        dict(code="XP2001", severity="error", message="cannot find value `nope`", lo=20, hi=24),
        dict(code="XP2001", severity="error", message="cannot find value `nope` again", lo=20, hi=24),
    ]
    lines.append("emit 1 2 3 errors=2 has_errors=true")
    lines.append("== format_all")
    for kwargs in batch:
        lines.extend(fmt(batch_src, "batch.xp", **kwargs).split("\n")[:-1])
    lines.append("")  # beam newline after the blocks' own final newline
    lines.append("== done")
    body.append("    shadow diags: Vec<Diagnostic> = spawn Vec<Diagnostic> { }")
    body.append('    atom n1 = diagnostic_emit(diags, "XP4001", Severity.Warning, "unused binding `a`", 5, 6)')
    body.append('    atom n2 = diagnostic_emit(diags, "XP2001", Severity.Error, "cannot find value `nope`", 20, 24)')
    body.append('    atom n3 = diagnostic_emit(diags, "XP2001", Severity.Error, "cannot find value `nope` again", 20, 24)')
    body.append('    beam f"emit {n1} {n2} {n3} errors={diagnostic_count_errors(diags)} has_errors={diagnostic_has_errors(diags)}"')
    body.append('    beam "== format_all"')
    body.append("    beam diagnostic_format_all(%s, \"batch.xp\", diags)" % xp_str(batch_src))
    body.append('    beam "== done"')

    # SourceMap agrees with the free functions / oracle on a sweep
    sweep_src = "one\ntwo three\n\nfour\r\nfive"
    sweep_offsets = list(range(-2, len(sweep_src.encode()) + 3))
    for offset in sweep_offsets:
        line, col, at = pos_at(sweep_src, offset)
        lines.append("map pos @%d -> %d:%d@%d" % (offset, line, col, at))
    lines.append("map lines=%d" % len(line_starts(sweep_src.encode())))
    body.append("    show_map_sweep(%s)" % xp_str(sweep_src))

    program = '''~link "diagnostics"

// Generated by tests/gen/gen_diagnostics_tests.py -- do not edit
// by hand. Expected output: an independent Python oracle for the
// documented byte-span / stage-0-block / xpcompiler-one-line
// contract (line, column and caret positions computed from the
// source bytes in the generator).

pulse esc(s: str) -> str {
    shadow out = str_replace(s, "\\\\", "\\\\\\\\")
    out = str_replace(out, "\\n", "\\\\n")
    out = str_replace(out, "\\r", "\\\\r")
    out = str_replace(out, "\\t", "\\\\t")
    return "'" + out + "'"
}

pulse show_pos(source: str, offset: int) {
    atom pos = source_pos_at(source, offset)
    beam f"pos {esc(source)} @{offset} -> {pos.line}:{pos.col}@{pos.offset} lines={source_line_count(source)} text_at={esc(source_line_text_at(source, offset))}"
}

pulse show_line_text(source: str, line: int) {
    atom text = source_line_text(source, line)
    probe text {
        diverge Option.Some(t) -> { beam f"line_text {esc(source)} {line} -> {esc(t)}" }
        diverge Option.None -> { beam f"line_text {esc(source)} {line} -> <none>" }
    }
}

pulse show_offset(source: str, line: int, col: int) {
    atom off = source_offset_at(source, line, col)
    probe off {
        diverge Option.Some(v) -> { beam f"offset {esc(source)} {line}:{col} -> {v}" }
        diverge Option.None -> { beam f"offset {esc(source)} {line}:{col} -> <none>" }
    }
}

pulse show_span(lo: int, hi: int, probe_at: int) {
    atom span = source_span(lo, hi)
    beam f"span {lo}..{hi} -> {span.lo}..{span.hi} len={source_span_len(span)} empty={source_span_is_empty(span)} contains {probe_at}={source_span_contains(span, probe_at)}"
}

pulse show_merge(alo: int, ahi: int, blo: int, bhi: int) {
    atom merged = source_span_merge(source_span(alo, ahi), source_span(blo, bhi))
    beam f"merge {alo}..{ahi} {blo}..{bhi} -> {merged.lo}..{merged.hi}"
}

pulse show_slice(source: str, lo: int, hi: int) {
    beam f"slice {esc(source)} {lo}..{hi} -> {esc(source_slice_span(source, source_span(lo, hi)))}"
}

pulse show_oneline(source: str, file: str, d: Diagnostic) {
    beam f"oneline {diagnostic_format_oneline(source, file, d)}"
}

pulse show_caret(source: str, lo: int, hi: int) {
    beam f"caret [{diagnostic_caret_line(source, source_span(lo, hi))}]"
}

pulse show_map_sweep(source: str) {
    atom map = source_map_new(source)
    shadow offset = -2
    while offset < source.len() + 3 {
        atom pos = source_map_pos(map, offset)
        beam f"map pos @{offset} -> {pos.line}:{pos.col}@{pos.offset}"
        offset += 1
    }
    beam f"map lines={source_map_line_count(map)}"
}

pulse main() -> int {
''' + "\n".join(body) + '''
    return 0
}
'''
    OUT_XP.write_text(program)
    OUT_EXP.write_text("\n".join(lines) + "\n")
    print("wrote", OUT_XP, "and", OUT_EXP)


if __name__ == "__main__":
    main()
