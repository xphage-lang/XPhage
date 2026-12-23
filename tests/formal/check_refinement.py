#!/usr/bin/env python3
"""Refinement check: modelled front-end tables vs the real C++.

The Lean formal core (tests/formal/lean/XPhageCore.lean) models a
fragment of the real lexer/parser/analyser shape.  This script is
the mechanical half of that refinement claim: it extracts the
tables from both sides and fails loudly on any disagreement.

Checked, table by table:
  * keyword table: C++ KEYWORDS (lexer.cpp) vs Lean frontKeywords,
    exact words in exact source order;
  * operator spellings: every spelling the C++ lexer emits via
    make(...) (plus TILDE) vs Lean frontOpSpellings, as sets;
  * type suffixes: C++ kSuffixes (lexer.cpp) vs Lean
    frontSuffixes, exact order (longest-match order matters);
  * precedence: C++ Prec enum values (parser.hpp) composed with
    token_prec (parser.cpp) and the lexer's token spellings, vs
    Lean frontPrec for every operator spelling (spellings with no
    token_prec case must model as 0, Prec::None);
  * right associativity: C++ is_right_assoc token set vs Lean
    frontAssignOps, as sets of spellings;
  * diagnostic codes: the Lean frontDiagCodes table must equal
    the C++ diagnostic registry (diagnostic.cpp) exactly, same
    codes in same registry order; every other XP code the model
    names must also exist in the registry.

What this does NOT check: tokenisation/parsing behaviour beyond
these tables, positions, error recovery, semantic analysis, or
that the C++ code paths using the tables are correct.  It is a
table-refinement check, not a verified compiler.

Usage: python3 tests/formal/check_refinement.py [repo-root]
Exit: 0 when every table agrees, 1 on any mismatch.
"""

import re
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

failures = []


def check(name, ok, detail=""):
    print(f"{'ok  ' if ok else 'FAIL'} {name}" + (f" — {detail}" if detail else ""))
    if not ok:
        failures.append(name)


def read(rel):
    return (ROOT / rel).read_text()


lexer_cpp = read("compiler/xphage_lexer/src/lexer.cpp")
parser_cpp = read("compiler/xphage_parse/src/parser.cpp")
parser_hpp = read("compiler/xphage_parse/include/parser.hpp")
diagnostic_cpp = read("compiler/xphage_sema/src/diagnostic.cpp")
lean = read("tests/formal/lean/XPhageCore.lean")


def lean_list(defname):
    m = re.search(rf"def {defname}\b.*?:=\s*\[", lean, re.S)
    if not m:
        raise SystemExit(f"Lean definition {defname} not found")
    # Bracket-match from the opening [, respecting string literals
    # (a spelling may itself be "]" or "[").
    depth, in_str, i = 0, False, m.end() - 1
    while i < len(lean):
        c = lean[i]
        if in_str:
            if c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
            if depth == 0:
                return re.findall(r'"([^"]*)"', lean[m.end():i])
        i += 1
    raise SystemExit(f"Lean definition {defname}: unterminated list")


# ── Keywords ──────────────────────────────────────────────────────
kw_block = lexer_cpp.split("KEYWORDS = {", 1)[1].split("};", 1)[0]
cpp_keywords = [w for w, _ in re.findall(r'\{"([^"]+)",\s*([A-Z_]+)\}', kw_block)]
lean_keywords = lean_list("frontKeywords")
check(
    "keyword table (exact order)",
    cpp_keywords == lean_keywords,
    f"C++ {len(cpp_keywords)} words, Lean {len(lean_keywords)} words"
    + ("" if cpp_keywords == lean_keywords else
       f"; only C++: {sorted(set(cpp_keywords) - set(lean_keywords))}, "
       f"only Lean: {sorted(set(lean_keywords) - set(cpp_keywords))}"),
)

# ── Operator spellings ────────────────────────────────────────────
# Every make(TYPE, "spelling") in the lexer, plus the TILDE token.
spelling_of = {}
for tok, spelling in re.findall(r'make\(([A-Z_]+),\s*"([^"]*)"\)', lexer_cpp):
    spelling_of.setdefault(tok, spelling)
cpp_spellings = set(spelling_of.values())
lean_spellings = lean_list("frontOpSpellings")
check(
    "operator spellings (as sets)",
    cpp_spellings == set(lean_spellings),
    f"C++ {len(cpp_spellings)}, Lean {len(lean_spellings)}"
    + ("" if cpp_spellings == set(lean_spellings) else
       f"; only C++: {sorted(cpp_spellings - set(lean_spellings))}, "
       f"only Lean: {sorted(set(lean_spellings) - cpp_spellings)}"),
)
check(
    "operator spellings (no duplicates in Lean)",
    len(lean_spellings) == len(set(lean_spellings)),
)

# ── Type suffixes ─────────────────────────────────────────────────
sfx_block = lexer_cpp.split("kSuffixes[] = {", 1)[1].split("}", 1)[0]
cpp_suffixes = re.findall(r'"([^"]+)"', sfx_block)
lean_suffixes = lean_list("frontSuffixes")
check(
    "type suffix table (exact order)",
    cpp_suffixes == lean_suffixes,
    f"C++ {cpp_suffixes}, Lean {lean_suffixes}",
)

# ── Precedence ────────────────────────────────────────────────────
prec_block = parser_hpp.split("enum class Prec {", 1)[1].split("};", 1)[0]
prec_names = []
for line in prec_block.splitlines():
    line = line.split("//")[0].strip().rstrip(",")
    if not line:
        continue
    name = line.split("=")[0].strip()
    prec_names.append(name)
prec_value = {name: i for i, name in enumerate(prec_names)}

token_prec = {}
tp_block = parser_cpp.split("Prec Parser::token_prec", 1)[1].split("\n}", 1)[0]
for cases, prec in re.findall(
        r"((?:case [A-Z_]+:\s*)+)return Prec::([A-Za-z]+);", tp_block):
    for tok in re.findall(r"case ([A-Z_]+):", cases):
        token_prec[tok] = prec_value[prec]

# Lean frontPrec: match arms of string literals => value.
fp_block = lean.split("def frontPrec", 1)[1].split("\n\n", 1)[0]
lean_prec = {}
for arms, value in re.findall(r"\| ((?:\"[^\"]*\" \| )*\".*?\") => (\d+)", fp_block, re.S):
    for op in re.findall(r'"([^"]*)"', arms):
        lean_prec[op] = int(value)

prec_mismatches = []
for tok, spelling in sorted(spelling_of.items()):
    expected = token_prec.get(tok, prec_value["None"])
    modelled = lean_prec.get(spelling, 0)
    if expected != modelled:
        prec_mismatches.append(
            f"{spelling!r} ({tok}): C++ Prec {expected}, Lean {modelled}")
check(
    "precedence for every operator spelling",
    not prec_mismatches,
    f"{len(spelling_of)} spellings via Prec enum {prec_names}"
    + ("" if not prec_mismatches else "; " + "; ".join(prec_mismatches)),
)

# ── Right associativity ───────────────────────────────────────────
ra_block = parser_cpp.split("bool Parser::is_right_assoc", 1)[1].split("\n}", 1)[0]
cpp_right_assoc = {spelling_of[t] for t in re.findall(r"t == ([A-Z_]+)", ra_block)
                   if t in spelling_of}
lean_assign_ops = lean_list("frontAssignOps")
check(
    "right-associative operators (as sets)",
    cpp_right_assoc == set(lean_assign_ops),
    f"C++ {sorted(cpp_right_assoc)}, Lean {sorted(lean_assign_ops)}",
)

# ── Diagnostic codes ──────────────────────────────────────────────
registry_order = re.findall(r'\{"(XP\d{4})",', diagnostic_cpp)
registry = set(registry_order)
lean_diag_codes = lean_list("frontDiagCodes")
check(
    "diagnostic registry (exact order)",
    registry_order == lean_diag_codes,
    f"C++ {len(registry_order)} codes, Lean {len(lean_diag_codes)} codes"
    + ("" if registry_order == lean_diag_codes else
       f"; only C++: {sorted(registry - set(lean_diag_codes))}, "
       f"only Lean: {sorted(set(lean_diag_codes) - registry)}"),
)
modelled = set(re.findall(r"\b(XP\d{4})\b", lean))
missing = sorted(modelled - registry)
check(
    "modelled diagnostic codes exist in C++ registry",
    not missing,
    f"Lean names {len(modelled)} codes, registry has {len(registry)}"
    + ("" if not missing else f"; missing from registry: {missing}"),
)
print(f"info diagnostic coverage: model pins {len(lean_diag_codes)} of "
      f"{len(registry)} registered codes "
      f"({len(registry - set(lean_diag_codes))} unmodelled)")

if failures:
    print(f"\nREFINEMENT CHECK FAILED: {failures}")
    sys.exit(1)
print("\nrefinement check: all modelled tables agree with the C++ tables")
