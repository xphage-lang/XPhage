#!/usr/bin/env python3
"""Behavioural refinement check: real C++ parser vs Lean model.

The lexer check (check_lex_behaviour.py) pins token streams.
This check goes one stage further, to parse trees: it compiles
a small driver around the real lexer+parser
(parse_driver.cpp), runs it over a pinned corpus, and compares
the AST preorder — depth, node kind, value — plus the parse
error count, with the expected shape.  The same corpus and
expected shapes are pinned in the Lean model as
parseCorpusSources / parseCorpusExpected in
tests/formal/lean/XPhageCore.lean (the "parser behavioural
refinement" section), so the C++ parser and the modelled
expectation agree on every corpus input, node for node.

Corpus choice is where Pratt precedence bites: `1 + 2 * 3`
must group as 1 + (2 * 3), `1 + 2 == 3` as (1 + 2) == 3, the
pipeline operator, if/else and while shapes, enum variants,
postfix call/index/member/propagate chains.

Honest scope: a corpus differential, not a proof over all
inputs.  Spans, error recovery, generics, forge/nexus/impl
and the analyser are not checked here.

Usage: python3 tests/formal/check_parse_behaviour.py [repo-root]
Exit: 0 when every corpus shape agrees, 1 on any mismatch.
"""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

# (source, [(depth, kind, value), ...]) — pinned identically
# in the Lean model.  Keep the two in sync.
CORPUS = [('pulse main() -> int { shadow x = 1 + 2 * 3; beam x; }', [(0, 'PulseDecl', 'main'), (1, 'Block', ''), (2, 'ShadowDecl', 'x'), (3, 'BinaryOp', '+'), (4, 'IntLit', '1'), (4, 'BinaryOp', '*'), (5, 'IntLit', '2'), (5, 'IntLit', '3'), (2, 'BeamStmt', ''), (3, 'Identifier', 'x'), (999, 'errors', '0')]), ('pulse f(a: int) -> int { if a > 0 { return a; } else { return 0 - a; } }', [(0, 'PulseDecl', 'f'), (1, 'FieldDecl', 'a'), (1, 'Block', ''), (2, 'IfStmt', ''), (3, 'BinaryOp', '>'), (4, 'Identifier', 'a'), (4, 'IntLit', '0'), (3, 'Block', ''), (4, 'ReturnStmt', ''), (5, 'Identifier', 'a'), (3, 'ElseStmt', ''), (4, 'Block', ''), (5, 'ReturnStmt', ''), (6, 'BinaryOp', '-'), (7, 'IntLit', '0'), (7, 'Identifier', 'a'), (999, 'errors', '0')]), ('pulse main() -> int { shadow y = 1 |> inc; beam y; }', [(0, 'PulseDecl', 'main'), (1, 'Block', ''), (2, 'ShadowDecl', 'y'), (3, 'PipelineExpr', '|>'), (4, 'IntLit', '1'), (4, 'Identifier', 'inc'), (2, 'BeamStmt', ''), (3, 'Identifier', 'y'), (999, 'errors', '0')]), ('enum Color { Red Green Blue } pulse main() -> int { beam 0; }', [(0, 'EnumDecl', 'Color'), (1, 'EnumVariant', 'Red'), (1, 'EnumVariant', 'Green'), (1, 'EnumVariant', 'Blue'), (0, 'PulseDecl', 'main'), (1, 'Block', ''), (2, 'BeamStmt', ''), (3, 'IntLit', '0'), (999, 'errors', '0')]), ('pulse main() -> int { shadow i = 0; while i < 3 { i = i + 1; } beam i; }', [(0, 'PulseDecl', 'main'), (1, 'Block', ''), (2, 'ShadowDecl', 'i'), (3, 'IntLit', '0'), (2, 'WhileStmt', ''), (3, 'BinaryOp', '<'), (4, 'Identifier', 'i'), (4, 'IntLit', '3'), (3, 'Block', ''), (4, 'ExprStmt', ''), (5, 'AssignExpr', '='), (6, 'Identifier', 'i'), (6, 'BinaryOp', '+'), (7, 'Identifier', 'i'), (7, 'IntLit', '1'), (2, 'BeamStmt', ''), (3, 'Identifier', 'i'), (999, 'errors', '0')]), ('pulse main() -> int { beam 1 + 2 == 3; }', [(0, 'PulseDecl', 'main'), (1, 'Block', ''), (2, 'BeamStmt', ''), (3, 'BinaryOp', '=='), (4, 'BinaryOp', '+'), (5, 'IntLit', '1'), (5, 'IntLit', '2'), (4, 'IntLit', '3'), (999, 'errors', '0')]), ('pulse main() -> int { shadow y = f(x)[0].field; beam y; }', [(0, 'PulseDecl', 'main'), (1, 'Block', ''), (2, 'ShadowDecl', 'y'), (3, 'MemberExpr', 'field'), (4, 'IndexExpr', ''), (5, 'CallExpr', ''), (6, 'Identifier', 'f'), (6, 'Identifier', 'x'), (5, 'IntLit', '0'), (2, 'BeamStmt', ''), (3, 'Identifier', 'y'), (999, 'errors', '0')]), ('pulse main() -> int { shadow y = g(x)?; beam y; }', [(0, 'PulseDecl', 'main'), (1, 'Block', ''), (2, 'ShadowDecl', 'y'), (3, 'PropagateExpr', '?'), (4, 'CallExpr', ''), (5, 'Identifier', 'g'), (5, 'Identifier', 'x'), (2, 'BeamStmt', ''), (3, 'Identifier', 'y'), (999, 'errors', '0')])]


def main() -> int:
    cxx = os.environ.get("CXX", "c++")
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "parse_driver"
        build = subprocess.run(
            [
                cxx, "-std=c++17",
                f"-I{ROOT / 'include'}",
                f"-I{ROOT / 'compiler/xphage_lexer/include'}",
                f"-I{ROOT / 'compiler/xphage_parse/include'}",
                str(ROOT / "tests/formal/parse_driver.cpp"),
                str(ROOT / "compiler/xphage_lexer/src/lexer.cpp"),
                str(ROOT / "compiler/xphage_parse/src/parser.cpp"),
                "-o", str(driver),
            ],
            capture_output=True, text=True,
        )
        if build.returncode != 0:
            print("FAIL parse driver build")
            print(build.stderr[-2000:])
            return 1
        failures = 0
        for source, expected in CORPUS:
            run = subprocess.run(
                [str(driver)], input=source,
                capture_output=True, text=True,
            )
            got = []
            for line in run.stdout.splitlines():
                parts = line.split("\t")
                if parts[0] == "errors":
                    got.append((999, "errors", parts[1]))
                else:
                    got.append((int(parts[0]), parts[1],
                                parts[2] if len(parts) > 2 else ""))
            if got == expected:
                print(f"ok   parse corpus {source[:40]!r}")
            else:
                failures += 1
                print(f"FAIL parse corpus {source[:40]!r}")
                print(f"  expected {expected}")
                print(f"  got      {got}")
        if failures:
            print(f"\nPARSE BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\nparse behaviour check: C++ parser agrees with the "
            f"modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
