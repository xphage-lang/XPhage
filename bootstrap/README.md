# xpcompiler — the XPhage bootstrap compiler

`xpcompiler` is XPhage's self-hosted compiler, written in XPhage
itself. It lives in its own `bootstrap/` folder, separate from the
current C++ compiler, and follows the structure of `rustc`:
small single-purpose compiler modules under `compiler/`, a thin
driver binary, and staged bootstrapping.

## Layout (rustc analogue)

| xpcompiler module | rustc analogue | Responsibility |
| --- | --- | --- |
| `compiler/xpcompiler_span/` | `rustc_span` | Source spans, line/column |
| `compiler/xpcompiler_errors/` | `rustc_errors` | Diagnostics as data |
| `compiler/xpcompiler_lexer/` | `rustc_lexer` | Tokens, hand-written scanner |
| `compiler/xpcompiler_ast/` | `rustc_ast` | Arena AST |
| `compiler/xpcompiler_parse/` | `rustc_parse` | Recursive-descent parser |
| `compiler/xpcompiler_resolve/` | `rustc_resolve` | Name resolution, scopes |
| `compiler/xpcompiler_session/` | `rustc_session` | Compilation configuration |
| `compiler/xpcompiler_driver/` | `rustc_driver` | `xpcompiler` binary entry point |
| `tests/` | `tests/` | Front-end tests |

Planned modules, added only when each phase really works (no
placeholder modules): `xpcompiler_hir` + `xpcompiler_ast_lowering`,
`xpcompiler_typeck`, `xpcompiler_ownership` (the borrow-checker
analogue), `xpcompiler_mir` + transforms, `xpcompiler_metadata`,
and code generation (`xpcompiler_codegen_llvm`, Lysogen).

## Bootstrap stages (like rustc)

- **Stage 0** — the current released XPhage compiler (C++). It
  builds xpcompiler from this folder.
- **Stage 1** — xpcompiler built by stage 0. This is where
  development and tests run.
- **Stage 2** — xpcompiler built by stage 1: the self-hosting
  proof. Stage 2 must compile this same source and pass the same
  tests before xpcompiler can replace the C++ compiler.

## Build and run (stage 0)

From the repository root, with the current compiler as `xphage`:

```sh
xphage bootstrap/compiler/xpcompiler_span/span.xh \
       bootstrap/compiler/xpcompiler_errors/diagnostics.xh \
       bootstrap/compiler/xpcompiler_lexer/token.xh \
       bootstrap/compiler/xpcompiler_lexer/lexer.xh \
       bootstrap/compiler/xpcompiler_ast/ast.xh \
       bootstrap/compiler/xpcompiler_parse/parser.xh \
       bootstrap/compiler/xpcompiler_resolve/resolve.xh \
       bootstrap/compiler/xpcompiler_session/session.xh \
       bootstrap/compiler/xpcompiler_driver/main.xp0 \
       examples/02_basics.xp
```

Flags: `--dump-tokens`, `--dump-ast`, `--check` (default).
Exit code 0 means lex + parse + resolve found no diagnostics.

Tests use the same file list with `bootstrap/tests/front_end_test.xp0`
in place of the driver.

## Current scope, honestly

Stage-0 seed: lexer, parser and name resolution for the core
grammar (pulses, forges, blocks, `atom`/`shadow`, `return`/`if`/
`while`, calls, field access, binary expressions). Constructs
outside that grammar produce diagnostics, never silent guesses.
There is no type checking or code generation yet, so xpcompiler
cannot yet compile itself — that is the stage-2 goal, reached
phase by phase alongside whole-language proof and stdlib maturity.

## References

- Rust Compiler Development Guide, compiler overview:
  https://rustc-dev-guide.rust-lang.org/overview.html
- rustc bootstrap stages (stage0 builds stage1, stage1 builds
  stage2) and the `compiler/rustc_*` crate layout, as documented
  in the rustc-dev-guide. Ideas are implemented in XPhage's own
  modular style; no Rust code is copied.
