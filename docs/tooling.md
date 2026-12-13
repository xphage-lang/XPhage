# XPhage tooling: fmt, doc, lsp

The formatter, documentation generator, and language server are
subcommands of the compiler binary:

```
xphage fmt [--check] <files...>     # format in place / check
xphage doc [--out=DIR] [--check-examples] <files...>
xphage lsp                          # LSP over stdio
```

## Why subcommands, not separate tools

Each of these needs compiler internals that are not a stable
external API:

- **fmt** needs the lexer's exact view of strings, char
  literals, f-strings, and comments so it never reformats
  inside them.
- **lsp** publishes diagnostics from the real semantic
  analyzer (the same `XP` codes, spans, and messages the
  compiler prints), which means linking the parser, stdlib
  resolution, and sema.
- **doc** verifies examples by compiling and running them with
  the documented file's declarations in scope.

Shipping them inside the compiler keeps one version number for
language + tools and avoids freezing internal AST/sema APIs for
external consumers. Ecosystem tools (XPM, Spore, xforge) remain
separate repositories and treat the compiler as an external
binary; nothing about that changes. The old unbuilt stubs under
`tools/xphage-lsp/` and `tools/xphage-doc/` were removed when
the subcommands landed.

## Formatter

`xphage fmt` rewrites files in the stdlib style: semicolon-less,
4-space indentation from brace depth, normalized spacing.
Strings, char literals, f-strings, and comments are preserved
verbatim. Formatting is idempotent (`fmt` twice = `fmt` once),
which the test suite checks over the whole standard library.
`--check` reports unformatted files and exits 1, for CI. With
no files, it formats stdin to stdout.

## Documentation generator

`xphage doc` reads `///` doc comments attached to declarations
and emits static HTML (one page per input file plus
`index.html`) and an `index.json` describing every item
(name, kind, signature, file, line, page, anchor).

A fenced ` ```xphage ` block in a doc comment is a runnable
example. With `--check-examples`, each example is compiled and
run with the documented file's declarations in scope;
`// expect: <line>` comments inside the example pin expected
stdout lines, and any mismatch or compile failure exits 1.

### Spore documentation integration

The output is plain static files — no compiler linkage, no
server component. A package publishes documentation by running

```
xphage doc --out=docs-out --check-examples src/*.xh
```

and hosting the `docs-out/` directory (for example on the
package's GitHub Pages site), then pointing its Spore registry
entry's documentation URL at that location. `index.json` gives
the registry everything needed to deep-link individual items
(`page` + `anchor`) without parsing HTML.

## Language server

`xphage lsp` speaks JSON-RPC 2.0 over stdio with
Content-Length framing, compatible with VS Code, Neovim, and
Zed. Supported:

- `initialize` / `shutdown` / `exit`
- `textDocument/didOpen`, `didChange` (full sync), `didClose`
  with live `publishDiagnostics` from the real semantic
  analyzer, including stdlib `~link` resolution
- `textDocument/completion` — keywords, stdlib modules after
  `~link`, and the document's own declarations with signatures
- `textDocument/hover` — the declaration signature
- `textDocument/definition` — jump to the declaration

`tests/tools/test_tools.py` drives the protocol end to end and
also covers the formatter and docs generator.
