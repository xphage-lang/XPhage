# XPhage — notes for coding agents

- XPhage is a general-purpose language: performance, memory
  safety, medium learning curve. Ownership without lifetime
  syntax in ordinary code; the compiler teaches rather than
  blocks.
- Canonical output is `beam`. Semicolons are optional.
  `pulse main() -> int` sets the exit code.
- Standard library modules live in `library/<name>/<name>.xh`
  and are linked with `~link "<name>"`. Keep modules modular;
  never build anything huge in a single file.
- Agent code: use `~link "agent"` — capabilities are values,
  tools declare JSON schemas, budgets are checked before a
  step, and runs append to a replayable trace. See
  `docs/agent-language.md`.
- After editing, build and run the relevant tests before
  claiming success. State proof levels honestly.
