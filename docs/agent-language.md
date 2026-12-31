# XPhage as an agent-dedicated language

XPhage remains a general-purpose language. Its philosophy does not
change: performance, memory safety, and a medium learning curve.
The agent layer is additive — a standard-library module
(`library/agent/agent.xh`, `~link "agent"`) plus tooling
conventions — so the same language serves human programs and AI
agents, and agent code gets safety from the language instead of
from a sandbox bolted on afterwards.

## What the research says

- **Blood** (Anomaly, the OpenCode team; public 2026-12-22,
  MIT) is the closest comparison: a general-purpose systems
  language whose tooling is designed for coding agents — a
  version-matched `SKILL.md`, `AGENTS.md` in new projects, JSON
  compiler diagnostics, fast incremental checking, and
  syntax/error changes gated on agent evaluations. It is
  agent-friendly, not agent-only, and still pre-alpha with known
  ownership-checker gaps. Lesson: ship the agent guide with the
  compiler, and make diagnostics machine-readable.
- **Tracked capabilities** (Odersky et al., CAIS '26): put the
  agent in a capability-safe language; capabilities are values
  the type system tracks, so subcomputations can be proven
  side-effect-free and information cannot leak through tool
  calls. Lesson: capabilities as unforgeable values, no ambient
  authority.
- **Turn / Pel / Nudge** (agent-language research): typed
  inference with schema-validated model output, confidence-gated
  control flow, explicit effects in signatures, budget as a hard
  contract, and replayable traces that double as tests.
  Lesson: validate structured output before binding; check the
  budget before the step, not after.

Sources:
- https://dev.to/arshtechpro/blood-a-programming-language-for-ai-agents-or-for-the-rest-of-us-2apm
- https://capitalandcompute.net/blog/blood-programming-language-tested/
- https://arxiv.org/pdf/2603.00991v2.pdf
- https://arxiv.org/html/2603.08755

No code was copied from any of these; the ideas are implemented
in XPhage's own modular style.

## What shipped in this layer

- `Capability` — opaque token values (`fs.read`, `fs.write`,
  `net`, `proc`, `llm`) with a scope prefix; code without the
  token cannot perform the effect through this module.
- `Tool` — name, required capability, JSON input/output schemas;
  the host validates model output against the schema before
  binding it to typed code.
- `Budget` — hard step/token contract, checked before spending.
- `Trace` — append-only deterministic event log; replaying a
  trace reproduces a run as a test, with no new model calls.
- `AGENTS.md` + `SKILL.md` at the repository root so coding
  agents can learn the language from the repo itself.

## Honest limits

This is the library layer, not yet compiler enforcement:
capability checking is value-based in the module today, not yet
tracked by the type checker; there is no built-in LLM client,
sandbox runtime, or JSON-diagnostics flag yet. Those are the
next steps, in that order.
