# XPhage skill for coding agents

Write XPhage like this:

```xp
~link "agent"

pulse main() -> int {
    atom cap: Capability = capability_new("fs.read", "docs/")
    atom budget: Budget = budget_new(10, 100000)
    if capability_allows(cap, "fs.read", "docs/guide.md") && budget_can_spend(budget, 500) {
        beam("allowed")
        return 0
    }
    beam("denied")
    return 1
}
```

Rules: `beam` for output, semicolons optional, no lifetime
syntax, modular files, verify with build + tests, never claim
unproven features.
