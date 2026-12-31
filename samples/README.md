# XPhage samples

Larger programs than [`../examples/`](../examples/), still
verified end to end by `scripts/check_examples.sh` against the
current compiler.

| Sample | Run | Shows |
| --- | --- | --- |
| `todo/` | `xphage samples/todo/todo.xh samples/todo/main.xp0` | Tri-modular split: logic in `.xh`, execution in `.xp0` |
| `csv_report.xp` | `xphage samples/csv_report.xp` | CSV parse, aggregation, JSON summary |
| `agent_tool_run.xp` | `xphage samples/agent_tool_run.xp` | Bounded agent tool run: capability check, budget contract, replayable trace |

There is deliberately no `.xui` sample yet: Fusion UI is not a
built-in stdlib module (it is planned as a Spore package), so a
`.xui` file cannot run standalone today. The declarative `.xui`
lowering is covered by the golden suite under `tests/golden/xui/`.
