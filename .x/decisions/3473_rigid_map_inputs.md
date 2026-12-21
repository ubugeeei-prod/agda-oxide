# 3473. Retain checked calls when pruning rigid map inputs

In `CompactBasis`, an argument to a metavariable is a retained
call that reduces to an application of a local variable. Expanding
the right-hand side to decide which arguments to keep duplicates
the proof behind another call on that variable.

Use the existing quotation of completed calls when a checked
application in the last argument exposes a rigid head and the
result is an applied rigid variable. Limit this to unique inference
with calls retained outside face and line checking. Quotation
still falls back for capture, rewriting and escaping variables.
The argument scan can retain extra inputs. It does not discharge
the resulting metavariable.

The regression checks repeated and unused inputs across all four
evaluators. An unfinished call still takes the ordinary path.
What consumes the step budget in the dependent Scott locale? See the
[measurements](../bench/history/2026_12_22_rigid_map_inputs/README.md).
