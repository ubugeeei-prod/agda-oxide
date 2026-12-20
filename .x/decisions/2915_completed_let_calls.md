# 2915. Keep completed calls in inferred let signatures

Inferring a local signature and then projecting a pattern can repeatedly
expand the same proof. Under unique inference, read completed calls back
by name in ordinary let signatures. Fall back on an escaping argument.
Keep capture, rewriting, line reading, lambda and split policies separate.

The termination graph still needs the original instance expressions.
Use the existing clause scan up to the earlier of the first group
member and the completed declaration boundary when instances are present.
Inspect uncertain solutions and retain recursive edges through solved
arguments. Leave capture and rewriting on full readback.

The focused tests passed 1,757 cases including a decreasing cycle, a
nondecreasing cycle, a wrong endpoint and resource exhaustion. How much
work remains in dictionary conversion after this change? See the
[measurements](../bench/history/2026_12_21_completed_let_calls/README.md).
