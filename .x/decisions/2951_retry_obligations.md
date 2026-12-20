# 2951. Bound scans for pending constructor solutions

The transpositions proof repeatedly traversed large fields looking for
a reason to revisit an obligation. In ordinary lossy inference, use the
existing 1,024-node search on constructor solutions. On reaching the bound,
retain the obligation for the next settlement pass. The original checking
and progress conditions still apply. Keep the local-field requirement in
Cubical mode and the full scan during operand capture or rewriting.

A reduced neutral-field case checks all four evaluators. An independent
unconstrained index still fails and a small resource limit still exhausts.
The release lint and focused suites passed, including 501 cases after adding
the regression. Can traversal of dependent permutations be bounded in the
termination checker as well? See the
[measurements](../bench/history/2026_12_21_retry_obligations/README.md).
