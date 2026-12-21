# 3442. Share completed applications during polarity analysis

The [previous call comparison](3409_exposed_lossy_calls.md) reached
a second use of `τ`. Its arguments contain two different open indices.
Before trying their solutions the checker computes which arguments
the clauses use. Reading one solved argument can reproduce the same
application throughout that walk.

After 1,024 application visits, keep up to 1,024 completed results
within one analysis. Combine the uses computed from an empty mask
with the incoming bits. Require physical identity of both the term
and the list mapping clause variables to parameters, and the same
binder depth. A collision recomputes the result. A hit costs a step.
Disable reuse under operand capture and rewriting. Move the unchanged
pruning check for a partially applied function next to the other
rigid patterns.

The regression checks the same term at different depths and on
either side of a new binding. What prevents inference for the
sum bound in BrouwerCodesInterpretations? See the
[measurements](../bench/history/2026_12_21_shared_polarity_applications/README.md).
