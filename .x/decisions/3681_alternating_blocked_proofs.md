# Read back a blocked proof repeated with its parameter

Equality's `Container` repeats a blocked proof together with a second
operand. Use the existing full-context readback when both operands repeat
by identity in the newest eight eliminations. Preserve the short spine
cutoff and the ordinary checks for escaping variables and self-reference.
The four evaluator tests include a changed parameter, the lookahead
boundary and lossy inference. Both Equality tactic roots still pass.

One reference replay per release (manifest roots, one job,
`OCAMLRUNPARAM=o=25`) reached the checking limit at 440:18 on A
and 453:13 on B. User CPU was 96.49 and 89.70 seconds and maximum
resident sizes were 1,185,775,616 and 695,681,024 bytes respectively.
The runs stopped at different points and establish no coverage gain.
How much repeated work remains when checking the quantities of the
same inferred proof under freshly opened binders?

See the [control measurements](../bench/history/2026_12_23_alternating_blocked_proofs/README.md).
