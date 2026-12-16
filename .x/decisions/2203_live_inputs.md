# Specialize discarded calls inside an accepted projection

Extend [the projection plan](2193_projection_inputs.md) within EvalJIT.
A solved parameter can apply a variable to a variable. Its current
closure decides whether the evaluator needs to compute an application.
When its body selects a variable, preserve the lambda depth check and
read the selected capture. When its body constructs a lambda, the new
closure cannot escape. Run other functions normally. A pair of adjacent
variable closures on one ready argument can share the frame checks.

A separate guard checks the current primitive and live rigid values.
A bare rigid successor and a maximum of the same bare rigid object can
skip their result construction. Using identifier equality alone would
lose two comparison ticks per maximum. A repeated maximum can share
a successful guard.
Keep the fallback local to the operation that failed a guard. Never
restart a capture or cache a result.

Use the existing projected Glue path to select scopes in the private
TrustedEval driver. The new schedules add bounded metadata to the same
32 entries. The [measurements](../bench/history/2026_12_16_live_inputs/README.md)
include the cost of detecting the schedules and their misses. On the
600M Simulation prefix 18,216,959 of 18,234,460 residual operations
avoided ordinary computation. In a single matched pair, retired
instructions fell 0.55% and allocation fell 0.32%, while peak RSS rose
0.71%. Calls accounted for most of the short instruction saving and
levels for almost all of the allocation saving. The small effect on
completed inputs leaves the hook experimental. The installed evaluator,
RuntimeJIT and earlier admission policy are unchanged.

This follows the dependent JIT language specification v0.1, sections
14.5–14.7 and 22.4. The [Agda model](../../agda-oxide/jit/eval/projection_inputs.agda)
covers scheduling given the classification assumptions. Separate native
tests and sampled replay check the implementation.

How much work remains in entering and validating the same field plans
within a projected path? Measure those costs before extending the
recognizer to rare bodies or introducing another history table.
