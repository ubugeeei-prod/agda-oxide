# Keep solution sharing in an ordinary readback experiment

The [transport retention study](1422_eval_jit_transport_retention.md)
found little reclaimable memory in the active EvalJIT table. The
[heap and assignment probes](../bench/history/2026_12_15_solution_retention/README.md)
locate a much larger increase in the solutions installed for two
metas. At the larger assignment a 4.24 MiB graph reaches 267.09 MiB
after sparse readback and wrapping in eight lambdas.

Test sharing of atomic application children within a single sparse
readback. It takes no EvalJIT observation to identify two variables
with the same index or two definitions with the same identifier.
The private trial reduced Woset Simulation peak RSS by 12.31% in the
median of three comparisons and by 11.26% in one comparison with
both EvalJIT hooks disabled. Keep this experiment in the benchmark
archive. It changes neither the installed checker nor RuntimeJIT.

## Why limit the experiment

Broader sharing changed the fuel consumed by the fourth of nine
sampled assignments. The common final resource stop concealed this
difference. Physical identity of a lambda body participates in
`Eval.Recent.same_value` and in unification shortcuts. Which test
first changed the work remains open. Do not infer identical work
from structural equality alone.

Confining sharing to the immediate children of applications kept
all nine fuel checkpoints. Extending the table to whole application
children saved more memory but increased retired instructions even
after removing the probe allocation. Prefer the smaller experiment
for further checks.

## Before changing ordinary evaluation

Trace the first differing read and compare the result of reopening
each solution in the same environment. Check escaping variables,
occurs failures, blocked constraints and limits on either side of
a charge. Include sparse inverse collisions and nested binders.
[Earlier sparse readback work](1261_sparse_readback_expansion.md)
showed that sharing syntax alone can still expand on reopening.
The current trial still allocates the leaves and reaches the same
100M-step limit. It establishes a retention opportunity only.
