# Retry level comparisons when a rigid application's operands may change

Agda-unimath's `type-Prop (R x y)` can compare two Σ types
while the arguments of `R` still have unknown level indices.
The first parameters can be `lsuc (β ?i ?j)` and `lsuc (β i j)`.
The head `β` is a local variable, so the application stays neutral
even as its operands change.

When [level unification](../../agda-oxide/semantics/core/unify/unify.ml)
would reject a mismatch, inspect applied rigid atoms for non-frozen
metavariables using the shared readback predicate. Charge the check
and keep the same restriction to ordinary evaluation as the solution
readback in [metas.ml](../../agda-oxide/semantics/elab/constraints/metas.ml).
Operand capture and user rewriting keep their previous behavior.

Postpone the entire comparison. Other constraints must determine the
operands, then the ordinary level comparison rechecks both maxima with
their original offsets. The pending equation gives no permission to
invert a level function, remove a common join component, or solve a
rigid atom as zero. In particular the existing predicate used for
decomposing a zero maximum stays unchanged. A frozen operand alone
gives no reason to wait.

The [kernel tests](../../agda-oxide/semantics/core/unify/unify_test.ml)
check that the first comparison records a constraint without solving
its operand. A later solution can make the retry succeed or fail,
with and without a join. A frozen operand fails immediately.
[Source controls](../../agda-oxide/semantics/elab/constraints/metas_test.ml)
cover shifted Σ parameters and incompatible levels.
See [the package checks and cost comparison](../bench/history/2026_12_14_rigid_levels/README.md).
