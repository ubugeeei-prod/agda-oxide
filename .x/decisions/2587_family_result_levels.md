# Preserve the result levels of generalized families

Cubical Mini's Foundations.Equiv.Fibrewise applies a variable of a
projected function type in the same signature. The [written level
rule](2170_projected_level_search.md) waits when the telescope
contains a type A and families P and Q in addition to their levels.

For a relevant projection in a closed cubical signature, recognize
ordinary types and unary families with a fresh result level. Freeze
each written parameter and its result level before the existing
provisional lookup. Leave levels inferred for domains to ordinary
generalization. Require every other non-level dependency to have
a solution first. Keep the original obligation for final checking.

Without the dependency check, a trial accepted P (f x) when Agda
keeps the domain of P distinct from A. The regression case now
rejects this and accepts P x followed by an application of f.
Agda 2.8.0 and the release checker also rejected a level-zero-only
candidate and ambiguous projections. A projected function inside
a second function binder still fails in a separate reduction.

The [specification](../../agda-oxide/semantics/elab/constraints/instances_levels.agda)
proves that each selected identity belongs to a written parameter
or its result level. It assumes recognition has already succeeded.
Fibrewise now reaches competing H-Level candidates at 67:3.
See the [controls](../bench/history/2026_12_19_family_result_levels/README.md).

The module inventory on both CI architectures requires a matching
test basename. Register the same cases from instances_levels_test.ml
in the existing instances suite, preserving their execution order.
