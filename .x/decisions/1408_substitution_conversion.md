# Compare the action of a substitution and infer its fixed argument

Two independent comparisons in [Graded Type Theory](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Untyped/Properties.agda)
block the laws of substitution. The examples occur under opaque
definitions where unfolding the consumer cannot decide equality.

At line 2583 the tail of a substitution extended with one entry must
agree with the variable constructor. At a fresh variable, the tail skips
the new entry and returns the constructor applied to that variable.
[Conversion](../../agda-oxide/semantics/core/unify/unify.ml) now performs this
comparison when a named function awaits a relevant, explicit, unerased
argument and the other side is a constructor missing exactly one field.
Require the saturated result to have the constructor's own visible,
defined non-record datatype. Keep the path boundary case separate.
Decline this step when capturing operands or applying rewrite rules.

There is a diagnostic consequence for a constant map over transitivity.
The map exposes neither endpoint, so the substitution and weakening in
`subwk t` remain unknown. Comparing the functions now postpones their
application equation instead of reporting a mismatch. Agda 2.8.0 with
`--double-check` rejects this [control](../../agda-oxide/semantics/elab/expressions/heads_test.ml)
with unsolved implicits at `subwk` and a blocked equation at a fresh
variable. Require this rejection and keep the separate mismatch checks
for an incorrect endpoint or proof under the injective map.

At line 4683 the section `_[ _ ]` of a congruence generates an
obligation of the form `?m Γ (f x) = σ`. The expression `f x` is
sealed. In this scope it is a neutral argument with a rigid occurrence
of x, which is absent from σ. Admit that argument to the existing
pruning pass only when the blocker identifies the head itself and
the sealed function has no visible clauses or builtin. Keep the
outer equation for retry. Unsealed forward declarations, matchable
arguments and unresolved blockers do not qualify for this extension.

[SubstitutionConversion](../../agda-oxide/semantics/core/unify/unify.agda)
checks the substitution computation and reconstructs a fixed argument
under two sealed applications. These are examples of the required laws.
Proving the general correctness of pruning inside the evaluator remains
open. [Native controls](../../agda-oxide/semantics/elab/driver/elab_test.ml)
require rejection of a different constructor or result. See the
[package replay and costs](../bench/history/2026_12_15_substitution_conversion/README.md).
