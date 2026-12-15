# Expand a record-valued argument before comparing a composition

In Cubical's `Data.IterativeSets.Sigma`, checking the second field of the
embedding in `Σ⁰` compares `isEmbedding (f ∘ ?g)` with an explicit
function type. The first projection of `?g r` must equal
`elements x (r .fst)`. A diagnostic run found a pending equation on
this projection while the checker was still comparing images of
`singleton⁰`. It unfolded embedding proofs through `isSetRetract`
and transport lines before the ordinary settlement pass could expand
`?g` into its fields. The default step budget ran out.

After implicit insertion, inspect the last argument of the retained call
and its last argument in turn. This takes two pattern matches and forces
neither call. Require lossy inference, a function result, no operand
capture and no active rewrite rules. The
[head check](../../agda-oxide/semantics/elab/expressions/head_elimination.ml)
only requests expansion for an unsolved metavariable found this way.

Charge each obligation visited and match the original metavariable and
the source token of this application. Reuse
[typed eta expansion](../../agda-oxide/semantics/elab/constraints/metas_solutions.ml)
on a relevant, explicit function. Keep the existing singleton rule.
For a non-singleton, stop at a second binder. Require a defined record
with eta and construct typed field obligations from its constructor
telescope. The ordinary result comparison still runs and each field
still has to be solved. Generalizable variables keep their old treatment.

The [Agda lemma](../../agda-oxide/semantics/elab/constraints/metas_solutions.agda)
proves by definitional equality that rebuilding a dependent pair
pointwise preserves composition. The
[native example](../../agda-oxide/semantics/elab/expressions/head_elimination_test.ml)
exercises the checker with a shared tree. It also rejects a conflicting
field, a missing second field and a record without eta. The
[measurements](../bench/history/2026_12_16_composed_record_fields/README.md)
include the cost on an already accepted module.

Early termination of a speculative trial with pending equations still
led to the same full comparison. Deferring operands during line readback
also exhausted the step budget. Neither trial ships. Can the checker
recognize a projection earlier when no typed obligation is visible at
the call site?
