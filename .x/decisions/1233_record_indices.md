# Recover linear record coordinates inside indices

At line 1147 of Graded Type Theory's `Definition/Untyped.agda`, the
equality of two argument lists has index `Args n ((k , m) ∷ ks)`.
The checker could follow the list constructor but stopped at its pair.
Treating `k` as an independent payload left the reflexive equation
`k = k`, which cannot be deleted under `--without-K`.

Extend [linear index certification](0210_linear_constructor_indices.md)
to saturated record constructors when eta and projection recover
every coordinate. Require a completed, unsealed, non-coinductive,
nonempty record in Set. Reject erased constructors, erased projections
and irrelevant fields. Check all coordinates recursively with the same
linearity table across all indices. A repeated variable, including one
in a different index, still invalidates the certificate. Only previously
certified and convertible field pairs can be skipped at a split.
Keep every payload equation. The general unifier and the restriction
against deleting reflexive equations are unchanged.

[IndexedArgs](../../agda-oxide/semantics/elab/constraints/indices.agda) derives
head and tail equality and proves both inverse laws. Agda 2.8.0
with double checking and four Ag2O evaluators checked all 336
definitions. This example proves the equality laws for the indexed
family. It does not prove the compiler's general criterion.

The [native tests](../../agda-oxide/semantics/elab/constraints/indices_test.ml)
exercise permutations, repeated variables, irrelevant fields and
an unconstrained payload. In 85 exploratory inputs, the four modes
rejected all 38 Agda rejections, including three syntax errors.
Of the 47 accepted by Agda, the baseline accepted three and the
new checker accepted 30. The 17 remaining cases include disabled
eta, erased projections, Prop and coinductive records.

[Package replay and measurements](../bench/history/2026_12_14_record_indices/README.md)
