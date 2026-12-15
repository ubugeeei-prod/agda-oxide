# Infer a postfix projection type without computing an unused record

In the suspension of a smash product, inferring the type of
`f₁₂ j .fst` evaluated the whole path at an interior point.
A single call could expand a transport through many layers of
universe composition. The run was stopped above 20 GB of RSS.

Apply the projection's record parameters first. The resulting Pi
codomain tells us whether its last argument is needed. Reuse the
bounded slot walk from [constant path families](1143_constant_path_families.md).
Supply an erased placeholder only when the slot is absent. Fall
back to evaluation on overflow, during capture or under rewriting.
The projected term retains the original checked record.

[Tests](../../agda-oxide/semantics/elab/expressions/heads_test.ml) check resource
limits, ill-typed operands, computation of the selected field and a
second projection depending on the first. Agda 2.8.0 agrees on the
positive and negative source examples. See the
[paired measurements](../bench/history/2026_12_14_smash_product/README.md).
Other projections can still require evaluation of the record.
