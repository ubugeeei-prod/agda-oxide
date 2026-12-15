# 1468. Infer open field sorts in a record bounded by Set

Agda 2.8.0 accepts `record Box A : Set where field value : A`. When
`--prop` is disabled, its `leqSort` compares an open sort with `Set`
by equality. This determines that `A : Set`. It also works when the
sort occurs in a field function, as in `Algebra.Dioid` from Algebraic
Graphs. The previous Ag2O checker left that sort unsolved.

The record checker allows the existing level solver to solve open sort
metavariables when the known record sort is `Set` and `--prop` is disabled.
The final sort comparison still checks the full field sort with all solved
levels. A `Set₁` bound or `--prop` leaves the open sort unresolved in the
reduced case. These controls agree with Agda 2.8.0 `--double-check`.

The [record tests](../../agda-oxide/semantics/elab/datatypes/records_test.ml)
exercise both forms and the negative controls. The
[package replay](../bench/history/2026_12_15_record_bottom_sort/README.md)
records twelve accepted modules and a comparison on a shared workload.
Inference from bounds in datatype constructor telescopes remains outside
this record rule.
