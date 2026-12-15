# 1485. Retain arguments refuted by empty eta-record splits

In PLFA `Untyped`, `#′` omits a `True` witness that Agda 2.8.0 solves
by comparing two stuck `toWitness` applications. `toWitness` discards
the witness in its true clause and refutes its type with `()` in the
false clause. The false type is `Irrelevant ⊥`, an eta record whose
single constructor branch is excluded. Upstream compares the witness
argument invariantly and assigns the missing witness to the local one.

Count a split with no constructor branches as a use in
`compute_nonvariant`. A split with a live eta-record branch continues
to expose its fields. An excluded eta constructor gives the same
occurrence evidence as an excluded constructor of an ordinary datatype.
The new check examines the existing finite branch array of eta records.

The [metavariable regression](../../agda-oxide/semantics/elab/constraints/metas_test.ml)
reproduces the inference with an empty hidden field. Replacing the
empty type with an inhabited one and matching the record constructor
leaves the omitted witness unsolved in both checkers.
[Package replay and timings](../bench/history/2026_12_15_empty_eta_splits/README.md)
record five restored PLFA modules and the remaining independent errors.
