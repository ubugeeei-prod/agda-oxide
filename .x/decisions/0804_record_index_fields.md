# Recover run-time fields through record constructors

[The additional splitting tests](0796_index_splitting_tests.md) exposed
a difference with Agda 2.8.0. Its
[forcing analysis](../fixtures/git/agda/src/full/Agda/TypeChecking/Forcing.hs)
follows a constructor's arguments under their modalities, except for
higher inductive types. The availability of a run-time field of a
constructor supplied as an index does not require record eta.

Use the same traversal for record and datatype constructors. Continue
to require a saturated constructor, an available run-time index and
a fresh pattern variable in a relevant, non-erased field. Leave outer
bindings unchanged. This only affects recovery in a split, not the
rules for matching a record directly.

Both Agda 2.8.0 with double checking and agx accept the one-field
example with and without eta. The
[parameterized pair tests](../../agda-oxide/semantics/elab/constraints/indices_test.ml)
also reduce the recovered second component to 3 with either eta
setting. Both checkers report `VariableIsErased` on attempts to
read the erased first field, the irrelevant first field or the second
field through an erased index. See the
[measurement](../bench/README.md#record-index-fields).
