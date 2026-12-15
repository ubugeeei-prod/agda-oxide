# Search with a known constructor and an open field

[Substitution.Primitive.Primitive](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Typed/Substitution/Primitive/Primitive.agda#L2077)
needs a proof that a tree with an unknown right child occurs inside a
larger tree. Descending left leads to a reflexive instance. Comparing
the two trees determines the missing child. Waiting for every field
to be known before searching blocks the comparison that supplies it.

During backtracking, treat a constructor as a known head. Retain the
delay on a flexible argument outside a constructor, including through
a definition or neutral application. The candidate comparison still
checks the complete value. The usual rollback, ambiguity, depth and
work limits still apply. The change affects when we start a search.

The [tree tests](../../agda-oxide/semantics/elab/constraints/instances_test.ml)
cover both branches, direct equality, two competing proofs, incompatible
fields and missing evidence. [Agda 2.8.0 and Ag2O](../bench/history/2026_12_15_constructor_instances/README.md)
agree on these cases. The earlier
[discussion of delayed search](0614_instances_under_module_parameters.md)
described a more conservative guard. General agreement on how far to
search with several unknown fields remains open.
