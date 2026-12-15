# Wait for the indices of an absurd lambda

[Decision 0464](0464_absurd_function_arguments.md) delayed an absurd
argument until the result of the current application was known.
In Data.Vec.Relation.Unary.AllPairs.Properties at 88:32, a lambda
encloses the application. Even after comparing the result, the expected
equality can still mention two unknown indices.

Walk past omitted hidden parameters to the written absurd binder. When
its domain has unsolved metavariables, use the existing typed lambda
obligation and recheck it after more arguments become available. Final
settlement must still prove emptiness. Agda 2.8.0 with double checking
and agx both accept the [nested example](../../agda-oxide/semantics/elab/expressions/heads_test.ml)
for distinct numerals and reject it for equal or unresolved indices.
For the unresolved example Agda reports unsolved metas and a blocked
emptiness check. agx reports an undecidable split on reflexivity.

The AllPairs module and both Unique property modules check. Two further
roots now reach Data.Digit.Properties at 35:49. See the
[paired control](../bench/README.md#absurd-lambda-indices).
