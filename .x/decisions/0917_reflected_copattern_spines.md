# Retain arguments between reflected projections

In Cubical's `Reflection.RecordEquiv`, `pathClauses` prefixes a projection
and the variables at indices 1 and 0 to a remaining projection path.
The variables denote the input followed by the interval. Keeping only
the fields would lose both arguments. Collecting arguments separately
would lose the projection to which each group belongs.

[CopatternSpine](../../agda-oxide/semantics/elab/reflection/metaprograms.agda)
groups the arguments of the head and those following each field.
A left fold over the reversed spine computes the right fold that
attaches pending arguments to the next field on their left. Flattening
and grouping are inverse operations in both directions, including for
empty groups between adjacent projections.

The model of `Copatterns.peel` removes exactly the first projection
and appends its arguments to the head arguments. Peeling every field
gives the original argument subsequence in order. The examples cover
the inverse law above and arguments on both sides of two projections.

Agda 2.8.0 with safe mode and double checking and all four safe agx
evaluators checked the specification. Arguments and resolved field
identities are opaque inputs. The proof covers grouping and order.
Field resolution, visibility, telescope scope, typing and coverage of
the generated clauses require separate checks.
