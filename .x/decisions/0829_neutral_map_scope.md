# Restrict a metavariable's scope under a neutral clause application

At line 222 of `Data.List.Relation.Binary.BagAndSetEquality`, the
function argument of map was inferred under an extra implicit binder.
The surrounding list metavariable cannot refer to that binder. With
a rigid list argument, map remains stuck and the narrower scope must
also apply to the function argument.

Reuse scope restriction for a clause head with a rigid blocker, only
applications, no primitive or rewrite rules, and no nonvariant
arguments. Calls waiting on a metavariable may still reduce away an
argument. The ordinary assignment and conversion checks still run.

The safe NeutralMap example checks by reflexivity that the inferred
function agrees with the explicit successor. Agda 2.8.0 with double
checking and agx checked unify.agda. Both reject a mapping function
capturing the inner variable and a conflicting constant function.
This witnesses the inference behavior, without modelling pruning.

Upstream accepted the three library roots. The native checker advances
through the list product proof to a blocked constructor pattern at
line 366. [Paired CLI results](../bench/history/2026_12_12_neutral_map_scope/README.md)
measure the same successful workload in both builds.
