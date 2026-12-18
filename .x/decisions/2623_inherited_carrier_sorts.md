# Reconcile inherited carrier levels before generalization

A generalized pair used through a dependent map can give a carrier
two occurrences with the same outer arguments. One was checked under
an inserted lambda before its arguments were restricted to the outer
scope. Generalizing its inferred universe separately left unequal joins
in Equality's Sigma-cong.

When both occurrences have the full outer spine and the inner binder
is absent from the inherited type, compare the two universe sorts.
Keep this equality check out of cumulative mode. Charge each obligation
visited. Collect dependencies from solved carriers before their levels
so a join cannot move all the levels ahead of the carriers they describe.

Agda 2.8.0 and the checker agree on the explicit application of the
generalized law with four levels, four type arguments and the pair.
Both reject passing the four levels first. The release checker passed
46 generalization cases, the differential test and the other focused
elaboration and conversion suites. Sigma-cong checks all 774 definitions
in four modes. The previous checker stopped at line 227.

See the [control measurements](../bench/history/2026_12_19_inherited_carrier_sorts/README.md).
