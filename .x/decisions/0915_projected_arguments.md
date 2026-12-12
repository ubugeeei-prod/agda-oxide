# Check reflected arguments between projections

At 938e98dc, [568 Cubical checks](../bench/history/2026_12_13_package_coverage_938e98dc/README.md#generated-projections-with-arguments)
reached RecordEquiv line 271. Its generated isomorphism projects a
function, binds its input, then projects fields from the result.
The inverse laws bind an interval as well.

Retain each argument segment beside its resolved field. Register
the elaborator's pattern under a generated key and preserve hidden
and instance wrappers for the ordinary arity check. A persistent
integer map bounds lookup by tree height and restores the previous
scope when leaving a generated lambda. Pattern keys and term callbacks
have distinct constructors. The parser cannot emit either key.
The usual copattern planner checks the field, clause coverage,
termination and the path boundaries. A variable in the reflected
body still refers to its checked telescope slot.

Agda 2.8.0 and all four agx evaluators accept the unmodified upstream
module and the reduced identity and nested cases, including a hidden
argument. Both reject a wrong result, a shifted variable, an unused
telescope slot and projecting a field of the wrong record. The
[paired check](../bench/history/2026_12_13_projected_arguments/README.md)
keeps output fixed. Generated pattern lambdas with telescope entries
need separate handling. Several algebra imports next reach the
unresolved level of RelPathP in Relation.Binary.Properties.
