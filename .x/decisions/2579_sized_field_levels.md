# Inspect solved constructor fields for size polarity

In Equality's universe-polymorphic Colist, the implicit level argument
to the delayed tail has already been solved. Its original metavariable
spine mentions the size as well as the level. Reading that spine made
the size invariant. Writing the level explicitly avoided the problem.

Instantiate solved arguments in constructor fields under the parameter
telescope before looking for size occurrences. Share the resulting
fields across iterations of the polarity calculation. Types without
size parameters do not demand the fields.

The reduced colist can be restricted to a smaller size. The reverse
direction is rejected. Both judgments match Agda 2.8.0. All 38 size
tests and the differential passed. Colist now reaches a distinct
constructor recheck at line 149.

See the [control runs](../bench/history/2026_12_19_sized_field_levels/README.md).
