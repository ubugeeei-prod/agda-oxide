# Check the whole spine before pruning neutral arguments

Two readbacks of a blocked call in ZariskiLattice.UniversalProperty
cost 39,095,333 and 32,612,258 steps in a diagnostic build on
66e23629b. The same hole had a projection after two applications.
With the [spine check](../../../decisions/2873_projected_spines.md), the same trace shows neither readback.
Sampling then found the pending-meta search during settlement.
Both builds exhaust the default budget. No coverage entry changed.

The narrowing test checks both blockers behind two applications at
depth 32. The candidate contains 64 lambdas. Direct readback exceeds
the depth limit, while pruning leaves both holes open. The neighboring
case still solves a projection inside an argument. Lint and 1,090
named cases passed on pinned OxCaml.

[Alternating checks](controls.tsv) used release builds on upstream
f92da774 with one job, compact diagnostics and reference evaluation.
All eight runs checked 34 definitions of
Cubical/HITs/KleinBottle/Properties.agda. Mean user time went from
3.4475 seconds on 48dac23a9 (A) to 3.425 seconds with this change
(B). Peak RSS rose from 315654144 to 316735488 bytes. Other checks
ran concurrently.
