# Keep predicate calls when a module argument is constructed

The [signature change](../../../decisions/2874_constructed_section_arguments.md) covers the two arguments in
applied_modules_test.ml. On dfb20e284 all four evaluation modes check
the example with d and leave an unsolved argument with suc d. All
four now check both examples (nine definitions each). Changing the
second receiver is still rejected in both cases. Agda 2.8.0 with
double checking agrees. Local lint and 1,290 named cases passed.

On upstream Cubical f92da774 the reference checker still checks
ZariskiLattice.Base (224 definitions). UniversalProperty still
exhausts the default budget. There is no new coverage entry.

[Alternating release checks](controls.tsv) used pinned OxCaml,
reference evaluation, compact diagnostics and one job. All eight
runs checked the same 34 definitions of
Cubical/HITs/KleinBottle/Properties.agda. Mean user time went from
3.41 seconds on dfb20e284 (A) to 3.36 seconds (B). Peak RSS went
from 316096512 to 315179008 bytes with other checks running.
