# Decide independence from retained result calls

The [dependency test](../../../decisions/2877_independent_calls.md) changes the minimum passing reference
budget for the indexed tree test from 98,544 steps on 90a61da30 to
540. The result type is a call with an implicit carrier and a closed
tree. A separate case uses the input as the index and must distinguish
zero and one.

Agda 2.8.0 with double checking and all four release modes check the
first case (ten definitions) and reject the second. The unit test
gives each case 3,000 steps. On upstream Cubical f92da774 the
reference checker still runs out of steps in UniversalProperty.
No coverage entry was added.

[Alternating release checks](controls.tsv) used pinned OxCaml,
reference evaluation, one job and compact diagnostics. All eight
runs checked 34 definitions of Cubical/HITs/KleinBottle/Properties.agda.
Mean user time was 3.305 seconds both on 90a61da30 (A) and with the
change (B). Peak RSS increased from 315965440 to 316293120 bytes
while other checks ran concurrently. Lint and 1,292 named cases passed.
