# Bound retries under constructors and function fields

On 9c8ed5a58 a wrapped proof needs 32,991 steps. A call returning
a partial application needs 33,003. With the [retry check](../../../decisions/2875_nested_record_retries.md)
the minimum passing budgets are 1,541 and 1,554 respectively. These
are binary searches with the reference release checker, using the
two added build fields in metas_test.ml.

Agda 2.8.0 with double checking and all four evaluation modes
accept the two 20-definition examples and reject both examples with
an unconstrained depth. The four modes also report exhaustion at
100 steps. Lint and 1,290 named cases passed.

[Alternating checks](controls.tsv) with pinned OxCaml used one job,
compact diagnostics and reference evaluation. All eight runs checked
34 definitions of Cubical/HITs/KleinBottle/Properties.agda at
f92da774. Mean user time went from 3.29 seconds on 9c8ed5a58 (A)
to 3.2075 seconds (B). Peak RSS went from 318357504 to 317341696
bytes. Other checks ran concurrently.

ZariskiLattice.UniversalProperty went from exhaustion to an unsolved
argument at 299:15. PinSn still exhausted the default step budget,
peaking at 1586036736 bytes. Neither file enters the ledger.
