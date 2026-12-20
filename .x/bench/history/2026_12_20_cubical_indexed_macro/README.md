# Infer two indices before inspecting a proof goal

The [application change](../../../decisions/2869_indexed_macro.md) lets all four release modes
check the six definitions of the positive example and reject
the 0 ≡ 1 variant. Agda 2.8.0 with double checking agreed.
Before the change both examples stopped at inferType.
The local lint checks and 755 named cases passed.

Agda accepted ZariskiLattice.Base from f92da774. Reference mode
advanced from 149:26 to an unsolved argument at 159:38, so coverage
is unchanged.

[Alternating control runs](controls.tsv) checked all 202 definitions
of Cubical/Algebra/CommRing/RadicalIdeal.agda with the pinned release
compiler, one job, reference evaluation, compact diagnostics and the
default step limit. Mean user time was 26.3125 seconds on 2e8bd1c76
(A) and 25.955 seconds with the change (B). Peak RSS was 1310638080
and 1293352960 bytes respectively. Other builds and checks ran
concurrently.
