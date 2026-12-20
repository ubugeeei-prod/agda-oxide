# Bound speculative numeral wall specialization

The [local bound](../../../decisions/2865_literal_work.md) keeps the 68 definitions of
Cubical/Data/Fin/LehmerCode.agda in all four release modes at
f92da774dd687f717fd0db4e095768e1b73c7a8f. Reference mode also
checked all 34 definitions of KleinBottle.Properties. The importing
Combinatorics module still exhausted its own budget. No ledger change.

[Alternating controls](controls.tsv) checked LehmerCode with pinned
OxCaml, release, reference mode, one job and compact diagnostics.
Mean user time fell from 16.8225 seconds on da32cbd26 to 12.2175
on B. Peak RSS fell from 456835072 to 380633088 bytes. Other checks
ran concurrently.
