# Preserve checked products through reflection

The [product change](../../../decisions/2741_reflected_products.md) passes 143 metaprogram cases,
the reflection differential and the meta, quotation, head, instance,
elaboration, expression and definition suites. No paths were added.

[Fresh reference checks](controls.tsv) of Logic.Omniscience with one
job agreed on 61 definitions. Mean user time on f915d5760 (A) and
with the product change (B) was 3.8075 and 3.7675 seconds. Peak RSS
was 173,375,488 and 173,211,648 bytes. Other work ran concurrently.

A separate [replay](replay.tsv) at 9a022bcfc verified all 359 Cubical
Mini paths from the [finite instance inventory](../2026_12_19_cubical_mini_finite_instances/current.txt).
Each path ran in four independent release processes with one job,
the src include root and default limits. Definition counts agreed.
