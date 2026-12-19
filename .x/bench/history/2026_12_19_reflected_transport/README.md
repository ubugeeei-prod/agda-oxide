# Constancy checks for reflected transport

The [transport change](../../../decisions/2728_reflected_transport.md) passes 136 metaprogram cases, the
reflection differential check and the quotation, head, instance,
elaboration, expression and definition suites. Meta.Regularity now
reports outstanding obligations inside runSpeculative. No new paths
are counted here.

[Alternating release checks](controls.tsv) with one job agreed on
75 definitions for Data.Truncation.Propositional.Properties in reference
mode. A at e9a46e082 averaged 3.7575 seconds user CPU with peak RSS
170,065,920 bytes. B with this change averaged 3.70 seconds with peak
RSS 170,246,144 bytes, up 180,224 bytes. Other work ran concurrently.

A separate [replay](replay.tsv) at 616c1401a matched all 336 Cubical
Mini paths from the [earlier inventory](../2026_12_19_cubical_mini_dependent_pairs/current.txt)
with identical definition counts in four fresh release processes per path,
one per evaluation mode.
