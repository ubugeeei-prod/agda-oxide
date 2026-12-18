# Reflecting a projected constructor field

Release A (232c733f5) and B (the [change](../../../decisions/2474_projected_field_goal.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2700 s and
0.2700 s of user CPU respectively. Maximum resident sizes were
54460416 and 54476800 bytes. These samples include host variation.
