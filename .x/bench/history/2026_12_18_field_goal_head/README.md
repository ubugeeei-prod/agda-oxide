# Reflecting a constructor field goal

Release A (004300f52) and B (the [change](../../../decisions/2462_field_goal_head.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.4100 s and
0.4175 s of user CPU respectively. Maximum resident sizes were
56016896 and 56082432 bytes. These samples include host variation.
