# Preserving a projected clause goal

Release A (be34ab8ed) and B (the [change](../../../decisions/2467_projection_goal.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.4450 s and
0.4375 s of user CPU respectively. Maximum resident sizes were
54853632 and 54853632 bytes. These samples include host variation.
