# Reflecting captured let annotations

Release A (2d5e8c463) and B (the [change](../../../decisions/2473_lifted_let_goal.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2700 s and
0.2700 s of user CPU respectively. Maximum resident sizes were
54411264 and 54493184 bytes. These samples include host variation.
