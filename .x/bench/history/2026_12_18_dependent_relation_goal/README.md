# Constraining a proof passed through dependent application

Release A (7e3c9c281) and B (the [change](../../../decisions/2477_dependent_relation_goal.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2650 s and
0.2675 s of user CPU respectively. Maximum resident sizes were
54493184 and 54476800 bytes. These samples include host variation.
