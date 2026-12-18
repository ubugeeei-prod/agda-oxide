# Recovering a proof predicate from a pattern field

Release A (3422fe5a8) and B (the [change](../../../decisions/2482_pattern_predicate.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.3975 s and
0.4050 s of user CPU respectively. Maximum resident sizes were
54870016 and 54886400 bytes. These samples include host variation.
