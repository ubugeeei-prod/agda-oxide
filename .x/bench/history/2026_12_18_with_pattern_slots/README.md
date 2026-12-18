# Counting generated parameters before a split

Release A (8a6eecd3b) and B (the [change](../../../decisions/2484_with_pattern_slots.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.3775 s and
0.3925 s of user CPU respectively. Maximum resident sizes were
54689792 and 54820864 bytes. These samples include host variation.
