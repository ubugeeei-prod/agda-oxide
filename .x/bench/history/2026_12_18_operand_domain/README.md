# Reflecting the applied function domain

Release A (9d0f581e5) and B (the [change](../../../decisions/2463_operand_domain.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.3825 s and
0.3975 s of user CPU respectively. Maximum resident sizes were
56147968 and 56262656 bytes. These samples include host variation.
