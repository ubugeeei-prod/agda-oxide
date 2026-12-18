# Inferring indices before a transport tactic

Release A (1f091ac7b) and B (the [change](../../../decisions/2468_delayed_transport.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.3900 s and
0.3850 s of user CPU respectively. Maximum resident sizes were
55181312 and 54837248 bytes. These samples include host variation.
