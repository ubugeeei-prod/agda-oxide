# Resolving universe arguments before proof reflection

Release A (41b261887) and B (the [change](../../../decisions/2469_transport_universes.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.4125 s and
0.4175 s of user CPU respectively. Maximum resident sizes were
54935552 and 54542336 bytes. These samples include host variation.
