# Preserving an inferred equality endpoint

Release A (579d4e828) and B (the [change](../../../decisions/2480_inferred_chain_endpoint.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2675 s and
0.2725 s of user CPU respectively. Maximum resident sizes were
54509568 and 54558720 bytes. These samples include host variation.
