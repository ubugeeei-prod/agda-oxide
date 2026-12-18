# Inferring the shared endpoint of a mapped proof

Release A (7b53982a7) and B (the [change](../../../decisions/2470_mapped_proof_endpoint.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2600 s and
0.2600 s of user CPU respectively. Maximum resident sizes were
54460416 and 54444032 bytes. These samples include host variation.
