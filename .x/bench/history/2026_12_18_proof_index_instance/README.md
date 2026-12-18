# Resolving instances in proof indices

Release A (b3198b944) and B (the [change](../../../decisions/2471_proof_index_instance.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.3825 s and
0.4200 s of user CPU respectively. Maximum resident sizes were
54755328 and 54788096 bytes. These samples include host variation.
