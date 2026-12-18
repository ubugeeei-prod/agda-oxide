# Inspecting the proof domain of a returned arrow

Release A (3fd80ca2c) and B (the [change](../../../decisions/2486_arrow_proof_domain.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.4500 s and
0.4625 s of user CPU respectively. Maximum resident sizes were
54984704 and 54706176 bytes. These samples include host variation.
