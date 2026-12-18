# Preserving proof heads across refined operands

Release A (b3afcf11e) and B (the [change](../../../decisions/2472_refined_proof_operands.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2600 s and
0.2575 s of user CPU respectively. Maximum resident sizes were
54476800 and 54427648 bytes. These samples include host variation.
