# Reflecting a local proof domain under with

Release A (c6eb091df) and B (the [change](../../../decisions/2466_with_operand_goal.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2775 s and
0.3025 s of user CPU respectively. Maximum resident sizes were
55705600 and 54870016 bytes. These samples include host variation.
