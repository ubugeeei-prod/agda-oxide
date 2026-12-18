# Wait for the index of a pattern lambda

Release A (0014f5442) and B (the [change](../../../decisions/2491_membership_indices.md))
checked the [pinned Miller](../../../fixtures/manifest.json) module
`Syntax/NbE.agda` with the Miller and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.6650 s and
0.7500 s of user CPU respectively. Maximum resident sizes were
144490496 and 144113664 bytes. These samples include host variation.
Other fixture checks ran concurrently. The CPU increase warrants
comparison with the instruction counts before drawing timing conclusions.
