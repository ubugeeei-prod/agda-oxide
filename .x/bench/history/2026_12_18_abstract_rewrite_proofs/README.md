# Register checked abstract rewrite proofs

Release A (519af6f88) and B (the [change](../../../decisions/2496_abstract_rewrite_proofs.md))
checked the [pinned cart-cube](../../../fixtures/manifest.json) module
`agda/Prop.agda` with the manifest include root and `--rewriting`
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.0000 s and
0.0000 s of user CPU respectively. Maximum resident sizes were
25411584 and 25346048 bytes. These samples include host variation.
Timings are close to the timer resolution.
