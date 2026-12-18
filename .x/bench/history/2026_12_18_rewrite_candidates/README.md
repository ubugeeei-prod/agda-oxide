# Check projection eligibility for rewrite heads

Release A (3202a887a) and B (the [change](../../../decisions/2497_rewrite_candidates.md))
checked the [pinned cart-cube](../../../fixtures/manifest.json) module
`agda/Prop.agda` with the manifest include root and `--rewriting`
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.0000 s and
0.0000 s of user CPU respectively. Maximum resident sizes were
25427968 and 25362432 bytes. These samples include host variation.
Timings are close to the timer resolution.
