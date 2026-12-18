# Wait for the domain of pointwise operator sections

Release A (73e1724f8) and B (the [change](../../../decisions/2495_pointwise_sections.md))
checked the [pinned Cubical Mini](../../../fixtures/manifest.json) module
`src/Foundations/Pi/Properties.agda` with the manifest include root
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.6775 s and
0.6700 s of user CPU respectively. Maximum resident sizes were
68009984 and 67911680 bytes. These samples include host variation.
Other fixture checks ran concurrently.
