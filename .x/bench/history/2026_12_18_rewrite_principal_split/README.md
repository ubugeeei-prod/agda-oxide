# Exclude splits on other arguments from projection candidates

Release A (1cc253a0b) and B (the [change](../../../decisions/2500_rewrite_principal_split.md))
checked the [pinned Abstract Binding Trees](../../../fixtures/manifest.json) module
`src/Map.agda` with the Abstract Binding Trees and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.8525 s and
0.7800 s of user CPU respectively. Maximum resident sizes were
191545344 and 191545344 bytes. These samples include host variation.
Other fixture checks ran concurrently.
