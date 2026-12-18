# Match functions waiting for a fresh argument

Release A (bad0b2ec7) and B (the [change](../../../decisions/2499_rewrite_partial_splits.md))
checked the [pinned Abstract Binding Trees](../../../fixtures/manifest.json) module
`src/Map.agda` with the Abstract Binding Trees and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.7600 s and
0.7575 s of user CPU respectively. Maximum resident sizes were
192446464 and 191332352 bytes. These samples include host variation.
Other fixture checks ran concurrently.
