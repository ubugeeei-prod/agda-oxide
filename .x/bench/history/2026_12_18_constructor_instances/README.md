# Resolve instance parameters on copied constructors

Release A (716b5a2d7) and B (the [change](../../../decisions/2502_constructor_instances.md))
checked the [pinned Abstract Binding Trees](../../../fixtures/manifest.json) module
`src/Map.agda` with the Abstract Binding Trees and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 1.2800 s and
1.2350 s of user CPU respectively. Maximum resident sizes were
191971328 and 191741952 bytes. These samples include host variation.
Other fixture checks ran concurrently.
