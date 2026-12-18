# Preserve record receivers on reexported constructors

Release A (a44b3f8a8) and B (the [change](../../../decisions/2503_instance_constructor_copies.md))
checked the [pinned Abstract Binding Trees](../../../fixtures/manifest.json) module
`src/Map.agda` with the Abstract Binding Trees and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.7925 s and
0.8325 s of user CPU respectively. Maximum resident sizes were
191447040 and 192249856 bytes. These samples include host variation.
Other fixture checks ran concurrently.
