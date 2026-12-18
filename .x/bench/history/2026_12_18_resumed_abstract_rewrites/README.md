# Apply public rules after receiving a function argument

Release A (9e73d7524) and B (the [change](../../../decisions/2498_resumed_abstract_rewrites.md))
checked the [pinned Abstract Binding Trees](../../../fixtures/manifest.json) module
`src/Map.agda` with the Abstract Binding Trees and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.8075 s and
0.8100 s of user CPU respectively. Maximum resident sizes were
191430656 and 191479808 bytes. These samples include host variation.
Other fixture checks ran concurrently.

An [initial series](initial.tsv) during compilation also produced the
same output, with mean user CPU increasing from 0.8075 to 0.9775 s.
The repeat above showed a smaller increase. Mean retired instructions
increased by less than 0.3% in both series.
