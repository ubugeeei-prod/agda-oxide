# Close positivity cycles exposed by inferred arguments

Release A (7b24be14a) and B (the [change](../../../decisions/2493_positivity_dependencies.md))
checked the [pinned Miller](../../../fixtures/manifest.json) module
`Syntax/NbE/Properties.agda` with the Miller and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.8125 s and
0.8300 s of user CPU respectively. Maximum resident sizes were
152797184 and 152731648 bytes. These samples include host variation.
Other fixture checks ran concurrently.
