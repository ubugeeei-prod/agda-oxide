# Compute locally opened fields in abstract signatures

Release A (f43defc97) and B (the [change](../../../decisions/2492_opened_fields.md))
checked the [pinned Miller](../../../fixtures/manifest.json) module
`Syntax/NbE/Properties.agda` with the Miller and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.8800 s and
0.8800 s of user CPU respectively. Maximum resident sizes were
152862720 and 152551424 bytes. These samples include host variation.
Other fixture checks ran concurrently.
