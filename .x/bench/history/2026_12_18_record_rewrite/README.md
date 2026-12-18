# Match eta expansions of record variables during abstraction

Release A (dc12d9a77) and B (the [change](../../../decisions/2494_record_rewrite.md))
checked the [pinned Miller](../../../fixtures/manifest.json) module
`Unification/MetaRens.agda` with the Miller and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 1.7025 s and
1.6100 s of user CPU respectively. Maximum resident sizes were
254705664 and 255115264 bytes. These samples include host variation.
Other fixture checks ran concurrently.
