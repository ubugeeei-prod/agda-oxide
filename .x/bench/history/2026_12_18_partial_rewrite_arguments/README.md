# Compare partial arguments during rewrite abstraction

Release A (483d476ef) and B (the [change](../../../decisions/2501_partial_rewrite_arguments.md))
checked the [pinned Abstract Binding Trees](../../../fixtures/manifest.json) module
`src/Renaming.agda` with the Abstract Binding Trees and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 1.2425 s and
1.2750 s of user CPU respectively. Maximum resident sizes were
192282624 and 192348160 bytes. These samples include host variation.
Other fixture checks ran concurrently.

The [first series](initial.tsv) had the same output and mean user CPU
of 0.9900 and 1.0675 s. Both series show a CPU time increase under
concurrent load. Mean retired instructions differed by less than 0.2%
in each series. The control uses the same production sources as
072844bfe, which added test registration after proof colocation.
