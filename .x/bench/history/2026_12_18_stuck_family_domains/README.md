# Compare stuck type families at their argument domains

Release A (bc087ba87) and B (the [change](../../../decisions/2504_stuck_family_domains.md))
checked the [pinned Abstract Binding Trees](../../../fixtures/manifest.json) module
`src/Map.agda` with the Abstract Binding Trees and standard library include roots
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 1.0750 s and
1.1625 s of user CPU respectively. Maximum resident sizes were
191823872 and 191561728 bytes. These samples include host variation.
Other fixture checks ran concurrently.

The [initial series](initial.tsv) had the same output and mean user
CPU of 1.0775 and 1.1950 s. Both series show higher user CPU under
concurrent load. The change in mean instructions was below 0.3% in
each direction. The new telescope walk runs on a failed comparison.
