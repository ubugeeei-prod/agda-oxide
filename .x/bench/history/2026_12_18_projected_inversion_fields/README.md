# Recover projected fields in inverted data constructors

Release A (d2c8d4f43) and B (the [change](../../../decisions/2544_projected_inversion_fields.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2725 and 1.2000 seconds
of user CPU. Maximum resident sizes were 199065600 and 198819840
bytes respectively. Other checks ran concurrently.
