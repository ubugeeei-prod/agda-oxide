# Resolve trailing section holes from the qualified opening

Release A (1033b4281) and B (the [change](../../../decisions/2518_qualified_section_tail.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8850 and 0.8050 seconds
of user CPU. Maximum resident sizes were 199802880 and 199065600
bytes respectively. Other checks ran concurrently.
