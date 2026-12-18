# Preserve closing bars around nested applications

Release A (95591909c) and B (the [change](../../../decisions/2519_nested_closing_bars.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7825 and 0.7975 seconds
of user CPU. Maximum resident sizes were 198934528 and 198918144
bytes respectively. Other checks ran concurrently.
