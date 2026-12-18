# Transport a captured proof into a rewritten with-expression

Release A (14e7e6630) and B (the [change](../../../decisions/2515_rewrite_with_scrutinees.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8175 and 0.8275 seconds
of user CPU. Maximum resident sizes were 198918144 and 198950912
bytes respectively. Other checks ran concurrently.
