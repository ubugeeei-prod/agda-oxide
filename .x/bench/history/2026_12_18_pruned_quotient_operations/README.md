# Recover quotient operations after pruning section arguments

Release A (1e1558d87) and B (the [change](../../../decisions/2554_pruned_quotient_operations.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9450 and 0.9925 seconds
of user CPU. Maximum resident sizes were 200097792 and 199294976
bytes respectively. Other checks ran concurrently.

For a TypeTopology control the [same sequence](setoid.tsv) checked
`source/deprecated/EGroups/Setoid.lagda` with its manifest include root.
All eight outputs agreed on 25 definitions. Each run used 0.01 seconds
of user CPU at the timer's precision. Maximum resident sizes were
26,394,624 and 26,460,160 bytes. Neither control measures the incomplete
Groups.Free check.
