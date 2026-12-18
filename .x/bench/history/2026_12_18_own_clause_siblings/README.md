# Check the written constructor before specializing sibling cases

Release A (4f10e1efb) and B (the [change](../../../decisions/2541_own_clause_siblings.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9300 and 0.9600 seconds
of user CPU. Maximum resident sizes were 199426048 and 199098368
bytes respectively. Other checks ran concurrently.
