# Keep rewritten proofs in nested with clauses

Release A (0374c8c29) and B (the [change](../../../decisions/2531_rewrite_branch_bindings.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9875 and 1.0300 seconds
of user CPU. Maximum resident sizes were 198410240 and 198606848
bytes respectively. Other checks ran concurrently.
