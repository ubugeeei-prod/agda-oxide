# Transport a returned proof through a rewrite chain

Release A (6b3bc72bd) and B (the [change](../../../decisions/2545_return_rewrite_chain.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3250 and 1.3175 seconds
of user CPU. Maximum resident sizes were 198803456 and 199016448
bytes respectively. Other checks ran concurrently.
