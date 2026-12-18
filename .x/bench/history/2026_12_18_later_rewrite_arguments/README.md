# Transport enclosing arguments used by later rewrite proofs

Release A (c66f9bd75) and B (the [change](../../../decisions/2530_later_rewrite_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9850 and 0.9875 seconds
of user CPU. Maximum resident sizes were 198524928 and 198361088
bytes respectively. Other checks ran concurrently.
