# Keep nested record arguments through rewrite chains

Release A (5aa5d1a48) and B (the [change](../../../decisions/2551_nested_record_rewrite_chain.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8150 and 0.8125 seconds
of user CPU. Maximum resident sizes were 198295552 and 198311936
bytes respectively. Other checks ran concurrently.
