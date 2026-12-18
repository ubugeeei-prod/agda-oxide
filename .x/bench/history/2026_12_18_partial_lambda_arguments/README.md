# Compare partial definitions with lambda arguments during abstraction

Release A (bd053a143) and B (the [change](../../../decisions/2513_partial_lambda_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0550 and 1.0450 seconds
of user CPU. Maximum resident sizes were 198918144 and 199458816
bytes respectively. Other checks ran concurrently.
