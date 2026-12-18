# Transport enclosing arguments used by record field lambdas

Release A (a16d808e0) and B (the [change](../../../decisions/2550_record_lambda_rewrite.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8975 and 0.9225 seconds
of user CPU. Maximum resident sizes were 198672384 and 198393856
bytes respectively. Other checks ran concurrently.
