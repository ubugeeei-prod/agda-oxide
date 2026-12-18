# Infer a blocked family index from an explicit lambda

Release A (e5e1e512a) and B (the [change](../../../decisions/2569_lambda_family_index.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8125 and 0.8175 seconds
of user CPU. Maximum resident sizes were 199868416 and 199852032
bytes respectively. Other checks ran concurrently.
