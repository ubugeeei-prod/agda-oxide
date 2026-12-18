# Use record targets for pattern lambdas after instance insertion

Release A (2fb48aaf2) and B (the [change](../../../decisions/2636_instance_pattern_laws.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7900 and 0.7850 seconds
of user CPU. Maximum resident sizes were 200523776 and 200572928
bytes respectively. Other checks ran concurrently.
