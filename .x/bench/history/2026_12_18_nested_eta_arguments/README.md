# Recognize expanded function arguments under eta contraction

Release A (1850f875a) and B (the [change](../../../decisions/2529_nested_eta_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8025 and 0.7975 seconds
of user CPU. Maximum resident sizes were 198262784 and 198295552
bytes respectively. Other checks ran concurrently.
