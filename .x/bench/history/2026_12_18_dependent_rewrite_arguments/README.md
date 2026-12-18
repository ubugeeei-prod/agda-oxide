# Transport dependent arguments across successive local rewrites

Release A (313dcf7ea) and B (the [change](../../../decisions/2521_dependent_rewrite_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7800 and 0.7850 seconds
of user CPU. Maximum resident sizes were 198524928 and 198492160
bytes respectively. Other checks ran concurrently.
