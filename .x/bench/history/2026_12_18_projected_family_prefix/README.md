# Prune an eta-expanded projected function with an independent receiver

Release A (d640bade8) and B (the [change](../../../decisions/2536_projected_family_prefix.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2000 and 1.2125 seconds
of user CPU. Maximum resident sizes were 198721536 and 199999488
bytes respectively. Other checks ran concurrently.
