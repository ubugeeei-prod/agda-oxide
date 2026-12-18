# Recover fieldless eta results under a pruned lambda

Release A (6cebf8272) and B (the [change](../../../decisions/2563_pruned_unit_bodies.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9250 and 0.9125 seconds
of user CPU. Maximum resident sizes were 200196096 and 200916992
bytes respectively. Other checks ran concurrently.
