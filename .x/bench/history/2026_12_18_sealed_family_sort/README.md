# Recover a sealed function sort from a local family

Release A (3f2fe6a0f) and B (the [change](../../../decisions/2557_sealed_family_sort.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9325 and 0.9100 seconds
of user CPU. Maximum resident sizes were 199344128 and 199917568
bytes respectively. Other checks ran concurrently.
