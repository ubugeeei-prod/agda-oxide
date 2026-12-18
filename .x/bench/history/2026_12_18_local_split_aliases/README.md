# Retry a local split when its index moves to a later helper

Release A (eb973ba57) and B (the [change](../../../decisions/2534_local_split_aliases.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7975 and 0.8075 seconds
of user CPU. Maximum resident sizes were 198508544 and 198918144
bytes respectively. Other checks ran concurrently.
