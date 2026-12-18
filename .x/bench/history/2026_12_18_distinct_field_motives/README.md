# Infer a motive from a distinct projected field

Release A (93b1f1704) and B (the [change](../../../decisions/2533_distinct_field_motives.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0100 and 1.0525 seconds
of user CPU. Maximum resident sizes were 199327744 and 198836224
bytes respectively. Other checks ran concurrently.
