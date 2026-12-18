# Preserve structural descent through projections of applied variables

Release A (ae7cc4a01) and B (the [change](../../../decisions/2509_applied_record_descent.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0150 and 1.0500 seconds
of user CPU. Maximum resident sizes were 199688192 and 199671808
bytes respectively. Other checks ran concurrently.
