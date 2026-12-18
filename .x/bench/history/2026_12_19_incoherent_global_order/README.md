# Compare incoherent globals by declaration order within each module

Release A (040f05aa1) and B (the [change](../../../decisions/2632_incoherent_global_order.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9775 and 0.9475 seconds
of user CPU. Maximum resident sizes were 200736768 and 200474624
bytes respectively. Other checks ran concurrently.
