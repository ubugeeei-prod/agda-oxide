# Keep independent arguments when one eta field is refined

Release A (81a85193a) and B (the [change](../../../decisions/2549_refined_record_inverse.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0375 and 0.9900 seconds
of user CPU. Maximum resident sizes were 199639040 and 198541312
bytes respectively. Other checks ran concurrently.
