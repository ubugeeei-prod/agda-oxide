# Infer closed instance evidence under a refined eta record

Release A (1829a3f90) and B (the [change](../../../decisions/2547_refined_instance_context.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9025 and 0.9050 seconds
of user CPU. Maximum resident sizes were 199409664 and 198672384
bytes respectively. Other checks ran concurrently.
