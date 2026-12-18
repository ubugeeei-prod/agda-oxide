# Reject instance candidates with incompatible family heads

Release A (d9e2db272) and B (the [change](../../../decisions/2570_instance_family_heads.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0075 and 0.9150 seconds
of user CPU. Maximum resident sizes were 200228864 and 200491008
bytes respectively. Other checks ran concurrently.
