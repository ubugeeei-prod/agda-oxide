# Prune unused applications of fields on rigid results

Release A (02018d05e) and B (the [change](../../../decisions/2630_applied_result_fields.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0975 and 0.9875 seconds
of user CPU. Maximum resident sizes were 200441856 and 200572928
bytes respectively. Other checks ran concurrently.
