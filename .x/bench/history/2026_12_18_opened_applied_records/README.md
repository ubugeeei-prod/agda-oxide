# Track locally opened fields of applied variables

Release A (69358bec5) and B (the [change](../../../decisions/2510_opened_applied_records.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7775 and 0.7700 seconds
of user CPU. Maximum resident sizes were 200491008 and 198918144
bytes respectively. Other checks ran concurrently.
