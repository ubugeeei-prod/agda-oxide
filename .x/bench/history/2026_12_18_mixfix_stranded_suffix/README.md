# Check for a stranded prefix delimiter after continuing an application

Release A (a01c3cac4) and B (the [change](../../../decisions/2537_mixfix_stranded_suffix.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9400 and 0.9525 seconds
of user CPU. Maximum resident sizes were 198770688 and 199245824
bytes respectively. Other checks ran concurrently.
