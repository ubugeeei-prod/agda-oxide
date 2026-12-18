# Check record eligibility before inverting an applied sibling

Release A (044d26fe8) and B (the [change](../../../decisions/2535_sibling_field_eligibility.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1500 and 1.2050 seconds
of user CPU. Maximum resident sizes were 199606272 and 198934528
bytes respectively. Other checks ran concurrently.
