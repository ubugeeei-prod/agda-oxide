# Check record literals after a family index becomes known

Release A (c014625f8) and B (the [change](../../../decisions/2565_indexed_record_literals.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8075 and 0.8025 seconds
of user CPU. Maximum resident sizes were 199901184 and 199819264
bytes respectively. Other checks ran concurrently.
