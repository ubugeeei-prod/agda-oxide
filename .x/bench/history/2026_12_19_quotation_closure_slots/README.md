# Check only captured slots for withheld syntax

Release A (e6a13e596) and B (the [change](../../../decisions/2572_quotation_closure_slots.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8375 and 0.8600 seconds
of user CPU. Maximum resident sizes were 200130560 and 200114176
bytes respectively. Other checks ran concurrently.

The control used 2.7% more user CPU. On Equality's
`Tactic/By/Parametrised.agda` with the same options and its two manifest
roots, the [eight runs](parametrised.tsv) produced identical output and
averaged 3.2625 and 3.2250 seconds of user CPU. Peak resident sizes were
463060992 and 462995456 bytes. These concurrent timings do not establish
a speedup.
