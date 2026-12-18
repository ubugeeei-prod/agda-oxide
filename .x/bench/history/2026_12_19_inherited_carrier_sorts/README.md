# Reconcile inherited carrier levels before generalization

Release A (b146176c7) and B (the [change](../../../decisions/2623_inherited_carrier_sorts.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2500 and 1.0800 seconds
of user CPU. Maximum resident sizes were 202063872 and 202145792
bytes respectively. Other checks ran concurrently.

The control used less user CPU. On Equality's
`Tactic/By/Parametrised.agda` with both manifest roots and the same
options the [eight runs](parametrised.tsv) gave identical output.
Mean user CPU rose from 3.4925 to 3.6625 seconds and maximum resident
size from 468107264 to 470499328 bytes. Mean retired instruction counts
differed by less than 0.01%. Other tests ran concurrently.
