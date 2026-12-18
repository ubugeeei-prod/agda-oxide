# Keep projected metavariables opaque during quotation

Release A (3cb2a2260) and B (the [change](../../../decisions/2573_withheld_projection_spines.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9375 and 1.0250 seconds
of user CPU. Maximum resident sizes were 200343552 and 200556544
bytes respectively. Other checks ran concurrently.

The control took 9.3% more user CPU on average, with individual runs
between 0.82 and 1.28 seconds. On Equality's `Tactic/By/Parametrised.agda`
using both manifest roots and the same options, the [eight runs](parametrised.tsv)
returned identical output. User CPU averaged 3.32 and 3.35 seconds and
peak resident sizes were both 463126528 bytes. The concurrent samples
do not separate this variation from contention.
