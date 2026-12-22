# Inspect inferred arguments of local consumers

Release A (78da1401a) and B (the [change](../../../decisions/3593_local_consumer_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6100 and 1.6125 seconds
of user CPU. Maximum resident sizes were 205029376 and 205094912
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.7875
and 2.8475 seconds with peak resident sizes of 276791296 and 276217856 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5925 and 1.6325 seconds
with peak resident sizes of 205160448 and 205176832 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9300 and 2.9050 seconds
with peak resident sizes of 275677184 and 276070400 bytes.

Mean user CPU grew by 0.16% and 2.15% on the first two controls.
In the repeat it grew by 2.51% and fell by 0.85% respectively. Other
work shared the machine. These results show no general speedup.

The [depth-17 Grove case](../../../../agda-oxide/semantics/elab/datatypes/termination_group_test.ml)
was also run as Grove.agda with the same options, no imports and
10,000 steps so both builds could finish. All [eight runs](grove.tsv)
checked seven definitions with identical output. Peak residency fell
from 60,932,096 to 44,056,576 bytes. Mean retired instructions fell
about 45%.

In single default-budget reference runs of TypeTopology's
`SyntheticHomotopyTheory/Circle/Induction.lagda` with the manifest
roots and OCAMLRUNPARAM=o=25, both exited 3 with resource exhaustion.
Peak RSS fell from 2,494,234,624 to 1,414,397,952 bytes while user CPU
rose from 94.53 to 105.00 seconds. The work reached before exhaustion
can differ.
