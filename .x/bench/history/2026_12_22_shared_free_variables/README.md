# Collect shared free variables once per binder depth

Release A (3f8d7e45d) and B (A with the [change](../../../decisions/3497_shared_free_variables.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0750 and 0.9075 seconds
of user CPU. Maximum resident sizes were 203718656 and 204111872
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2325
and 2.1475 seconds with peak resident sizes of 288849920 and 287916032 bytes.

For the [rename suite](rename.tsv), build A included the new test
and the parent implementation. Build B used the same test with the
change. Each fresh release process ran all 56 cases, including
a depth-24 shared application in both parts of a dependent function
type. Output was identical. Mean user CPU time fell from 0.6800 to
0.1875 seconds and mean retired instructions from 7.27 to 1.63 billion.
Peak RSS was 22118400 and 21774336 bytes respectively.

After native tests finished, repeated [Substitution](substitution_sequential.tsv)
averaged 0.8750 and 0.8650 seconds of user CPU. Peak RSS increased
from 203505664 to 204079104 bytes. The first A run includes a long
wall-clock interruption. [Function-universe](function_universe_sequential.tsv)
averaged 1.7100 seconds in both builds with peak RSS of 287227904
and 286900224 bytes. Each control produced identical output across
the eight repeated runs.
