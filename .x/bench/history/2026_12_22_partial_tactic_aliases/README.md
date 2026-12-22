# Keep checked arguments of partially applied tactic aliases

Release A (e15f05cde) and B (the [change](../../../decisions/3509_partial_tactic_aliases.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2325 and 1.2925 seconds
of user CPU. Maximum resident sizes were 204455936 and 204374016
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7700
and 1.9200 seconds with peak resident sizes of 277643264 and 278413312 bytes.

The first runs were slower for B on both controls. After the native
check finished, the [Substitution repeat](substitution_sequential.tsv)
averaged 0.8950 and 0.8900 seconds of user CPU and the
[Function-universe repeat](function_universe_sequential.tsv) averaged
1.7000 and 1.6950 seconds. All eight outputs per control matched.

For a macro workload, the [same order](extra.tsv) checked
standard-library-meta's `Tactic/Extra.agda` with its manifest roots.
All eight outputs matched at 81 definitions. Mean user CPU increased
from 3.2625 to 3.3800 seconds, including a final 3.67 second run.
Peak resident size rose from 354222080 to 355041280 bytes. Mean
retired instructions increased by 0.04%. No speedup is claimed.
