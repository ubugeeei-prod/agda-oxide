# Wait for record patterns after erased inputs or other patterns

Release A (0ad05fba9) and B (the [change](../../../decisions/3380_erased_record_pattern_prefix.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8700 and 0.8675 seconds
of user CPU. Maximum resident sizes were 204193792 and 203997184
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7375
and 1.8175 seconds with peak resident sizes of 272859136 and 273891328 bytes.

The first Function-universe run used 4.6% more CPU time with nearly
identical mean instruction counts and 1.0 MiB higher peak RSS. A previous
prototype allocated the recursive helpers before matching the lambda
and showed about 7 MB higher peak RSS on an earlier base. This version
keeps them inside the matching branch.

During the workspace checks we repeated [Substitution](substitution_sequential.tsv)
and [Function-universe](function_universe_sequential.tsv) in the same order.
Outputs matched again. Mean CPU changed from 1.045 to 0.975 seconds and
from 2.1725 to 2.1825 seconds respectively. Peak RSS decreased by 192 KiB
on both. Timing varied considerably with concurrent builds.
