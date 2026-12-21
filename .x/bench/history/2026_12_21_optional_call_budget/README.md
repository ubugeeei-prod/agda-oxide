# Bound speculative argument comparisons

Release A (6d716f7ee) and B (the [change](../../../decisions/3359_optional_call_budget.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4625 and 1.3175 seconds
of user CPU. Maximum resident sizes were 205045760 and 205520896
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2950
and 2.3800 seconds with peak resident sizes of 274661376 and 274350080 bytes.

Mean CPU time decreased for Substitution and rose 3.7% for
Function-universe in the first runs. A concurrent
[Substitution repeat](substitution_repeat.tsv) averaged 1.0475 and 1.1050
seconds with peaks of 205520896 and 204783616 bytes. The
[Function-universe repeat](function_universe_repeat.tsv) averaged 1.9075
and 2.1825 seconds with peaks of 275038208 and 275628032 bytes.

After the build finished, we ran the two controls separately.
[Substitution](substitution_sequential.tsv) averaged 0.8750 and 0.8800
seconds with peaks of 203784192 and 203816960 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7225
and 1.7125 seconds with peaks of 272875520 and 272891904 bytes.
Outputs matched throughout. The loaded slowdowns were much larger than
the differences in the sequential runs. Both sequential peaks rose
slightly. The benefit is confined to avoiding unbounded speculation.
