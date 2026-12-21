# Infer the function domain before checking a projected field

Release A (09744192b) and B (the [change](../../../decisions/3382_projected_record_input.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0900 and 1.1100 seconds
of user CPU. Maximum resident sizes were 204455936 and 204537856
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8150
and 2.0125 seconds with peak resident sizes of 272990208 and 273104896 bytes.

Mean CPU rose by 1.8% and 10.9% respectively, with a slow last
Function-universe sample. We repeated [Substitution](substitution_sequential.tsv)
and [Function-universe](function_universe_sequential.tsv) during verification.
The same outputs took 1.2200 vs 1.2925 and 1.7675 vs 1.7900 seconds of user
CPU. Peak RSS changed by −64 and +176 KiB. Mean instruction counts differed
by less than 0.2% in each comparison. The timing spread limits conclusions
about the CPU increases.
