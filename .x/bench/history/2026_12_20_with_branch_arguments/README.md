# Refine enclosing evidence in separate with branches

Release A (c4e27eac9) and B (the [change](../../../decisions/2868_with_branch_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3600 and 1.3225 seconds
of user CPU. Maximum resident sizes were 202342400 and 202129408
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.4900
and 2.6100 seconds with peak resident sizes of 295141376 and 293978112 bytes.

Under concurrent load mean user CPU fell by 0.0375 seconds on
Substitution and rose by 0.1200 seconds on Function-universe. Both
peak resident sizes fell. Elapsed times varied widely, while mean
retired instructions differed by less than 0.2% on both controls.
