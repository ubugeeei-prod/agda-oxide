# Keep erased parameters in inferred lambda domains

Release A (73b444e6d) and B (the [change](../../../decisions/3376_inferred_lambda_domain_scope.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8850 and 0.8950 seconds
of user CPU. Maximum resident sizes were 203997184 and 203964416
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7850
and 1.7900 seconds with peak resident sizes of 274841600 and 275660800 bytes.

Mean user CPU time rose 1.1% for Substitution and 0.3% for
Function-universe. The latter peak rose by 819200 bytes. Mean
instruction counts fell by less than 0.1% on both controls.
The correction concerns the scope of inferred types.
