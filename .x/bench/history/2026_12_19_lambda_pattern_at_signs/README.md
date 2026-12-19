# Recognize parenthesized as-patterns in extended lambdas

Release A (72fc8e570) and B (the [change](../../../decisions/2641_lambda_pattern_at_signs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3075 and 1.3325 seconds
of user CPU. Maximum resident sizes were 201015296 and 201179136
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.5875
and 1.6000 seconds with peak resident sizes of 133152768 and 133005312 bytes.
