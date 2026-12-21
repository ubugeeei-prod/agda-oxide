# Infer a section level below a joined universe

Release A (4add07a90) and B (the [change](../../../decisions/3433_joined_section_levels.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2250 and 1.2175 seconds
of user CPU. Maximum resident sizes were 204242944 and 204603392
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8425
and 1.9400 seconds with peak resident sizes of 280592384 and 281722880 bytes.

The first series showed slower Function-universe and slightly higher
peak memory on both workloads. After the native tests, repeating
[Function-universe](function_universe_sequential.tsv) gave 1.7525 and
1.7375 s with 280313856 and 280444928 bytes. Repeating
[Substitution](substitution_sequential.tsv) gave 0.9300 and 1.0325 s
with 203964416 and 204554240 bytes, including a 1.32 s run of B.
A [third series](substitution_repeat.tsv) gave 0.9425 and 0.9325 s
with 203849728 and 203915264 bytes. All results agreed. Neither CPU
increase was consistent across series.
