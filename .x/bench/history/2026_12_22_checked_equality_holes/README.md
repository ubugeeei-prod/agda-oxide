# Preserve checked equality endpoints for fresh macro holes

Release A (700b3f040) and B (the [change](../../../decisions/3605_checked_equality_holes.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5525 and 1.5400 seconds
of user CPU. Maximum resident sizes were 205422592 and 205258752
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9325
and 2.9250 seconds with peak resident sizes of 277020672 and 276594688 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2700 and 1.3600 seconds
with peak resident sizes of 205111296 and 205438976 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6225 and 2.6175 seconds
with peak resident sizes of 275775488 and 276840448 bytes.

User CPU changed by -0.8% and 7.1% for Substitution, and by
-0.3% and -0.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
