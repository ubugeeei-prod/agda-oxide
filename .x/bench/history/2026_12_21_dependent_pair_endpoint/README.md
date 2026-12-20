# Solve a nested pair index against an earlier endpoint

Release A (815c8349f) and B (the [change](../../../decisions/2977_dependent_pair_endpoint.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2275 and 1.3025 seconds
of user CPU. Maximum resident sizes were 202620928 and 203063296
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1400
and 2.2175 seconds with peak resident sizes of 277463040 and 277528576 bytes.

The first series overlapped compilation. User CPU increased by 6.1%
and 3.6%, and peak RSS by 442,368 and 65,536 bytes. After compilation
the same binaries again produced identical output. Mean user CPU
for [Substitution](substitution_repeat.tsv) was 0.9000 versus 0.8975
seconds and for [Function-universe](function_universe_repeat.tsv)
1.8250 versus 1.8350. Neither repeat increased peak RSS. The first
series' larger timing differences did not persist.
