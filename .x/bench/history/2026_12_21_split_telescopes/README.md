# Retain completed calls while refining ordinary function targets

Release A (95e18df3d) and B (the [change](../../../decisions/3292_split_telescopes.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2150 and 1.1000 seconds
of user CPU. Maximum resident sizes were 202326016 and 202457088
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2775
and 2.1150 seconds with peak resident sizes of 274857984 and 273235968 bytes.

[Substitution](substitution_repeat.tsv) repeated at 1.3100 vs
1.1825 s user (peaks 202293248 vs 203390976 bytes).
[Function-universe](function_universe_repeat.tsv) repeated at
2.1925 vs 2.2300 s (+1.7%, peaks 275447808 vs 274776064 bytes).
The outputs matched. Instruction counts moved by +0.20% and -0.17%
respectively on the repeat. Concurrent load makes the CPU comparison
noisy.

Use the top-level split from clauses_proof_elimination_test.ml with
depth 16, module Test in Test.agda and only the --without-K option.
Agda 2.8.0 accepted this example with double checking. All processes
reported eight definitions with default limits, compact diagnostics,
one job and reference evaluation. The [first batch](split.tsv) included
a 7.10 s wall outlier for B with user CPU below timer precision.
[Repeating](split_repeat.tsv) gave 0.44–0.47 s vs 0.01–0.02 s wall,
7019814424 vs 109330441 mean retired instructions and 103137280 vs
17154048 peak resident bytes.
