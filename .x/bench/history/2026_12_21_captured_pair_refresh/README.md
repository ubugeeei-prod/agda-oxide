# Refresh captured pairs after splitting a constructor field

Release A (b8e84a189) and B (the [change](../../../decisions/2965_captured_pair_refresh.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2250 and 1.3300 seconds
of user CPU. Maximum resident sizes were 202833920 and 202293248
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1575
and 2.2750 seconds with peak resident sizes of 271220736 and 271319040 bytes.

The first series overlapped a parallel rebuild. Mean user CPU rose
by 8.6% and 5.4% respectively. The Equality peak rose by 98,304 bytes.
With the compiler idle and other checks running, identical outputs
in a second series gave mean user times of 1.1150 and 1.1225 seconds
for [Substitution](substitution_repeat.tsv) and 2.2225 and 2.1500 for
[Function-universe](function_universe_repeat.tsv). The latter peak
rose by 147,456 bytes. Mean instruction counts stayed within 0.1%
in both series. These timings do not establish a consistent slowdown.
