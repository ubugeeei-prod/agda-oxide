# Retain the free tail after matching a nullary constructor

Release A (3dca91e3e) and B (the [change](../../../decisions/2961_nullary_pair_head.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9650 and 0.9475 seconds
of user CPU. Maximum resident sizes were 201867264 and 201834496
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2100
and 2.0000 seconds with peak resident sizes of 271106048 and 269451264 bytes.

Neither control increased mean user time or peak residency. Both
builds had slower samples during concurrent compilation. Instruction
counts stayed close, so the timing difference is inconclusive.
