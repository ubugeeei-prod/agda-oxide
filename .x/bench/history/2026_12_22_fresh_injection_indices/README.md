# Retain a local call at a fresh constructor index

Release A (6966875ba) and B (the [change](../../../decisions/3527_fresh_injection_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5100 and 1.6300 seconds
of user CPU. Maximum resident sizes were 204570624 and 205488128
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9475
and 3.0400 seconds with peak resident sizes of 281378816 and 281346048 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3600 and 1.1925 seconds
with peak resident sizes of 204521472 and 204881920 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7525 and 1.7425 seconds
with peak resident sizes of 280576000 and 280576000 bytes.
The first comparisons took 0.1200 and 0.0925 more CPU seconds on B.
Both differences reversed on repeat. The Substitution peak increased
in both runs, by at most 917504 bytes. Other processes were active.
The controls establish no speedup.
