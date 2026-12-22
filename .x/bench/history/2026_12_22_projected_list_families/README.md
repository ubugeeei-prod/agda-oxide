# Recover record arguments from a selected family

Release A (f49acabce) and B (the [change](../../../decisions/3548_projected_list_families.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9375 and 0.9325 seconds
of user CPU. Maximum resident sizes were 204046336 and 204029952
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7300
and 1.7475 seconds with peak resident sizes of 277413888 and 277463040 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9050 and 0.9000 seconds
with peak resident sizes of 203997184 and 204046336 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7025 and 1.7300 seconds
with peak resident sizes of 277463040 and 277495808 bytes.
Function-universe took more user CPU in both groups and the repeat
also increased peak memory for both modules. No speedup is claimed.
