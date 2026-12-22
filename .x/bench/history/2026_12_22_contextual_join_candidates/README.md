# Keep instance candidates waiting on contextual pair levels

Release A (447591aac) and B (the [change](../../../decisions/3538_contextual_join_candidates.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6325 and 1.6475 seconds
of user CPU. Maximum resident sizes were 204374016 and 204652544
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0475
and 3.0375 seconds with peak resident sizes of 279232512 and 278970368 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2800 and 1.2950 seconds
with peak resident sizes of 204423168 and 205340672 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.3425 and 2.4175 seconds
with peak resident sizes of 278937600 and 278560768 bytes.

Substitution took 0.0150 more CPU seconds in each comparison.
Function-universe took 0.0100 fewer seconds and then 0.0750 more.
Mean instruction counts changed by less than 0.1% and peak RSS by
less than 1 MiB in both sets. These runs do not show a general speedup.
