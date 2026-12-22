# Protect completed erasure visits before sharing short openings

Release A (12b28c130) and B (the [change](../../../decisions/3675_earlier_erasure_buckets.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4175 and 1.3925 seconds
of user CPU. Maximum resident sizes were 205111296 and 205144064
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9250
and 2.9825 seconds with peak resident sizes of 285196288 and 290603008 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2925 and 1.3550 seconds
with peak resident sizes of 204668928 and 204947456 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.5025 and 2.5825 seconds
with peak resident sizes of 285917184 and 290996224 bytes.

User CPU changed by -1.8% and 4.8% for Substitution, and by
2.0% and 3.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
