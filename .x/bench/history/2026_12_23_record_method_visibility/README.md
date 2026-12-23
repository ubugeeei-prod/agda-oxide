# Preserve module parameters when a record method comes first

Release A (5e7d11642) and B (the [change](../../../decisions/3720_record_method_visibility.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7700 and 1.7875 seconds
of user CPU. Maximum resident sizes were 204898304 and 204963840
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.4250
and 3.3275 seconds with peak resident sizes of 289226752 and 288374784 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6500 and 1.6150 seconds
with peak resident sizes of 204963840 and 204849152 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2350 and 3.2250 seconds
with peak resident sizes of 289767424 and 289423360 bytes.

User CPU changed by 1.0% and -2.1% for Substitution, and by
-2.8% and -0.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.
