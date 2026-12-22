# Erase the parameters introduced by a record constructor

Release A (d23ef7dce) and B (the [change](../../../decisions/3658_record_constructor_quantities.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5150 and 1.5225 seconds
of user CPU. Maximum resident sizes were 204668928 and 205111296
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.5525
and 2.5825 seconds with peak resident sizes of 285868032 and 286703616 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.0600 and 1.0750 seconds
with peak resident sizes of 204668928 and 204800000 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.0800 and 2.2225 seconds
with peak resident sizes of 285638656 and 286326784 bytes.

User CPU changed by 0.5% and 1.4% for Substitution, and by
1.2% and 6.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
