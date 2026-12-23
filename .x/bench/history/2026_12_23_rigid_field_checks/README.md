# Reuse a completed rigid field check during settlement

Release A (d626ab5c3) and B (the [change](../../../decisions/3689_rigid_field_checks.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1800 and 1.1300 seconds
of user CPU. Maximum resident sizes were 204750848 and 205668352
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0325
and 2.0300 seconds with peak resident sizes of 288817152 and 289193984 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4325 and 1.4600 seconds
with peak resident sizes of 205651968 and 204587008 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8175 and 2.8625 seconds
with peak resident sizes of 289767424 and 289619968 bytes.

User CPU changed by -4.2% and 1.9% for Substitution, and by
-0.1% and 1.6% for Function-universe. These controls include
other activity on the host and establish no general speedup.
