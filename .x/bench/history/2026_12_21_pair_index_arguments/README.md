# Keep both indices of a refined pair in scope

Release A (2f09806e0) and B (the [change](../../../decisions/2959_pair_index_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8650 and 0.8550 seconds
of user CPU. Maximum resident sizes were 201883648 and 201932800
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7550
and 1.7425 seconds with peak resident sizes of 268632064 and 268451840 bytes.

The first baseline run on each input took longer in wall time. CPU
times stayed close. The peak for Substitution rose by 49,152 bytes,
while the peak for Function-universe fell by 180,224 bytes. These
short runs do not establish a speedup.
