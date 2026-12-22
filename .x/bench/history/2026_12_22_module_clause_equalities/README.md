# Reflect direct equality goals after clause arguments

Release A (fd240f0c4) and B (the [change](../../../decisions/3604_module_clause_equalities.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6200 and 1.6000 seconds
of user CPU. Maximum resident sizes were 205144064 and 205094912
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8625
and 2.8700 seconds with peak resident sizes of 275939328 and 276234240 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5625 and 1.5375 seconds
with peak resident sizes of 205160448 and 205471744 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8175 and 2.8450 seconds
with peak resident sizes of 276234240 and 277086208 bytes.

User CPU changed by -1.2% and -1.6% for Substitution, and by
0.3% and 1.0% for Function-universe. These controls include
other activity on the host and establish no general speedup.
