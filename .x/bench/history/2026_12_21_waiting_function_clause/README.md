# Retain quantity obligations on blocked function clauses

Release A (a24eebb77) and B (the [change](../../../decisions/3394_waiting_function_clause.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2600 and 1.1625 seconds
of user CPU. Maximum resident sizes were 204931072 and 204718080
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6025
and 2.7675 seconds with peak resident sizes of 273891328 and 275382272 bytes.

During concurrent builds mean CPU fell by 7.7% on Substitution and
rose by 6.4% on Function-universe. After the workspace checks the
[Substitution](substitution_sequential.tsv) and
[Function-universe](function_universe_sequential.tsv) repeats again
matched on output. Mean CPU changed from 0.9675 to 0.9425 and from
1.7950 to 1.7550 seconds. Peak RSS rose by 1,136 KiB on Substitution
and fell by 48 KiB on Function-universe. Other compilation overlapped
the repeats.
