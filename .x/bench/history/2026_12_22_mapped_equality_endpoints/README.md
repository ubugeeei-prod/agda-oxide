# Infer the endpoints of mapped equalities before their proofs

Release A (db227a6b0) and B (the [change](../../../decisions/3480_mapped_equality_endpoints.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1875 and 1.0725 seconds
of user CPU. Maximum resident sizes were 204947456 and 203833344
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7975
and 1.8050 seconds with peak resident sizes of 284819456 and 285261824 bytes.

After the native test suite finished, [Substitution](substitution_sequential.tsv)
averaged 1.0175 and 1.1175 seconds with peak RSS of 203390976 and
204046336 bytes. [Function-universe](function_universe_sequential.tsv)
averaged 1.8725 and 1.8125 seconds with peak RSS of 286588928 and
286343168 bytes. All eight outputs matched for each module.
Package checks were still active. The second Substitution run was
9.8% slower on B despite slightly fewer retired instructions.
The direction reversed between runs for both controls.
