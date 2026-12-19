# Transport a constructor field over a pending index

Release A (7b6a7d6f2) and B (the [change](../../../decisions/2648_pending_index_transport.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8200 and 0.8200 seconds
of user CPU. Maximum resident sizes were 200835072 and 200785920
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0300
and 1.0225 seconds with peak resident sizes of 133627904 and 133398528 bytes.
