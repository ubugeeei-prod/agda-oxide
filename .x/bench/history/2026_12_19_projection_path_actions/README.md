# Keep path actions for projections and constructor sections

Release A (294835305 with the macro warning change) and B (the [change](../../../decisions/2645_projection_path_actions.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7925 and 0.8050 seconds
of user CPU. Maximum resident sizes were 200769536 and 200900608
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0075
and 1.0050 seconds with peak resident sizes of 133758976 and 133529600 bytes.
