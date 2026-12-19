# Project completed methods from inline record constructors

Release A (e53e67d8e) and B (the [change](../../../decisions/2646_inline_record_methods.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8050 and 0.8250 seconds
of user CPU. Maximum resident sizes were 200753152 and 200884224
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0175
and 1.0175 seconds with peak resident sizes of 133562368 and 133611520 bytes.
