# Infer a constant line over a sparse telescope

Release A (65c35c710) and B (the [change](../../../decisions/2638_sparse_reversed_lines.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7975 and 0.8050 seconds
of user CPU. Maximum resident sizes were 200654848 and 200572928
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` under the same options with its manifest
root. All eight outputs matched. Both averaged 1.0075 user seconds.
Peak resident sizes were 134381568 and 133873664 bytes. Mean retired
instructions rose from 14.856 to 14.866 billion.
