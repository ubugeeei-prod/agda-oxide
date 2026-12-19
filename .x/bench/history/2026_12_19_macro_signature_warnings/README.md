# Recognize macro blocks with function signatures

Release A (4971ed53c) and B (the [change](../../../decisions/2643_macro_signature_warnings.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8175 and 0.8225 seconds
of user CPU. Maximum resident sizes were 200540160 and 200572928
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0250
and 1.0175 seconds with peak resident sizes of 132792320 and 132939776 bytes.
