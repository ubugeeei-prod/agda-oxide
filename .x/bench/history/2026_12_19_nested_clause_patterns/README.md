# Recognize names inside explicit constructor patterns

Release A (3eff2dc08) and B (the [change](../../../decisions/2652_nested_clause_patterns.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9175 and 0.8575 seconds
of user CPU. Maximum resident sizes were 200916992 and 201998336
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.1475
and 1.0450 seconds with peak resident sizes of 135643136 and 135331840 bytes.
