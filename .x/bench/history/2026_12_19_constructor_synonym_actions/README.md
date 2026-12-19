# Check a constructor synonym as an action subject

Release A (c585530f8) and B (the [change](../../../decisions/2657_constructor_synonym_actions.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7900 and 0.8000 seconds
of user CPU. Maximum resident sizes were 200769536 and 200753152
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0150
and 1.0025 seconds with peak resident sizes of 135348224 and 135249920 bytes.
