# Rank function instances with a pending carrier universe

Release A (832191450) and B (the [change](../../../decisions/2651_function_carrier_overlap.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0050 and 1.0350 seconds
of user CPU. Maximum resident sizes were 201228288 and 200900608
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.2350
and 1.2300 seconds with peak resident sizes of 134299648 and 135577600 bytes.
