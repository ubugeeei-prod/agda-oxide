# Delay a field passed before its receiver

Release A (74403ada3) and B (the [change](../../../decisions/2659_overloaded_field_subjects.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9100 and 0.9575 seconds
of user CPU. Maximum resident sizes were 201097216 and 200916992
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.1775
and 1.1675 seconds with peak resident sizes of 135544832 and 135430144 bytes.
