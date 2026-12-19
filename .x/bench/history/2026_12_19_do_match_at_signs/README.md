# Recognize named patterns before a do bind arrow

Release A (068fc29b0) and B (the [change](../../../decisions/2640_do_match_at_signs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7950 and 0.7975 seconds
of user CPU. Maximum resident sizes were 200458240 and 200556544
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0075
and 0.9975 seconds with peak resident sizes of 132775936 and 132874240 bytes.
