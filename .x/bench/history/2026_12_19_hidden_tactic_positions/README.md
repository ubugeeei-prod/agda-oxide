# Distinguish a hidden binder tactic from an unknown attribute

Release A (6a5855b1b) and B (the [change](../../../decisions/2653_hidden_tactic_positions.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8175 and 0.8175 seconds
of user CPU. Maximum resident sizes were 200687616 and 200720384
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0325
and 1.0175 seconds with peak resident sizes of 135299072 and 134791168 bytes.
