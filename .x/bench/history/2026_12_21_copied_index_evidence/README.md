# Infer arguments from the evidence after a copied index

Release A (8be04665a) and B (the [change](../../../decisions/2980_copied_index_evidence.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1575 and 1.0425 seconds
of user CPU. Maximum resident sizes were 202948608 and 202686464
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.9325
and 2.0225 seconds with peak resident sizes of 277004288 and 276037632 bytes.

The initial function-universe CPU increase coincided with other
builds. A repeat on [Substitution](substitution_repeat.tsv) gave
0.8900 and 0.8850 seconds and peak resident sizes of 202539008
and 202522624 bytes. The [function universe](function_universe_repeat.tsv)
again took slightly longer at 1.7725 and 1.7950 seconds, with peaks
of 275988480 and 275922944 bytes. All repeat outputs matched.
The small CPU regression warrants monitoring.
