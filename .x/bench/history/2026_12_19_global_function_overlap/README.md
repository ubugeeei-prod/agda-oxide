# Rank specialized global function eliminators

Release A (e3ef6d0e5) and B (the [change](../../../decisions/2654_global_function_overlap.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3075 and 1.3050 seconds
of user CPU. Maximum resident sizes were 201293824 and 201441280
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.5700
and 1.5325 seconds with peak resident sizes of 135069696 and 135806976 bytes.
