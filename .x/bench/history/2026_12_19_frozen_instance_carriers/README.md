# Resume instance collection after generalization

Release A (cd9ad1cf8) and B (the [change](../../../decisions/2656_frozen_instance_carriers.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7875 and 0.8000 seconds
of user CPU. Maximum resident sizes were 200720384 and 200769536
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0075
and 1.0050 seconds with peak resident sizes of 135233536 and 135282688 bytes.
