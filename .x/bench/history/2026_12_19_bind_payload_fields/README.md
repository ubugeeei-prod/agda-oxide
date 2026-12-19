# Recover the fields of a do binder after selecting bind

Release A (e7d431512) and B (the [change](../../../decisions/2650_bind_payload_fields.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8050 and 0.8075 seconds
of user CPU. Maximum resident sizes were 200769536 and 200720384
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0200
and 1.0100 seconds with peak resident sizes of 134004736 and 134004736 bytes.
