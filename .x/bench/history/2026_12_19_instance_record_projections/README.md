# Infer the two levels of a projected record argument

Release A (95e95bb1a) and B (the [change](../../../decisions/2639_instance_record_projections.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1025 and 1.1050 seconds
of user CPU. Maximum resident sizes were 200769536 and 201015296
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` under the same options with its manifest
root. All eight outputs matched. Mean user CPU times were 1.3575 and
1.2050 seconds with peak resident sizes of 134250496 and 132972544 bytes.
The runs overlapped other checks and do not establish a speedup.
