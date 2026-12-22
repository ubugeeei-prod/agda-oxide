# Retain mapped records in retractable local signatures

Release A (8e07a04b9) and B (the [change](../../../decisions/3541_mapped_local_records.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6450 and 1.6625 seconds
of user CPU. Maximum resident sizes were 204849152 and 204587008
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.5425
and 2.7775 seconds with peak resident sizes of 280018944 and 277741568 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5775 and 1.6200 seconds
with peak resident sizes of 204636160 and 204570624 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8775 and 2.8550 seconds
with peak resident sizes of 278675456 and 278790144 bytes.
The repeat overlapped a separate diagnostic check. Substitution was
slower by 0.0175 and 0.0425 seconds respectively. Function-universe
was 0.2350 seconds slower in the first comparison and 0.0225 seconds
faster in the second. No general speedup is inferred.
