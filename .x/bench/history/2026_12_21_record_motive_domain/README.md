# Wait for the carrier of a record pattern in a motive

Release A (7d3ee53c4) and B (the [change](../../../decisions/3367_record_motive_domain.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4800 and 1.5025 seconds
of user CPU. Maximum resident sizes were 204259328 and 204193792
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3650
and 2.6050 seconds with peak resident sizes of 275251200 and 276201472 bytes.

Both means rose under concurrent build load, by 1.5% and 10.1%.
After the build finished, we ran the controls one at a time.
[Substitution](substitution_sequential.tsv) averaged 0.9675 and 0.9525
seconds with the same 203849728 byte peak.
[Function-universe](function_universe_sequential.tsv) averaged 1.8100
and 1.7975 seconds with peaks of 273154048 and 274448384 bytes.
All outputs matched. Function-universe still had a larger resident
peak. The CPU increase did not recur in these runs.
