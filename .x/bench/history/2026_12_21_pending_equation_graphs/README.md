# Compare deferred calls in completed equation graphs

Release A (9344f3db2) and B (the [change](../../../decisions/3407_pending_equation_graphs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8950 and 0.9100 seconds
of user CPU. Maximum resident sizes were 203833344 and 204242944
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8750
and 2.3200 seconds with peak resident sizes of 274219008 and 275628032 bytes.

Mean user CPU increased by 1.7% and 23.7% respectively in the first
series. In a sequential repeat after native testing, [Substitution](substitution_sequential.tsv)
averaged 1.1325 and 1.0300 seconds with peak resident sizes of
204390400 and 204242944 bytes. [Function-universe](function_universe_sequential.tsv)
averaged 2.0625 and 1.8600 seconds with peaks of 273956864 and
273612800 bytes. The eight outputs for each repeat agreed. Other
module checks were running and CPU results varied across runs.

With the same reference limits, one check of Equality's
`src/Erased/Level-2.agda` went from a resource diagnostic to success
with 1,691 definitions. The two runs used 46.69 and 42.21 seconds of
user CPU, peak resident sizes of 1605419008 and 1582563328 bytes and
587725608876 and 546338723542 retired instructions. These runs reached
different outcomes.
