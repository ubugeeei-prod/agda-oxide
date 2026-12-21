# Keep a bounded family level open for the body

Release A (9e9b47be7) and B (the [change](../../../decisions/3303_bounded_family_levels.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4275 and 1.3225 seconds
of user CPU. Maximum resident sizes were 202932224 and 203341824
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2850
and 2.2575 seconds with peak resident sizes of 273203200 and 274120704 bytes.

Concurrent runs varied widely in elapsed time. Mean retired instruction
counts changed by less than 0.2% in each workload. Peak resident sizes
increased by 400 KiB and 896 KiB respectively. These measurements do
not establish a speedup.
