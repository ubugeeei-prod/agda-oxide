# Follow a refined record through a second with-clause

Release A (4720ca3c2) and B (the [change](../../../decisions/2909_refined_record_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1075 and 1.0300 seconds
of user CPU. Maximum resident sizes were 200572928 and 202604544
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0350
and 2.1050 seconds with peak resident sizes of 295272448 and 293044224 bytes.

Peak RSS rose by 2,031,616 bytes on Substitution. Its mean CPU fell.
Function-universe used 3.4% more user CPU while peak RSS fell and mean
retired instructions fell slightly. The first runs varied under concurrent
load. These samples do not establish a throughput improvement.
