# Inspect completed applications before expanding quotient proofs

Release A (82c497680) and B (the [change](../../../decisions/3258_inspect_wide_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5125 and 1.4925 seconds
of user CPU. Maximum resident sizes were 202866688 and 202457088
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.7025
and 2.7250 seconds with peak resident sizes of 273809408 and 273285120 bytes.

Mean CPU fell 1.3% on Substitution and rose 0.8% on Function-universe.
Both peak resident sizes fell slightly. The CPU ranges overlap.
On UniMath's `foundation/cartesian-products-set-quotients.lagda.md`
with the pinned descriptor and the same check options, A exhausted
the step budget after 17.69 seconds of user CPU at 577699840 bytes
peak RSS. B checked all 25 definitions in 9.33 seconds at 535298048
bytes. The baseline did not finish, so this is a change in coverage.
