# Keep colliding applications in large polarity walks

Release A (f2368927d) and B (the [change](../../../decisions/3544_alternating_polarity_applications.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4900 and 1.5175 seconds
of user CPU. Maximum resident sizes were 204685312 and 204636160
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8700
and 2.8550 seconds with peak resident sizes of 278200320 and 278659072 bytes.

For one reference run per release build on the pinned TypeTopology
`source/Ordinals/ArithmeticReflection.lagda`, use one job, compact
diagnostics, the manifest roots and `OCAMLRUNPARAM=o=25`. Both gave
the same resource failure at the default budget. User CPU rose from
28.42 to 47.88 seconds and peak resident size from 637,288,448 to
650,133,504 bytes. The two runs retired 412,029,382,540 and
459,656,767,514 instructions. This measures cost to exhaustion.
It does not establish an improvement in end-to-end time.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6375 and 1.6675 seconds
with peak resident sizes of 205012992 and 204816384 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9575 and 2.9900 seconds
with peak resident sizes of 278528000 and 277987328 bytes.
The repeat overlapped a diagnostic run. Substitution used 0.0275 and
0.0300 seconds more CPU. Function-universe used 0.0150 seconds less
CPU initially and 0.0325 seconds more on repeat. Its initial peak RSS
rose by 458,752 bytes.
