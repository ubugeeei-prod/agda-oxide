# Reuse expensive argument masks from completed groups

Release A (e1e58e757) and B (the [change](../../../decisions/3545_completed_polarity_masks.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5425 and 1.5825 seconds
of user CPU. Maximum resident sizes were 204521472 and 204914688
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.5050
and 2.4800 seconds with peak resident sizes of 277987328 and 278609920 bytes.

The previous reference check of the pinned TypeTopology module
`source/Ordinals/ArithmeticReflection.lagda` [exhausted the step
budget](../2026_12_22_alternating_polarity_applications/README.md).
With the same manifest roots, compact diagnostics, one job, default
limits and `OCAMLRUNPARAM=o=25`, B checked all 777 definitions. Its
single reference run took 56.34 seconds elapsed and 37.24 seconds of
user CPU, with 635,043,840 bytes peak RSS and 352,632,944,944 retired
instructions. The baseline did not complete, so this is a change in
outcome under the same budget.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9800 and 0.9625 seconds
with peak resident sizes of 204111872 and 204505088 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.8200 and 1.7975 seconds
with peak resident sizes of 277479424 and 277479424 bytes.
Both series overlapped package checks. Substitution was 0.0400 seconds
slower initially and 0.0175 seconds faster on repeat. Its peak rose by
393,216 bytes in each comparison. Function-universe's initial peak rose
by 622,592 bytes.
