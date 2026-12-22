# Reuse helper masks within a polarity walk

Release A (ff4bf3446) and B (the [change](../../../decisions/3543_forwarded_helper_masks.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2025 and 1.1625 seconds
of user CPU. Maximum resident sizes were 204603392 and 204816384
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.7700
and 2.6300 seconds with peak resident sizes of 279085056 and 279560192 bytes.

One reference check per build of TypeTopology's pinned
`source/Ordinals/ArithmeticReflection.lagda` used one job, compact
diagnostics, the manifest roots, `OCAMLRUNPARAM=o=25` and the default
step limit. Both exited with status 3 and the same resource diagnostic.
The recorded user CPU times were 67.12 and 28.42 seconds, with peak
resident sizes of 703,922,176 and 637,288,448 bytes. Retired instruction
counts were 654,811,002,057 and 412,029,382,540. Load differed between
runs and the failing checks may have reached different positions.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9450 and 0.9525 seconds
with peak resident sizes of 204767232 and 204832768 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.2525 and 2.0275 seconds
with peak resident sizes of 279166976 and 277495808 bytes.
A separate diagnostic run overlapped this repeat. Substitution was
0.0075 seconds slower in the repeat. Initial peak RSS rose by 212,992
bytes on Substitution and 475,136 bytes on Function-universe.
