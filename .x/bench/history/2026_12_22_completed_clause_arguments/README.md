# Bound termination scans of completed applications

With `63a1d71c2`, a monitored run of HoTT-Intro chapter 18
crossed 2.75 GB RSS during a 34 s run. A diagnostic build
traced the expansion of inferred arguments during termination
analysis of htpy-map-hom-slice-trunc-im-Set. Using the
existing bounded clause scan just on five-argument projections
reached the last declaration but still exceeded 4.9 GB RSS.
The final consumer takes thirteen arguments and contains the
same proof.

The release checked 322 definitions in each of four evaluators.
Reference took 61.15 s wall and 59.68 s user CPU at 2,513,879,040
bytes peak RSS. Agda 2.8.0 checked the same pinned source in
10.17 s wall using previously checked imports. The two stopped
runs provide no completion timings. The package step, depth and
input limits did not change.

Lint, 2,525 named cases and 30 module system HIR comparisons
passed. A universe-polymorphic dependent projection wraps a
mutual call in the new test. Agda with `--double-check` and
both releases accepted the decreasing version and rejected
the call on the original input. An additional pair of controls
checked a large proof and rejected a wrong index.

The [ABBA controls](controls.tsv) compare release builds
`tt415n` and `ht418n` with reference evaluation, one job,
compact diagnostics, default limits and `OCAMLRUNPARAM=o=25`.
All outputs matched. Iterative.Ordinals used 4.0% more user CPU
with nearly unchanged retired instructions. Bases retired
0.32% more instructions. The last two CPU timings were below
timer resolution.

| Control | Mean user s before | Mean user s after | Retired instructions | Peak RSS change in bytes |
| --- | ---: | ---: | ---: | ---: |
| Substitution | 1.740 | 1.730 | -0.50% | -344,064 |
| Function-universe | 3.255 | 3.100 | -4.24% | -3,473,408 |
| Bases | 2.765 | 2.770 | +0.32% | -163,840 |
| Iterative.Ordinals | 10.265 | 10.680 | -0.01% | +278,528 |
| Mutual projection | 0.000 | 0.000 | -0.17% | -16,384 |
| Non-decreasing call | 0.000 | 0.000 | +0.09% | -49,152 |
