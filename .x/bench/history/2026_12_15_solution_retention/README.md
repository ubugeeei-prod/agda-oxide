# Two large pattern solutions in Woset Simulation

A sparse readback turned a 4.24 MiB value into a closed solution
reaching **267.09 MiB**. Sharing only atomic children of applications
reduced that graph to **206.05 MiB**. The median whole-process peak
RSS fell **12.31%** in three pairs with EvalJIT. One pair with both
EvalJIT hooks disabled also showed a drop of **11.26%**. These are
private experiments in ordinary readback. The checker is unchanged.

## Find the growing root

[Clearing the transport rings](../2026_12_15_eval_jit_retention/README.md)
reclaimed only a few KiB. Sampled [heap counts](heap.csv) after full
major collections instead show a large increase between two consecutive
samples, 4,096 transport prefix attempts apart.

| Attempt | Fuel left | Origin | Solved | Live words | Heap words |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,101,824 | 27,159,551 | 11456 | 64,490 | 14,980,822 | 46,301,134 |
| 1,105,920 | 25,334,873 | 11459 | 64,494 | 57,157,324 | 91,902,420 |

Live data grew 321.78 MiB at eight bytes per word. Both samples had
5,845 globals, 68,925 metas and 32 pending constraints. Across the
wider [root survey](roots.csv) from attempt 1,052,672 to 1,118,208,
the graph reachable from the meta array grew by 334.07 MiB, from
6,819,640 to 50,606,553 words. Globals stayed at 4,016,210 words.
The pending list grew from 73,653 to 76,840 words. Active lambda
reads grew from 125,473 to 1,095,270 words. These roots overlap.
The survey locates live heap growth but cannot explain the small
RSS differences between transport table policies.

## Follow the assignments

[Input and installation samples](solutions.csv) isolate two of the
four new solutions. Both metas were created at origin 11452 and
assigned at 11456 through `Rename.rename_pattern`. Each takes eight
parameters, below the dense width threshold of 32. Both installed
values are lambdas with empty environments.

| Meta | Input words | Original solution | Atomic children | Also share pairs |
| ---: | ---: | ---: | ---: | ---: |
| 68901 | 214,117 | 6,859,710 | 5,297,660 | 4,269,086 |
| 68902 | 555,702 | 35,007,950 | 27,007,600 | 21,734,941 |

Input sizes above are for the original run. Earlier solutions can
change later input sizes. Each cell measures a whole reachable graph
with `Obj.reachable_words` and can include shared blocks. Measure
the input after readback and the result after wrapping and evaluating
the solution, immediately before installing it. The tick column in
the CSV covers assignment through readback. Remaining fuel includes
the evaluation of the wrapped solution.

All trials use the existing sparse inverse with `Eval.Recent`. A
table local to one readback starts only after the 4,096-visit
countdown. Its 2,048 slots distinguish four tags and 512 low index
values. Reuse requires the full index and matching tag.

* [Broad sharing](broad.patch) builds shared variables, definitions,
  constructors and metas, including potential lambda bodies. Fuel
  first diverged at meta 68865 among the nine observed assignments.
  Readback took 46,846 ticks instead of 42,857. By the last install
  155,698 fewer steps remained. The largest solution shrank to
  24,193,110 words but the work changed.
* [Atomic children](children.patch) shares these leaves only when
  assembling an application in `rename_spine` or `rename_fields`.
  Each leaf is built before lookup. This reduces retained data with
  little change in cumulative allocation.
* [Pairs](pairs.patch) also shares applications used as children.
  A bounded hash selects one of 4,096 four-way buckets. Both children
  must match by physical identity. [Probe](probe.patch) lifts the
  search out of the capturing function and checks zero allocation.

Both children and pairs matched the original readback ticks and
remaining fuel at all nine observed installs. No separate graph
survey was made for the lifted probe.

## Whole-process work

[Comparison 1](totals.csv) ran original, children, children, original,
original, children. Report medians of three new processes per binary.

| Metric | Original | Atomic children | Change |
| --- | ---: | ---: | ---: |
| Retired instructions | 191,861,554,647 | 190,637,547,994 | −0.638% |
| Allocated bytes | 28,897,155,760 | 28,897,675,208 | +0.0018% |
| Peak resident bytes | 1,115,095,040 | 977,846,272 | −12.31% |

Comparison 2 records individual pilots. Pairs reduced peak RSS to
906,706,944 bytes but raised instructions to 194,871,578,253.
Lifting the probe recovered 488,490,616 allocated bytes. Its
194,404,680,531 instructions still exceed the original median.
Broad sharing changed prefix hits from 1,032,494 to 1,161,230 and
Glue hits from 164,791 to 164,545. Exclude it from equal-work claims.

Comparison 3 disabled both EvalJIT hooks. Atomic children reduced
instructions by 0.46% and peak RSS by 11.26% in one pair. The main
signal across both modes is lower peak residency. This trial does
not establish a general instruction saving or an asymptotic change.

All Woset Simulation processes exhausted 100M steps at origin 11459
with 64,495 solutions, 68,925 metas and 32 pending constraints.
Separate checks recomputed every transport hit for each variant.
Children, pairs and probe each had 1,032,494 hits and 8,229,103
charged ticks. On the [seven controls](../2026_12_15_eval_jit_warmup/README.md#fixed-budget-comparison),
children kept all tables cold. Three successful checks had identical
standard output and four exhausted checks matched all stop counters.
These checks leave the behavior of reopened solutions at other
limits open.

## Reproduction

Start from disposable archives of `8b49c17d`. Follow the
[private driver instructions](../2026_12_15_eval_jit_retention/README.md#reproduction)
for Cubical Woset Simulation on macOS arm64, OxCaml 5.4.0+ox, Dune
release and one native worker. Apply the four driver patches in
order without replacing the EvalJIT library. For the ordinary
readback trials add either broad or children. Apply pairs on top of
children, then optionally probe on top of pairs.

* For [heap and root samples](roots.patch) patch the original driver
  only. For [assignment samples](solutions.patch) patch each of the
  original, broad, children and pairs drivers separately. This probe
  caps output at 32 records and pairs input and solution by solved
  count, origin and meta. Run these diagnostics with `TRIAL=count`.
* Omit both observers for whole-process measurements. Use
  `TRIAL=peak` for comparisons 1 and 2 and `TRIAL=off` for 3.
  Measure instructions and resident bytes with `/usr/bin/time -lp`
  and allocated bytes from the driver. Prefix columns are from
  separate runs with `TRIAL=check` or `TRIAL=verify` for the
  original. Disabled hooks record zero. Exit 3 indicates resource
  exhaustion on this workload.
