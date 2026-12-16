# Compare the inputs selected by solved path arguments

The [previous experiment](../2026_12_17_argument_cost/README.md)
reused a source when the entire input environment matched. The new
[rule](../../../decisions/2340_path_inputs.md) uses the current
solutions of metavariables to identify which inputs matter. It runs
only in the private TrustedEval driver. The ordinary checker and
RuntimeJIT are unchanged.

## Cost through the same inspection

Each column is the median of three fresh single-worker processes in
[runs.csv](runs.csv), with counters, replay and digest disabled.
Retired instructions, allocation and peak RSS cover the whole process
including imports and setup. Steps cover the current module. Subtract
`fuel_left` from 120 million at entry 40 or 675 million at entry 140.
A deliberate stop immediately before the first eligible right opening
of the indicated inspection returns status 79.

| Entry | Variant | Instructions retired | Allocated bytes | Peak RSS bytes | Module steps |
| ---: | --- | ---: | ---: | ---: | ---: |
| 40 | Previous | 169,870,909,149 | 23,795,695,432 | 492,699,648 | 95,336,109 |
| 40 | Outer inputs | 169,382,967,150 | 23,722,068,912 | 499,400,704 | 95,069,959 |
| 40 | Analyze on lookup | 169,575,552,181 | 23,704,444,736 | 498,614,272 | 95,006,840 |
| 40 | Two plans and copy | 169,552,045,052 | 23,704,361,448 | 494,518,272 | 95,006,840 |
| 40 | Copy live inputs | 169,544,542,221 | 23,704,462,840 | 496,992,256 | 95,006,840 |
| 40 | Store mask on entry | 169,589,603,149 | 23,704,444,736 | 490,340,352 | 95,006,840 |
| 140 | Previous | 902,593,691,481 | 131,748,246,944 | 1,648,508,928 | 546,961,753 |
| 140 | Outer inputs | 899,572,371,192 | 131,072,622,176 | 1,719,107,584 | 544,799,117 |
| 140 | Analyze on lookup | 898,695,366,417 | 130,906,064,184 | 1,624,129,536 | 544,290,288 |
| 140 | Two plans and copy | 899,102,921,570 | 130,905,371,840 | 1,777,795,072 | 544,290,288 |
| 140 | Copy live inputs | 899,047,010,392 | 130,906,210,816 | 1,693,171,712 | 544,290,288 |
| 140 | Store mask on entry | 898,701,431,428 | 130,906,064,184 | 1,620,115,456 | 544,290,288 |

At entry 140, storing the mask reduced instructions by 0.4312%,
allocation by 0.6392%, peak RSS by 1.7224% and module work by
2,671,465 steps. At entry 40 the reductions were 0.1656%, 0.3835%,
0.4789% and 329,269 steps. The simpler outer-input key saved more
instructions at 40 but raised peak RSS at both stops.

Computing the mask at every lookup and storing it on installation
gave similar long instruction counts. Choose installation to limit
body analysis to costly observations. Only 632 general applications
ran to completion across 20,837 offers. The other variants copied
selected inputs on installation, with or without caching two plans.
Their long peak RSS increased by 7.84% and 2.71% respectively.
Peak RSS can vary between runs. The chosen key still retains the
outer list tail, including cells it does not compare.

## Where the previous rule missed

In [misses.csv](misses.csv) all 3,774 installations in `study140`
had 13 environment cells. Every syntactic read mask exhausted its
64-node allowance. There were 3,496 misses on an identical syntax
object with differing inputs (group 4), 139 without matching syntax
in a nonempty history (5) and 139 first installations (6).
Searching 64 installations instead of four changed no group.
Exact inputs, the bounded mask, comparing expressions after variable
substitution and structural syntax equality all found zero matches
(groups 0 through 3).

In `solution140`, compare with the same syntax among four entries
using the numerically smallest bit mask of differing cells. For 1,258
misses only slot 0 differed. For 626 it was slots 1 and 3 and for
another 626 it was 0, 1 and 3. In all three groups the newly evaluated
value was structurally equal to the earlier one. Only 730 of the
986 other comparisons agreed. Another 278 had no prior candidate.
Value comparison is diagnostic only.

The first sample in `solution40` called `≅→≡` with twelve outer
variables, two metas applied to all thirteen variables, and `v2`.
Two pairs of meta IDs selected the same `v5` and `v4`. The first
function body in `inner40` bound twelve arguments and passed three
solved metas and one variable to another function. The full syntax
walk visited 81 nodes and marked all twelve slots. The actual reads
were 11, 9, 8 and 7 after removing the fresh binder. Together with
the three surplus arguments this required outer positions
2, 4, 5, 8, 9, 10 and 12 in the original environment.
The implementation checks the shape and positions at runtime.

| General application rule | Run | Hits | Evaluations | Evaluation ticks |
| --- | --- | ---: | ---: | ---: |
| Same syntax and environment | `base140` | 17,063 | 3,774 | 3,070,169 |
| Ignore the fresh binder only | `site140` | 18,321 | 2,516 | 2,048,918 |
| Compare the selected positions across sites | `plain140` | 19,579 | 1,258 | 1,021,538 |
| Also follow reads through one body | `mask140` | 20,205 | 632 | 512,311 |

Projected sources stayed at 28,345 hits and 636 evaluations costing
508,464 ticks. In [events.csv](events.csv), earlier case hits fell
from 355,374 to 243,124 and projection hits from 26,062 to 5,197.
These rules overlap. Compare total work at equal outer inspections.

The [follow-up profile](intervals.md) measures the remaining point
applications and locates two long intervals between these inspections.

## Checks and limits

[All 140 entries](inspections.csv) agree on origin, solved count,
retractions, depth, body hash, rolling digest and opening count
between `base140` and `mask140`. The same markers matched in all
23 digest runs (2,120 rows, comparing the shared prefix). These
shallow hashes check alignment. At entry 140 both sides had 69,010
metas and zero pending constraints.

In [sources.csv](sources.csv), `audit140` replayed all 48,550 hits
among 49,818 offers. Ordinary evaluation with separate scratch agreed
on each returned value, the checked state fields and the depth peak.
On every hit the fuel balance differed because a lookup costs one
tick. Retain the observed price and depth as guards. This experiment
does not establish equivalence under tight budgets.

Without the inspection stop, Woset Simulation exhausted the step
budget with status 3 for both drivers. At 100 million steps the
opening count increased from 6,816 to 6,915. At 600 million it
increased from 61,512 to 62,224. In the latter single run peak RSS
rose from 1,670,430,720 to 1,752,072,192 bytes. Those runs reached
different points and include counters.

All three controls completed with status 0 and byte-identical
stdout. The candidate counter runs ending in `0` saw no source
offers. Compare three ordinary processes per side at 100 million.

| Cubical root | Runs | Instructions | Allocation | Peak RSS |
| --- | --- | ---: | ---: | ---: |
| Data/Nat/Root | `bnat1–3`, `cnat1–3` | −0.0811% | unchanged | −0.0240% |
| HITs/Sn/Multiplication | `bsn1–3`, `csn1–3` | −0.0489% | unchanged | −0.0858% |
| HITs/SmashProduct/Hexagon | `bhex1–3`, `chex1–3` | −0.0248% | unchanged | −0.9374% |

## Reproduce

Use macOS arm64, OxCaml 5.4.0+ox and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Build `candidate` from
the [previous recipe](../2026_12_17_argument_cost/README.md#reproduce)
as this experiment's `base`. Keep the scratch directory outside a
Git checkout when applying patches inside it. For a relative tree
inside the checkout, apply from the root with
`git apply --no-index -p1 --directory="$TREE"` throughout, including
when piping a Git diff. Keep separate copies of the named parents.
Only `agda-oxide/jit/eval/path_sources.ml` changes between builds
in the main comparison. The follow-up profile has its own patch.

* From `base`, apply [study.patch](study.patch) for `study`, then
  [solutions.patch](solutions.patch) for `solutions`.
* From `base`, apply [pilot.patch](pilot.patch) for `pilot` or
  [plain.patch](plain.patch) for `plain`.
* From `plain`, apply [inspect.patch](inspect.patch) for `inspect`,
  then [inner.patch](inner.patch) for `inner`. Alternatively, from
  `plain` apply [deep.patch](deep.patch) for `deep`, then
  [memo.patch](memo.patch) for `memo`.
* From `base`, use the following from the checkout for `mask`.
  Apply [capture.patch](capture.patch) to a copy for `capture`.

```sh
FILE=agda-oxide/jit/eval/path_sources.ml
git show "fa5cdf7e:$FILE" > "$TREE/$FILE"
```

Use the previous release build, command, roots, worker count,
`TRIGGER=path`, limit units and `SEG` settings. Set nonempty
columns from `flow` through `slots16` as uppercase environment
variables and leave empty ones unset. The columns of `runs.csv`,
`events.csv` and `sources.csv` use the previous extraction rules.
Use the two `owner15` series from `base140` and `mask140` for
`inspections.csv`. For `misses.csv`, read `miss16` counters 0–3
after the group. In `study`, use the counter at offset `4 + group` for
the 64-entry comparison. In `solutions`, the last two counters
of the four count physically identical and structurally equal
values. Group 14 collects other differences and 15 has no candidate.
