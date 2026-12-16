# Find a projection without walking its source again

[Decision](../../../decisions/2215_projection_guards.md) ·
[Runs](runs.csv) · [Locality](locality.csv) · [Dispatch](events.csv) ·
[Cell visits](walks.csv) · [Previous experiment](../2026_12_16_live_inputs/README.md)

## Which facts recur?

Keep the existing projected Glue path trigger and all earlier rules,
including the specialization of discarded calls and levels. Profile
each worker's 32-slot table separately. At 100M, 1,258,167 of 1,684,066
successful field plans were the very same plan as the preceding hit.
At 600M, 9,148,160 of 12,028,003 were. These counts use entry order
before any nested work.

Of 11,999,981 visits at 600M with a previous hit on the same plan,
**none** reused the whole environment by identity. A common tail
covered 50,601,149 of the 83,722,999 checked cells, and 8,264,604
records repeated. A record alone says nothing about the current
closures. Keep no value or environment in the projection table.
The [locality probe](meter.patch) holds references only in the
disposable profiling build. Exclude its allocation from comparisons.

## What the indices save

Consult up to two current slots before decoding a field call. Compare
the entire four-argument head by identity. A matching prepared source
recovers its global number and the last meta's slot in constant time.
On a miss, use the same bounded decoder as before. Keep all live guards
and the original projection. A successful lookup moves its slot to the
front once the guards pass. A replacement can put a new plan at a
recent index even before that plan's first hit. This explains the small
difference from the locality probe.

| Input | Field hits | First index | Second index | Full decodes left | Last argument nodes skipped |
| --- | ---: | ---: | ---: | ---: | ---: |
| Simulation 100M | 1,684,066 | 1,258,239 | 174,283 | 606,401 | 10,108,836 |
| Simulation 600M | 12,028,003 | 9,148,320 | 1,204,656 | 4,017,884 | 73,819,784 |
| Hexagon | 6,197 | 3,355 | 925 | 3,829 | 21,460 |
| Sn | 6,392 | 2,640 | 584 | 8,645 | 16,210 |
| Nat | 0 | 0 | 0 | 0 | 0 |

At 600M, the two indices covered 86.07% of hits and 72.04% of all
entries. Full decodes include cold, rejected and skipped sources.
For each shortcut the [counter build](counts.patch) decodes again
to check the saved global and meta, then counts the avoided argument
applications. The four outer applications are additional. The ready
prefix still costs O(width) on every hit. Bound the width by 32.

## Alternatives at 100M

* In `switch`, the median instructions dropped 0.180% with the first
  slot and 0.195% with two against `HINT=off`. The second recovered
  174,283 additional calls. Stop at two to limit checks on misses.
* In `decline` let skipped sources compete for the same indices.
  The count run recovered 113,321 skips but lost 129,711 hot matches
  against `switch` with two slots. Switching on the shortcut for such
  skips after paying for this policy saved 0.020% in that binary.
  Keep the indices for successful plans.
* The `work` probe counted 5,797,500 extra cell visits for adjacent
  calls and 1,409,915 for repeated maxima after checking readiness.
  The `paired` trial selects both cells during that walk. With both
  indices enabled its median changed by −0.011% against `switch`,
  comparable to variation between runs. Keep the simpler checks.

## Process costs

The `compare` executable contains both implementations. Each fresh
process chooses one when creating its table. Use three processes per
arm on each Simulation prefix and on Hexagon, one on Sn and Nat.
Take the medians of each metric independently. Include imports, table
allocation, all misses and execution. Exclude counters and audit runs.

| Simulation | Route | Retired instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| 100M | Old | 169,114,684,416 | 25,971,491,008 | 485,785,600 |
| 100M | Recent | 168,830,079,405 | 25,971,564,976 | 485,244,928 |
| 600M | Old | 977,363,206,740 | 159,243,733,688 | 1,811,447,808 |
| 600M | Recent | 975,882,682,344 | 159,244,184,056 | 1,809,235,968 |

The 600M pair saves 1,480,524,396 instructions for 450,368 additional
allocated bytes. Each table needs a wrapper with two indices. Each
prepared plan stores one more integer. This leaves the retained syntax
bound unchanged. The instruction reduction is modest because the
remaining checks and all semantic work still run.

As a cross-check compare the standalone `candidate` and `base` builds
with the same sampling counts except for a single 600M pair. The large
RSS difference on Hexagon and the peak increase on the long prefix
did not recur in the same-binary comparison. Their cause is unresolved.
The instruction variation on Nat with no projection hits is a reason
to be cautious about small control differences.

| Input | Same binary instructions | Same binary allocation | Same binary RSS | Separate builds instructions | Separate builds RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Simulation 100M | −0.168% | +73,968 B | −0.111% | −0.142% | −0.151% |
| Simulation 600M | −0.151% | +450,368 B | −0.122% | −0.157% | +3.519% |
| Hexagon | −0.004% | +1,568 B | −0.347% | −0.403% | −18.822% |
| Sn | +0.032% | +10,504 B | −0.116% | −0.007% | −0.360% |
| Nat | −0.075% | 0 B | −0.327% | +0.013% | +0.104% |

Repeat the same switch with checker changes through `fe432845` in
`combined`. One 100M pair used 0.24% fewer instructions and allocated
188,992 extra bytes. Peak RSS rose 0.72%. The Hexagon pair used 0.0035%
more instructions. Keep this workload separate.

## Correctness

The Simulation runs stop at their resource limit with exit 3.
At 100M the fixed checker's `(origin, solved, metas, pending)` was
`11570 64593 69007 33`, and at 600M it was `11452 64617 69007 0`.
The updated 100M checker ended at `11570 64592 69006 33`.
These observations do not establish completion of Simulation.
Hexagon, Sn and Nat completed with exit 0. Within each checker revision,
input and limit, all runs agreed on stdout, exit status, earlier rule
statistics and the stop tuple. The counter builds also agreed on field
events and earlier Glue decisions.

Audit the first eligible visit and every 997th thereafter. On the
fixed short prefix and controls 1,709 sampled hits matched ordinary
replay on a snapshot with the field hook disabled. For 358 declines
the observed state was unchanged. Compare the result on a hit, fuel,
depth, depth mark and both observer flags. The updated short prefix
also matched on 1,655 hits and 390 declines. The
[Agda model](../../../../agda-oxide/jit/eval/projection_inputs.agda)
checks the routing argument under its table and identity assumptions.
The [native tests](../../../../agda-oxide/jit/eval/projection_inputs_test.ml)
exercise the implementation, including replacement and invalidation.

## Reproduce

Follow the [prior recipe](../2026_12_16_live_inputs/README.md#reproduce)
through `base`, substituting `6efe7a50` for `8311180b` throughout,
including the semantics diff. Use the same pinned Cubical checkout,
OxCaml 5.4.0+ox on macOS arm64, and the same private release driver.
Use a fresh `TREE` outside the checkout. Set `HERE` to the absolute
path of this directory. Use `git apply --no-index -p1` inside `TREE`
for each trial patch.

* `meter` adds [meter.patch](meter.patch) to `base`.
* `candidate` replaces just `agda-oxide/jit/eval/projection_inputs.ml`
  in `base` with the version at `fe432845`. Keep the interface unchanged.
  Add [counts.patch](counts.patch) for `counts`.
* For `switch` add [switch.patch](switch.patch) to `candidate` instead.
  Derive `work`, `paired` and `decline` independently from `switch` with
  [work.patch](work.patch), [paired.patch](paired.patch) or
  [decline.patch](decline.patch).
* For `compare` compile the two exact implementations in one driver.
  Share the event type and select the table once at creation. From
  the checkout root, with `LAB` an empty temporary directory, use

```sh
f=agda-oxide/jit/eval/projection_inputs.ml
git show "6efe7a50:$f" > "$LAB/old.ml"
git show "fe432845:$f" > "$LAB/recent.ml"
{
  sed -n '/^type event = /p' "$LAB/old.ml"
  echo 'module Old = struct'
  sed 's/^type event = .*$//' "$LAB/old.ml"
  echo 'end'
  echo 'module Recent = struct'
  sed 's/^type event = .*$//' "$LAB/recent.ml"
  echo 'end'
  cat "$HERE/comparison.inc"
} > "$TREE/$f"
```

For `combined` also apply the semantics diff from `6efe7a50` to
`fe432845` to `compare`. Build and run each variant as before with
`TRIGGER=path`. Use the roots, limits and switches in [runs.csv](runs.csv).
Leave empty settings unset. Read allocation from the last `stats`
column and retired instructions and maximum RSS from `/usr/bin/time -lp`.
All profiling patches and environment switches belong to these
disposable builds.

The `visits` line starts with the seven locality totals. After the
unused eighth counter, the next three blocks of 16 report the nearest
matching plan, environment or both. Sum the first 1, 2, 4, 8 or 16
positions of each for [locality.csv](locality.csv). The final three
counts classify the plans. [walks.csv](walks.csv) uses the first nine
`guard_steps` counters. The first four `lookups` counters give matches
and widths. Only `counts` uses the actual last-slice length and reports
full decodes and their decoded widths in the next two columns. The
prototypes use the widest slice, and `decline` uses the last two
counters for direct skips.
