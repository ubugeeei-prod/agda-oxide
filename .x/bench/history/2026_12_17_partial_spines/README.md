# Reuse successful partial application comparisons

Compare the [previous path input driver](../2026_12_17_path_inputs/README.md)
(`base`) with the same driver using
[Partial_spines](../../../../agda-oxide/jit/eval/partial_spines.mli)
(`four`). Both start from the Cubical Woset Simulation root. Stop at
the same outer inspection, counting from the beginning of the module.
This measures a prefix of a private TrustedEval checker. The default
checker and RuntimeJIT are unchanged.

## Work through the same inspection

Use the median of three fresh single-worker processes per column,
with detailed counters and digest collection off. The step count
subtracts remaining module fuel from the starting allowance. The
process metrics include setup, imports, table construction, probes,
ordinary misses and reuse. See [runs.csv](runs.csv).

| Inspection | Metric | Base | Four | Change |
| ---: | --- | ---: | ---: | ---: |
| 40 | Module steps | 95,006,840 | 81,063,406 | −14.68% |
| 40 | Retired instructions | 169,669,201,228 | 150,701,933,517 | −11.18% |
| 40 | Allocated bytes | 23,704,444,744 | 20,624,402,784 | −12.99% |
| 40 | Peak RSS in bytes | 494,551,040 | 496,533,504 | +0.40% |
| 140 | Module steps | 544,290,288 | 388,268,800 | −28.67% |
| 140 | Retired instructions | 898,696,326,014 | 679,309,070,077 | −24.41% |
| 140 | Allocated bytes | 130,906,064,192 | 95,569,437,744 | −26.99% |
| 140 | Peak RSS in bytes | 1,628,815,360 | 1,668,104,192 | +2.41% |

The short runs are `bases1–3` and `fours1–3`. The long runs are
`base1–3` and `four1–3`. The table can keep up to 64 pairs of
spines per inspection alive. The number of nodes reachable through
the captured environments is input dependent. Peak RSS also varies
between processes. The increase of 39,288,832 bytes on the long prefix
does not measure the size of the table alone.

[All 139 intervals](inspections.csv) between consecutive inspection
entries took fewer steps. The two largest contributed 73,810,592
of the 156,021,488 steps saved and still cost 35.64% of the new prefix.

| Interval | Base steps | Four steps | Saved |
| --- | ---: | ---: | ---: |
| 90–91 | 109,727,274 | 69,964,219 | 39,763,055 |
| 130–131 | 102,474,673 | 68,427,136 | 34,047,537 |

Skipping the enclosing comparisons also reduced selected path openings
from 49,818 to 34,067 and Glue calls from 1,166,361 to 821,093.
These counts in [events.csv](events.csv) include displaced work.
Adding the previous specializations' savings again would double count it.

## Find the repeated reads

The [preceding trace](../2026_12_17_path_inputs/intervals.md)
identified expensive `ΣPathP` and `toPathP` reads at level 18.
`study` logs up to 4,096 partial comparisons costing at least
100,000 steps. `trace` raises the threshold to 500,000 to reach
the two later pairs. In `live` we compared the first pair's argument
graphs with the second pair's graphs on scratch state. The right
graphs first disagreed on two separate copies of `Nat 0`. Here are
the right-side `graph17` results. Counts include the graph walk.
The experimental syntax scan uses a separate budget.

| Graph check | toPathP | ΣPathP |
| --- | ---: | ---: |
| Original | Miss at 1,062 | Miss at 1,066 |
| Literal values | Match at 31,713 | Match at 33,085 |
| Read captures only | Miss at 486 | Miss at 490 |
| Both | Match at 4,360 | Match at 4,580 |

Comparing natural literals by value alone (`nat1–3`) saved zero
module steps, with median instructions +0.0945% and RSS +11.87%.
Both `ΣPathP` comparisons were solving. The `toPathP` calls ran in
different inspections (7,726 and 7,761 in `meter`). Neither pair
could be reused within a single read. Keep the original strict
graph test and look inside the calls.

In `meter`, search the last 128 costly successes on `nat`.
Require matching heads, levels, solution and retraction counts and
a previous completion before the current start. Give each argument
graph 65,536 ticks in a shadow state. Of 3,401 successful comparisons
costing at least 262,144 steps, 1,423 have a match and 636 share a
nonzero inspection ID with their match. Removing nested intervals
leaves 172 reads covering 117,765,532 steps. Requiring the same or
a shallower caller before removing nested intervals leaves 17,297,735
steps. This sample measures potential overlap. It omits shorter
reads and does not guard effects.

| Outermost repeated head | Reads | Steps covered |
| --- | ---: | ---: |
| `equivΠCod-snd-equiv-proof-fst-fst` | 135 | 93,030,375 |
| `equivImplicitΠCod-fst` | 23 | 12,201,573 |
| `fromPathP` | 6 | 9,187,000 |
| `funExtDep` | 8 | 3,346,584 |

## Choose a bounded table

The exploratory [trials](trials.csv) use a 16-bucket table.
`strict` and `pilot` (natural literals by value) agree on 204
hits with two entries per bucket, a 262,144-step threshold and
512 ticks per side. Lowering the threshold to 65,536 gives 2,169
hits. A threshold of 16,384 loses hits to eviction. At 4,096,
3,166,602 probes consume 67,841,863 ticks. Doubling the per-side
budget at 65,536 gives no additional hits.

Four entries per bucket give 2,518 hits on 12,271 pair probes.
Eight give 2,523 on 15,231 probes. Sixteen give 2,525 on 18,322.
Six saved another 46,573 module steps over four. Keep four to
bound the retained roots and probe count. The four-entry trial
observed 185 costly successes with changed effect counters. The
exploratory trials count these changes without vetoing them. Their
larger savings cannot justify adoption.

## Check the guarded driver

The [guarded runs](partials.csv) use the existing inspection with
an active field observer. Bypass solving, requests for replay and
nested observation. A costly read needs a positive witness with
unchanged effects. The table also checks the interpretation, pending
list, input lengths and depth. Use a non-forcing graph probe with
projection disabled. A hit pays for probes and one lookup tick.
Fuel and depth margins still gate reuse. This changes fuel consumption
and can change the outcome near a resource limit.

With two entries per bucket, the guarded version hits 1,835 times.
With four it hits 2,045 times. The latter considers 8,978,602 reads
and performs 12,391 individual graph checks consuming 1,611,078
steps, including misses. Of 5,406 costly successes, 5,253 supply
a witness before the table's own admission guards. Successful lookups
including their probes cost 668,694 ticks. These ticks overlap the
graph counter.

An initial two-entry audit stopped at its first hit. A nested
observer reset the shadow depth marker to its sentinel (20,000
against a bound of 282). Keep the assertion. In the single-worker
diagnostic process, suspend the trial hooks during replay, restore
them on return or exception and isolate the scratch state. The
aborted diagnostic has no performance row. The corrected
`fixedaudit` and `fouraudit` replayed all 1,835 and 2,045 hits,
respectively. Each ordinary comparison succeeded without requesting
solving. The checked solution counts, retractions, meta counts, pending
work, depth fields and flexible scrutinee agreed. Every measured
peak fit the propagated bound. Replay uses a fresh inspection and
can lose other reuse, so its 424,825,100 steps in `fouraudit` do
not predict the net saving.

All 3,720 inspection entries across 28 completed digest runs matched
the shared reference prefix on origin, solved count, retractions,
depth, body hash and rolling digest. The audit and `four140` also
agreed on opening counts and remaining fuel at each entry. At entry
140 both drivers had 69,010 metas and zero pending constraints.
These markers check alignment. Replay is a differential test in
TrustedEval. Neither establishes end-to-end refinement.

## Controls and budget limits

All three controls completed with byte-identical output at 100
million steps. The counter runs ending in `0` saw no partial offers.
Each ordinary run allocated 296 more bytes with the new driver.
The table reports medians of three ordinary runs per side.

| Cubical root | Runs | Instructions | Peak RSS |
| --- | --- | ---: | ---: |
| Data/Nat/Root | `bnat1–3`, `cnat1–3` | +0.0049% | −0.1358% |
| HITs/Sn/Multiplication | `bsn1–3`, `csn1–3` | −0.0218% | +0.0813% |
| HITs/SmashProduct/Hexagon | `bhex1–3`, `chex1–3` | +0.0056% | unchanged |

Without the inspection stop, both drivers exhausted 100 million and
600 million steps (status 3). At 100 million the pending counts
differed (33 and 45). At 600 million the candidate reused 3,152
reads and reached 61,375 openings against 62,224 in the baseline.
The 600 million runs took 987,135,578,987 and 1,043,958,811,437
instructions, respectively, with peak RSS of 1,621,852,160 and
1,685,307,392 bytes. These runs count events and spend the budget
on different work. The number of openings changes with reuse.

## Reproduce

Use macOS arm64, OxCaml 5.4.0+ox and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Rebuild `mask` from the
[previous recipe](../2026_12_17_path_inputs/README.md#reproduce)
as this experiment's `base`. Work on private copies. From the root
of the checkout use `git apply --no-index -p1 --directory="$TREE"`
for a relative scratch tree. Set `HERE` to this history directory.
Use the following for `four` on a fresh copy of `base`.

```sh
LIB=agda-oxide/jit/eval
for file in partial_spines.ml partial_spines.mli
do
  git show "027b4713:$LIB/$file" > "$TREE/$LIB/$file"
done
git apply --no-index -p1 --directory="$TREE" "$HERE/driver.patch"
```

[driver.patch](driver.patch) connects the read-only hook, uses
`peek_operand` in the private graph comparison and includes
the optional shadow replay. Replay temporarily switches off global
trial hooks. Run only in an isolated single-worker process.

* From `four`, apply [two.patch](two.patch) for `fixed`. From
  `fixed`, apply [original.patch](original.patch) for `candidate`.
  These differ only in the optional audit. To reproduce the aborted
  diagnostic, add `ORACLE17=on` to `candidate140` (status 70).
* From `base`, apply [study.patch](study.patch) for `study`, then
  [trace.patch](trace.patch) for `trace`, then [live.patch](live.patch)
  for `live`. In `graph17` the first four rows per head are the left
  graph, followed by the right graph. Bit 0 enables literal values and
  bit 1 selects read captures. Resolve head IDs using `cost17`.
* From `base`, apply [nat.patch](nat.patch) for `nat`, then
  [meter.patch](meter.patch) for `meter`. Count `seen17` and
  `match17` rows. In a match, columns 7 and 13 after the tag are
  the inspection IDs. For the union, take intervals from column 1
  minus column 4 to column 1, dropping intervals contained in another.
  Columns 8 and 14 give current and prior depth.
* From `base`, apply [strict.patch](strict.patch) for `strict`, then
  [pilot.patch](pilot.patch) for `pilot`. Use only the recorded
  parameter values in these exploratory drivers.

Use the [release build and invocation](../2026_12_17_argument_cost/README.md#reproduce)
with `TRIGGER=path`, `SEG` from the row and `LEFT`, `BOUNDS`,
`DROP` set to `on` for ordinary runs and `count` for `census`.
Set the nonempty columns from `flow` through `ways17` as uppercase
environment variables and leave empty ones unset. Inspection stops
exit with 79. Use the prior rules for `runs.csv` and `events.csv`.
Use the two `owner15` series from `base140` and `four140` for
`inspections.csv`. The first ten `hits17` counters give `trials.csv`
for the exploratory drivers and `partials.csv` for the guarded
drivers. A trial probe covers a pair. The guarded version counts each
graph separately. Trial tables count allocated arrays. Guarded owners
count inspection records, including those that never allocate slots.
