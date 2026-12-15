# Share residual history across indexed alternatives

[Sampled history](../2026_12_15_sampled_history/README.md) left a
per-dispatch cost even between probes. Paying that cost separately
for every alternative would make a large collection of versions
expensive. [Shared accounting](../../../../agda-oxide/jit/eval/README.md#share-history-across-indexed-alternatives)
counts the common arrival once. A short circuit records the last
slot reached. The selector still has to identify at most one candidate
without walking the table.

## Isolate the cost of growing the index

The [fixture](dispatch_cost.ml) has 262,144 dispatches, one direct
saving per four and 64 nonempty phases. In the common population every
event reaches every slot. In the ordered population a saving ends
the dispatch at its winner. A miss reaches the end in both.
The final series records every slot and the group on their own
stride-256 schedules. The independent reference owns one stream per
slot plus a group stream. Both collectors report the same starts,
visits, probes, credits, projections and net price for every row.
Each pair of output files was compared byte for byte.

| Slots | Population | Per-slot visits summed | Separate instructions | Shared instructions | Ratio |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | common | 262,144 | 52,582,828 | 50,430,498 | 1.04× |
| 1 | ordered | 262,144 | 51,141,113 | 50,299,016 | 1.02× |
| 2 | common | 524,288 | 60,961,402 | 51,407,760 | 1.19× |
| 2 | ordered | 491,520 | 59,827,903 | 58,559,300 | 1.02× |
| 8 | common | 2,097,152 | 115,879,459 | 51,866,796 | 2.23× |
| 8 | ordered | 1,867,776 | 109,244,600 | 65,818,323 | 1.66× |
| 31 | common | 8,126,464 | 328,074,032 | 50,629,789 | 6.48× |
| 31 | ordered | 7,143,408 | 294,662,893 | 71,771,170 | 4.11× |
| 128 | common | 33,554,432 | 1,223,231,031 | 53,771,685 | 22.75× |
| 128 | ordered | 29,392,896 | 1,077,709,236 | 77,550,720 | 13.90× |
| 512 | common | 134,217,728 | 4,767,086,014 | 58,229,860 | 81.87× |
| 512 | ordered | 117,473,280 | 4,177,634,704 | 87,418,134 | 47.79× |

The [measurements](accounting.csv) give three fresh processes per
setting, with medians above. The counts include process startup, data
preparation, review and formatting all reports. Allocated bytes cover
the creation and review of the streams including reports. At 31 slots
the ordered case went from 5,272 to 4,632 bytes. At 512 slots it went
from 82,232 to 70,048 bytes. Both include the group result. The
hot calls have checked zero-allocation contracts. Preparation and
output still grow with the number of slots.

The first series (`slots`) omitted the extra group schedule. Ordered
accounting at one and two slots cost 49.68 and 56.73 million
instructions with sharing against 43.89 and 52.57 million independently.
Use the single-stream implementation for a single candidate. At
31 slots the same series already reduced median ordered instructions
by a factor of 4.07. Adding a group report to both implementations
gave 4.11 in the final series (`group`).

## Woset Simulation

Use the [same controlled prefix](../2026_12_15_sampled_history/README.md#measure-the-whole-prefix)
and earlier hooks. `off` disables Glue and transport, `peak` enables both.
The [indexed family reader](../../../../agda-oxide/jit/eval/projected_family.mli)
uses the right projection receiver's offset to select one of 31 shape
profiles. A direct fusion consumes the rest of the dispatch. All other
paths retain the full miss charge.

### Price the group separately

In [per-slot reports](positions.csv), the last slot saw 3,588,206 of
4,932,706 dispatches with earlier hooks off and 2,756,300 of 3,212,150
with them on. Independent counting visited 135,859,747 and 93,999,724
slots respectively in the active runs. A single global ordinal would
probe the wrong positions in later slots. The shared implementation
recovered the same reports as independent streams, including in the
probe-only runs where almost all dispatches reached the end.

At the [previous integer prices](../2026_12_15_residual_admission/README.md#two-decisions),
every slot considered as a stand-alone rule was withheld. Price the
whole index as another choice. Charge one lookup per dispatch and
reserve 32 units of setup per slot on every nonempty start, even for
unused profiles. A direct hit saves five units after its guard.
The group net is `6 × hits − reached − 992 × starts`. The independent
reference maintains an extra stream to check this price. The shared
version already has the group clock.

| Earlier | Starts | Reached | Census hits | Census net | Samples | Sample hits | Projected net range | Advice |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| off | 99 | 4,932,706 | 1,349,562 | +3,066,458 | 19,269 | 5,202 | +2,919,422 to +2,999,882 | Try |
| peak | 174 | 3,212,150 | 460,642 | −620,906 | 12,547 | 1,764 | −776,630 to −571,634 | Withhold |

The census and sparse group decisions agreed. The first census
exceeds both sample projections. The projections are heuristics.
The group offer and individual offers overlap. The prior permits a
trial and does not grant a conversion or establish an instruction gain.

### Whole-prefix work

The table uses median [process counts](runs.csv) from the final
series. `single` uses the previous one-profile census. `separate`
and `shared` use the same 31 active profiles with stride 256.
The `_probe` rows keep training but attempt the rule only when
scheduled. A slot or the group can request a probe. The single-profile
probe control uses the previous one stream at stride 256.

| Earlier | Mode | Instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| off | `single` | 173,253,991,352 | 28,130,660,336 | 426,049,536 |
| off | `separate` | 179,469,398,383 | 28,133,205,880 | 457,736,192 |
| off | `shared` | 173,457,218,754 | 28,133,188,496 | 457,179,136 |
| off | `single_probe` | 174,176,304,401 | 28,606,257,200 | 447,021,056 |
| off | `separate_probe` | 181,913,814,386 | 28,604,562,392 | 448,380,928 |
| off | `shared_probe` | 174,914,397,359 | 28,604,545,008 | 455,868,416 |
| peak | `single` | 160,466,326,278 | 25,389,410,216 | 464,257,024 |
| peak | `separate` | 164,432,677,212 | 25,391,582,144 | 452,804,608 |
| peak | `shared` | 160,082,633,335 | 25,391,564,936 | 456,867,840 |
| peak | `single_probe` | 160,385,168,185 | 25,552,931,112 | 444,874,752 |
| peak | `separate_probe` | 165,387,716,898 | 25,552,457,056 | 468,008,960 |
| peak | `shared_probe` | 160,749,910,134 | 25,552,439,848 | 454,656,000 |

With 31 active profiles sharing saved 3.35% and 2.65% of instructions
against independent recording. Probe-only differences were 3.85%
and 2.80%. The independent driver uses a lazy option per shape and
charges remaining slots on the fallback continuation. The shared
driver uses nullable profile references. The small allocation
difference includes those representation costs. The fixture above
isolates the counter algorithm.

Against the original single active profile the changes were +0.12%
and −0.24%, within the observed process variation. Separate training
also lost 6,792 and 5,695 fusions against the single profile. The
shared probe-only runs cost 0.42% and 0.23% more than the single
probe-only control. The new mechanism limits the cost of increasing
the number of candidates. These results leave the single profile
as a useful control for this workload.

### Differential checks

The [audit](audit.csv) ran the original comparison on every fusion
of the shared stride-256 driver. It checked the same fuel, depth,
replay, solver and activation state as the [first family audit](../2026_12_15_projected_family/README.md#coverage-and-differential-checks).
All 1,349,562 and 460,642 active fusions agreed. When inactive, taking
the union of probe positions increased fusions from 5,255 and 1,746
in the slot-only series to 10,481 and 3,611. All of these also agreed.
This extra work prevents the aggregate schedule from silently losing
unobserved positions.

All fixed-prefix processes spent 91,971,589 logical steps through
installation 68856 at origin 11459 with 64,459 solutions, 68,888 metas
and 32 pending entries. The integration runs on the updated frontend
spent 91,843,964 steps to the same point, with six fewer starts in
each setting. Fresh samples agreed with each new census. All prefix
runs deliberately exited 3. They provide offline evidence only.
Discard a stream from an interrupted check.

[Completed controls](controls.csv) used Woset, Subst and Hexagon
with earlier hooks enabled. All twelve processes returned 0, with
identical stdout per root. They ran once per setting. On Hexagon,
sharing changed instructions by +0.30% and allocation by −712 bytes
against independent streams. Treat these single observations as
correctness checks.

## Reproduction

Use the pinned OxCaml 5.4.0+ox switch. In a checkout of `15edcb8b`
build the native fixture. Repeat for the slot counts and order in
accounting.csv. Use `common` or `ordered` and `separate` or `shared`.
Compare standard output before interpreting the instruction counts.

```sh
dir=.x/bench/history/2026_12_15_shared_history
dune build --profile release "$dir/dispatch_cost.exe"
/usr/bin/time -lp "_build/default/$dir/dispatch_cost.exe" 31 ordered shared
```

For the initial slot-only fixture, apply [slot_cost.patch](slot_cost.patch)
to a disposable copy and use `agda-oxide/jit/eval` from `12023892`.
The final fixture prints one additional report for the group. Its
stderr fields give dispatches, the sum of per-slot visits and allocated
bytes. It uses the same price on all streams to compare accounting.

For Woset, follow the [previous setup](../2026_12_15_sampled_history/README.md#reproduction)
through `sample.patch` on the fixed `fc4db09c` archive. Use the Cubical
`f92da774` checkout. For the `slots` series take the EvalJIT directory
from `12023892` and apply [index.patch](index.patch). For the `group`
series use the EvalJIT directory from `15edcb8b`, applying index.patch
then [group.patch](group.patch). Build each version separately.

```sh
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
CUT=64459 TRIAL=peak ROUTING=shared ACTIVE=1 STRIDE=256 SEED=0 \
FAMILY=on RESIDUAL=off WIDTH=1024 SAVING=5 SETUP=32 /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 --eval-mode native \
  --diagnostics compact --max-steps 100000000 --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Set `TRIAL=off` for no earlier hooks. Select `ROUTING=shared` or
`separate` for the alternatives. Use `ACTIVE=0` for probe-only. The
single controls use `ROUTING=old` with stride 1 for the census or 256
for probing. Disabled uses `FAMILY=off STRIDE=0`. Use `CUT=0` and the
listed root paths for completed controls. Order is recorded within
each configuration. The two earlier-hook settings ran concurrently.
Some runs overlapped other builds or measurements. The last `stats`
field gives allocated bytes. Use retired instructions and maximum
resident set size from the process counters.

The verification processes use `FAMILY=count` or, for rows with
replay, `FAMILY=audit`. The four audit fields from outer reads through
replayed come from fields three through six of the `family` counters.
The remaining fields come from `aggregate`. The `slot` rows give
positions.csv after its first four columns. All independent per-slot
rows matched the shared rows, so the table keeps one copy. Stride 1
is the shared census.

For the integration rows apply the same three-way update as in the
previous setup, with the instrumented group driver, base `6c245808`
and frontend `12023892`. Replace the elaborator and parser directories
from that frontend too. Keep the EvalJIT directory from `15edcb8b`.
