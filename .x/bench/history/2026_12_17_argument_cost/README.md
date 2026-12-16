# Reuse the expression supplying an interior path

The [previous driver](../2026_12_16_path_lifetime/README.md)
avoids some work after constructing arguments. For this
[TrustedEval experiment](../../../decisions/2339_path_sources.md)
the evaluator learns a costly path expression in one opening and
can skip the expression in later openings of the same inspection.
The current interval point, application, projection and conversion
remain live. The [driver](driver.patch) runs only in a private tree.
The default checker and RuntimeJIT are unchanged.

## Cost at the same outer inspection

Use the previous driver with the semantics updates through `18a49f03`
and the same stop mechanism on both sides. Compare three fresh
single-worker processes per variant in [runs.csv](runs.csv). Each
column is a separate median. Instructions, allocation and peak RSS
cover the process including imports and setup. Steps cover the
current module, calculated from its allowance minus remaining fuel.
All bytes are decimal.

| Entry | Variant | Instructions retired | Allocated bytes | Peak RSS bytes | Module steps |
| ---: | --- | ---: | ---: | ---: | ---: |
| 40 | Previous | 174,420,799,462 | 24,943,944,576 | 502,005,760 | 99,819,544 |
| 40 | Sources | 170,006,579,540 | 23,795,695,440 | 487,866,368 | 95,336,109 |
| 140 | Previous | 938,234,263,110 | 140,550,312,384 | 1,698,004,992 | 581,658,799 |
| 140 | Sources | 903,030,485,239 | 131,748,246,952 | 1,659,633,664 | 546,961,753 |

At entry 40 (`rms*`, `nms*`) the differences were −2.53% instructions,
−4.60% allocation, −2.82% peak RSS and −4,483,435 steps.
At entry 140 (`rml*`, `nml*`) they were −3.75% instructions,
−6.26% allocation, −2.26% peak RSS and −34,697,046 steps.
These runs disabled event counts, checksums and replay.
They stopped deliberately with status 79 before opening the
indicated inspection. None completed Woset Simulation.

An equal count of inner operations can be misleading. At opening
52,000, `rc` and `fca` shared the same sampled digest but stopped
at depths 46 and 36. Instead record the first eligible right opening
of each distinct inspection before evaluating its source.
[All 140 entries](inspections.csv) agreed on origin, solved count,
retractions, depth, input hash and rolling hash across `histr`,
`nc` and `na`. The rolling hash also includes the meta count.
These are shallow consistency checks. At entry 140 both sides
reported 69,010 metas and zero pending constraints. The number of
earlier openings rose from 49,498 to 49,818.

Without an inspection stop, both variants still exhausted resources
with status 3. At 100M steps, `bs` and `nd` recorded 6,173 and 6,816
openings. At 600M, `bc` and `ne` recorded 52,903 and 61,512.
The extra work reachable under the same step limit makes those
rows unsuitable for the cost comparison.

### Completed controls

The three control modules completed at 100M with status 0 and
byte-identical stdout. The diagnostic runs saw zero source offers.
Median differences for the previous and final drivers include
the startup cost of the unused probe.

| Root | Runs | Instructions | Allocation | Peak RSS |
| --- | --- | ---: | ---: | ---: |
| Data/Nat/Root | `rnat*`, `nnat1–3` | +0.0495% | +728 bytes | +0.1040% |
| HITs/Sn/Multiplication | `rsn*`, `nsn1–3` | +0.0048% | +728 bytes | +0.0604% |
| HITs/SmashProduct/Hexagon | `rhex*`, `nhex1–3` | −0.0206% | +728 bytes | −0.0239% |

## Where the arguments came from

In the first sampled opening of `ts`, a 938-step expression spent
732 steps evaluating the second field of a constructor. In the
600M [component probe](probes.csv) (`cc`), 52,902 such evaluations
with a variable first field cost at least 64 ticks each. They
accounted for 39,493,228 ticks and 1,109,532,552 minor words.
The application-first group added 7,475,827 inclusive ticks, some
of which can overlap. Counts include completed expressions only.

There were two reasons to move earlier.

* Searching for the constructed value in the returned graph ran
  out of the 512-visit allowance on all 417 variable-first samples.
  A 16,384-visit search found no such pointer on 26 sparser samples
  in `mc`. Neither test establishes that the argument was unused.
* Even a 4,096-step structural matcher found no identical input
  environment at the expensive variable-first site. Masking closure
  captures in `lc` did not help. In `ec`, moving before the path
  evaluation found 12,124 consecutive matches for ordinary applications
  and 10,579 for projected sources within the inspection. All matched
  keys took at most 96 comparison steps. This is a diagnostic matcher.
  The implementation compares only identities and bare rigid levels.

## Which observations pay

The first attempt (`pc`) found zero safe observations. It classified
11 of 18 stamps on each completed source as performance scratch.
Accounting also for record-line lookup misses in transport covered
the rest. Keep the underlying stamps for other observers. A lookup
that finds a line, a solution-instance access, a changed line count,
an unfinished observation or an unclassified effect prevents
publication. The caller owns the fixed inspection. Its hook selects
one outer expression, disarms before descending and discards all
entries when the inspection ends.

At 6,000 openings the earlier layout-sensitive key hit 3,852,
4,465, 5,311 and 5,311 times with 1, 2, 4 and 8 slots per kind
(`cs1` through `cs8`). Four was the smallest tested size at the
plateau. The final projected key stores the two operations and four
read values, allowing a new binder layout. General applications
retain the syntax and up to 32 ready inputs. Eight slots bound
the number of retained roots. Their transitive size can still vary.

Replaying the original debit in `csa` agreed on every checked value
and peak. On 3,608 of 5,311 hits the reference used a different
number of ticks. The changing scratch state affects the cost of a
bound walk. Use the observed price for admission and a fuel check,
then charge one tick for the lookup as in
[solution instances](../../../decisions/2290_solution_instances.md).
The prior cost is no guarantee about the next execution. A tight
budget can now reach a different point. An insufficient recorded
margin falls through once to the ordinary evaluator.

In the final [replay](sources.csv) (`na`), each hit also ran the
ordinary source in a checker copy with private scratch arrays and
fresh evaluation caches. The replay disabled the specialized hooks
and compared the value structurally, selected solver and observation
state, balanced depth and peak. The copy shares the fixed inputs.
There were 28,345 projected and 17,063 application hits out of
49,818 offers. All 45,408 replays agreed on the tested results and
peaks. They used 36,326,636 ticks against 45,408 lookup ticks.
This is a differential check on a prefix. The
[Agda specification](../../../../agda-oxide/jit/eval/path_sources.agda)
proves only the pure four-read law.

In the [event counts](events.csv), earlier case hits fell from
2,113,985 to 355,374 and projection hits from 933,252 to 26,062
(`histr` and `nc`). Reusing a parent can eliminate the chance to
reuse a child. Charge each comparison for the actual work on its
path. Adding the separate savings would overstate the gain.

### Separate the two kinds of source

The [isolated probes](groups.patch) bypass one kind before lookup.
At entry 40 use median instructions with diagnostic events disabled.
At entry 140 use the diagnostic counts and fuel. The two isolated
runs also agreed on all 140 shared inspection markers.

| Enabled | Short runs | Instructions at 40 | Long run | Hits at 140 | Steps saved at 140 |
| --- | --- | ---: | --- | ---: | ---: |
| Projected only | `ip1–3` | 171,913,518,466 | `ip0` | 28,163 | 22,324,325 |
| Other applications only | `ia1–3` | 172,939,980,120 | `ia0` | 17,063 | 12,071,244 |
| Both | `nms1–3` | 170,006,579,540 | `nc` | 45,408 | 34,697,046 |

Only the second group changed the opening count in isolation.
Enabling it also exposed 186 more projected offers, including 182
more hits. The combined step saving exceeded the sum of the two
isolated differences by 301,477. Keep the outer markers when
pricing a new source rule.

## Reproduce

Use macOS arm64, OxCaml 5.4.0+ox and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Start with
`head_candidate` from the [earlier recipe](../2026_12_16_path_lifetime/README.md#reproduce)
in a disposable `$TREE`. In the checkout set `$HERE` to the absolute
path of this directory. Form `base` with the newer semantics sources,
preserving the observation hooks in the two overlapping files.

```sh
A=agda-oxide/semantics/core/eval/eval_application.ml
M=agda-oxide/semantics/core/term/term.ml
git diff d6624a1a 18a49f03 -- agda-oxide/semantics ":!$A" ":!$M" |
  (cd "$TREE" && git apply --no-index -p1)
git show "18a49f03:$A" > "$TREE/$A"
git show "18a49f03:$M" > "$TREE/$M"
(cd "$TREE" && git apply --no-index -p1 "$HERE/merge.patch")
```

Take a separate copy of each named parent and use
`git apply --no-index -p1` inside it.

* From `base` apply [expression.patch](expression.patch) for `trace`,
  [components.patch](components.patch) for `census`,
  [entry.patch](entry.patch) for `entry`,
  [strict.patch](strict.patch) for `pilot` or
  [window.patch](window.patch) for `window`.
* Add [matching.patch](matching.patch) to `census` for `matching`.
  Add [live.patch](live.patch) to `matching` for `live`.
* From `window` apply [prices.patch](prices.patch) for `compare`.
  Add [captures.patch](captures.patch) to `compare` for `compact`
  and [markers.patch](markers.patch) to `compact` for `hist`.
* From `window` apply [inspection.patch](inspection.patch) for
  `histref`. For `candidate`, use a fresh copy of `histref` and
  run the following from the checkout. Add [groups.patch](groups.patch)
  to `candidate` for `isolated`.

```sh
LIB=agda-oxide/jit/eval
for file in path_sources.ml path_sources.mli
do
  git show "1e98249e:$LIB/$file" > "$TREE/$LIB/$file"
done
(cd "$TREE" && git apply --no-index -p1 "$HERE/driver.patch")
```

Use the [release build and command](../2026_12_16_projection_tails/README.md#reproduce)
with `TRIGGER=path`, a fresh process, one worker, native evaluation,
compact diagnostics and the row's limit multiplied by one million.
The root `sim` is `Cubical/Relation/Binary/Order/Woset/Simulation.agda`.
The other roots are in the controls table in order `nat`, `sn`, `hex`,
under `Cubical/` with extension `.agda`. Set `SEG` from the row and
`LEFT=on BOUNDS=on DROP=on` for ordinary runs. With `SEG=census`
use `LEFT=count BOUNDS=count DROP=count`. Set the optional columns
`flow` through `only15` as uppercase environment variables. Leave
empty fields unset.

* [runs.csv](runs.csv) takes retired instructions and peak RSS from
  `/usr/bin/time -lp`, allocation from the last `stats` field, and
  state from `end` or `finish15`. A zero checksum means hashing was
  disabled. `STOP15` counts completed openings. `INSPECT15` counts
  first entries. Only these private stops should return 79.
* [inspections.csv](inspections.csv) joins `owner15` from `histr`
  and `nc` by inspection number. Compare the shared columns and
  check `na` against `nc`. [events.csv](events.csv) takes the first
  five numeric `stats` fields, then `reuses` offsets 0, 2, 3, 7, 8.
* [probes.csv](probes.csv) takes the leading opening and inspection
  counts, then offsets 0–15 of each 48-counter `cost15` group and
  0–9 of each `matches15` group. The first three groups distinguish
  the first argument of a constructor. In `entry` the groups instead
  mean ordinary source, projected source and calls with at least ten
  arguments. `heavy` requires at least 64 ticks. Word counts use
  `Gc.minor_words` and may include probe work.
* [sources.csv](sources.csv) takes the first two 12-counter blocks
  of `source15`. Group by the outer application of a projection
  versus other applications. A witness means the driver allowed
  publication subject to the table guards. Replay counters apply
  only with `ORACLE=on`.
