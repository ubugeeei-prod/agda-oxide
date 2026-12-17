# Projecting nested record parameters

[Decision 2455](../../../decisions/2455_record_openings.md) gives the
selection rule, table lifetime and proof assumptions. Compare
retired instructions, allocations and module steps on a busy machine.
Each Woset process includes imports, instrumentation and exit in its
process counters. Steps only count the target module. A Glue image
is the result of one application to erased evidence during a face
comparison. Several images can belong to the same comparison.

## Cubical Woset Simulation

Stop on image 2,492 at origin 15,690. The following pair includes
the intervening elaborator changes. Each side has the same imports,
step limit and logging.

| Measure | mergedStock | mergedKept | Change |
| --- | ---: | ---: | ---: |
| Module steps | 1,110,697,402 | 928,207,007 | −16.430% |
| Steps inside images | 64,110,085 | 42,978,675 | −32.961% |
| Retired instructions | 1,376,960,900,455 | 1,305,324,150,203 | −5.203% |
| Allocated bytes | 229,125,766,936 | 210,144,498,240 | −8.284% |
| Peak RSS in bytes | 1,006,944,256 | 983,384,064 | −2.340% |

On the initial revision the step counts were identical to the
integrated pair. Instructions fell 5.160% and allocation fell 8.284%.
Peak RSS **rose** 1.848%. Each pair is a single observation. There
is no consistent reduction in peak memory.

From the return of image 1,108 through 2,492 the cost fell from
337,414,412 to 236,816,334 steps (−29.814%). Subtract the entry fuel
of each image from the return fuel of the preceding image to measure
[the gaps](gaps.csv). The [173 transitions](transitions.csv)
from the last left equivalence (E) to the first right side (R) in a
new comparison fell from 283,067,418 to 190,611,662 steps (−32.662%).
They still account for **80.49%** of the late interval. The same
136 transitions cost at least a million steps each in both runs. The R
applications themselves cost only 5,882 steps in total.

### Fixed budget

On the initial revision give both sides 1,400,000,000 steps.
The original (prior) completes 3,600 images. The retained build
(more) reaches the initial logging limit of 4,096 with 191,869,337
steps left. Extending the logger (extended) gives **5,256 images
(+46%)** before exhaustion. Both exhausted runs stop at origin
15,690 with 65,569 solves, 69,965 metas and eight pending constraints.
**Woset remains incomplete.** At these different stopping points
the longer trace takes 1.963% more process instructions, 0.024%
fewer allocated bytes and 3.371% more peak RSS. These figures also
include logging the extra images.

### Comparing results

All matched trials agree on every common image through 2,492,
including comparison, slot, level, face map, depth, solver state and
rolling digest. The digest mixes the input and output hashes. The two
fixed-budget runs agree through 3,600. The early stop at 4,096 agrees
with the extended run through 4,096. All 280 assignment samples per
run agree on non-cost fields. Hashes can collide. The observations
cover a prefix of one check.

See [process totals](runs.csv), [image extracts](images.csv) and
[assignment extracts](assignments.csv). Map entries are separated
by a vertical bar. Cumulative image steps and bytes stop at the last
return, even for a process that later exhausts fuel.

## Choosing what to share

The [previous samples](../2026_12_18_domain_lines/README.md)
located bound walks inside record openings between comparisons.
On stock, enable a [census](census.patch) after return 1,108.
At [each observation](scopes.csv) the enclosing solution stamp
is 65,568 and the current count is 65,569, with 4,332 retractions.
There are 4,347,980 fresh bound scopes and no opening hits.

[Opening counts](openings.csv) cover 10,030,424 calls and
94,254,154 steps in their bound walks. Of these, 2,521,634 calls
find the identical family among the previous 64 entries (15,787,598
steps), including 1,187,602 within four (8,653,986 steps). Among
misses, 3,132 match both body and environment by identity. Another
1,582,938 match only the body. Caching a whole result by body
would ignore different captured arguments.

Look for completed subtrees costing at least 64 steps in an
eight-way table of 4,096 buckets. Match physical identity, solve
count and retraction count across different openings. Count the
outermost repeated work only, less one visit per hit. The resulting
11,901,587 steps estimate overlap within these walks. Hits elsewhere
and the costs of maintaining a working table are separate.

For the census, exclude opens nested inside a measured bound walk.
Application counts can include nested opens, so avoid adding them
to the bound totals. Kind encodes 16 times the reuse mode, plus four
times the table state, plus the result tag. Modes 0 through 2 mean
reusable, changed solve count and other. States 0 through 3 mean
inactive, empty, four-slot and full. Tags 0 through 3 mean record,
other global, Pi and other. Row 63 is reserved for hits. Large walks
cost at least 256 steps.

### Which openings disappear

Compare lambda bodies in the same interval using the
[original](bodies.csv) and [retained](retained_bodies.csv) probes.
The number of openings falls from 10,030,424 to 7,727,754 (−22.96%).
Their bound walks fall from 94,254,154 to 50,234,879 steps (−46.70%).
These are inclusive measurements, so they cannot be added to the
gap savings.

On stock, two buckets (622419965 and 428064080) account for
2,194,648 openings and 40,637,363 bound steps. Their first samples
are Σ applications with three variables followed by a long lambda
application. Neither uses the shared identity environment. The
optimization acts upstream of those samples, where the evaluator
still has the original syntax in a shared environment. Both buckets
disappear. Two samples of Σ in the retained run (830211773 and
124909228) take two bound steps each.

The largest remaining bucket, 763908638, has 418,792 openings on
both sides. Its first sample applies a captured function to
`primIMin` of an outer variable and the point. Bound work barely
changes, from 18,613,056 to 18,610,982 steps. That is 37.05% of
remaining opening bound work. These keys are bounded hashes and can
merge different bodies. Inspect actual operands before choosing a
rule.

### Trials on the initial revision

| Trial | Steps saved vs stock | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| carry | 57,992,508 | +1.115% | +1.673% | −2.667% |
| small | 3,814,106 | −0.088% | −0.031% | −2.702% |
| late | 19,194,484 | −1.228% | −0.141% | −2.217% |
| source | 163,334,451 | −3.380% | −6.187% | +2.822% |
| early | 163,334,451 | −3.905% | −8.555% | −0.576% |
| dual | 182,490,395 | −4.672% | −6.326% | +2.891% |
| final | 182,490,395 | −5.160% | −8.284% | +1.848% |

- [Carry](carry.patch) attaches a previous table immediately on
  entering a new line. It costs extra instructions and allocation.
  [Late](late.patch) waits until the walker requests a full table.
  [Small](small.patch) changes late to share only the four-slot stage.
- [Source](source.patch) first opens the outer family and then
  reuses the selected type from its source. [Early](early.patch)
  selects that type before opening the family. The latter saves
  another 5,426,577,896 allocated bytes at the same step count.
- Dual combines source with [the compact table state](dual.patch).
  Final combines the early selection with the compact table, the
  comparison warmup guard and the existing 32-argument head check.
  Compared with early alone it spends 620,491,648 more allocated
  bytes and saves 17,274,839,837 more instructions. The individual
  step savings overlap.

## Completed controls

Use clean builds on the initial revision. All 30 runs exit zero
and standard output agrees byte for byte within each root. Compare
the separate medians of [three samples](controls.csv) per build.
The four small instruction increases limit the scope of the gain.

| Key | Root under Cubical | Instructions | Peak RSS |
| --- | --- | ---: | ---: |
| hex | HITs/SmashProduct/Hexagon | +0.066% | −0.645% |
| sn | HITs/Sn/Multiplication | +0.055% | −1.475% |
| nat | Data/Nat/Root | +0.152% | +0.175% |
| join | HITs/Join/Properties | +0.105% | +0.440% |
| poly | Algebra/Polynomials/UnivariateList/Base | −0.057% | +1.014% |

## Reproduction

Use the pinned OxCaml 5.4.0+ox on macOS arm64 with Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM`.
Use fresh trees for each variant.

- Initial stock is `cc08f71bd6a99b309e95ca63434bb93ae8221819`.
  Integrated stock is `5914dcf132233b5be12dd56a8150aa08d290819d`.
  To obtain final and mergedKept respectively, take
  `eval_fields.ml`, `eval_limits.ml`, `term_state.ml` and `term.mli`
  under `agda-oxide/semantics/core/{eval,term}` from
  `07a273b3e83d6ca39a3cd8a78ba1795e84822b65`.
- For Woset apply [assignment logging](../2026_12_17_woset_handlers/probe.patch),
  [observation](../2026_12_18_glue_readback/observe.patch),
  [return](../2026_12_18_glue_readback/after.patch) and
  [dense logging](../2026_12_18_level_visits/dense.patch) in order.
  For the separate trials apply the indicated patches to initial
  stock after dense logging. Apply small on top of late, and dual
  together with source.

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=2492 SOLVE23=65586 /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 \
  --eval-mode native --diagnostics compact --max-steps 1400000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

- For prior and more also apply
  [progress](../2026_12_18_identity_environments/progress.patch)
  and use `READ28=4096`. For extended apply [the longer logger](extended.patch)
  directly after dense logging on final and use `READ28=8192`.
  All Woset runs exit 3 at the requested cut or fuel limit. None
  reaches the quotation cap.
- For the census and body counts, start from dense logging and omit
  the timing wrapper. Apply census or [shape](shape.patch)
  separately on stock, and [post](post.patch) on final. Shape and
  post filter by origin, solve count and the corresponding fuel
  window between returns 1,108 and 2,492. Each uses
  `Hashtbl.hash_param 40 80 body + 1` and 8,192 buckets with up to
  24 further probes. No bucket overflowed. All three diagnostic
  runs match their corresponding build on all 2,492 image digests,
  states, return fuel values and 280 non-cost assignment samples.
  Exclude their process counters.
- For the controls use uninstrumented initial stock (base) and final
  (kept). Omit the probe variables, use 100,000,000 steps, substitute
  the listed root under Cubical and append `.agda`.
