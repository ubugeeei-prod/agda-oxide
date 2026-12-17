# Sharing a Glue domain with a dependent result

[Decision 2452](../../../decisions/2452_domain_lines.md) records the
binding rule, bounds, proof assumptions and ownership. The measurements
use evaluator steps for progress and retired instructions for process
work. Each Woset measurement starts a fresh release process. Process
counters include imports, probes and exit. Module steps exclude imports.
The machine also runs other workloads.

## Cubical Woset Simulation

Compare the same integrated elaborator before and after the change.
Stop on the return of Glue image 2,492 at origin 15,690. A single
comparison can apply several arguments to erased evidence on several
faces. Each such application returns one image.

| Metric | Original | Retained | Change |
| --- | ---: | ---: | ---: |
| Module steps | 1,116,588,923 | 1,110,697,402 | −0.528% |
| Steps inside images | 64,761,544 | 64,110,085 | −1.006% |
| Retired instructions | 1,403,659,628,796 | 1,376,971,113,482 | −1.901% |
| Cumulative allocated bytes | 230,961,686,000 | 229,125,777,000 | −0.795% |
| Peak RSS in bytes | 1,319,370,752 | 1,005,682,688 | −23.776% |

These are single observations. The initial pair also saved 6,032,566
steps, 1.972% of instructions and 1,909,293,616 allocated bytes.
Its peak RSS fell 26.665%. Changes in the elaborator moved the solve
count at the cut from 65,585 to 65,569. Keep the comparisons within
each revision. Neither run establishes a general bound on peak memory.

### Where the saving ends

The integrated pair first differs in steps at image 25. At image 32
the saving is 5,947,622 steps. The net saving at 2,492 is 5,891,521,
including 651,459 inside the images. After image 1,108 the next
1,384 returns cost exactly 337,414,412 steps in both builds.

[Between images](gaps.csv), subtract the entry fuel of the next
application from the return fuel of the preceding one. The
[173 changes of comparison](transitions.csv) from the left equivalence
(E) to the next right side (R) account for 283,067,418 steps, **83.89%**
of this late interval. The R applications themselves cost 51 steps
each. In 136 of the 173 gaps the cost reaches a million steps. This
localizes work outside the image hook. The gap can include conversion
of the equivalences, the surrounding traversal and preparation of the
next comparison. The counts do not distinguish those operations.

### Separating the work between comparisons

In a separate run of mergedKept, record fuel after the last image,
on return from the face walk, just before and after checking the next
Glue prefix, on selecting its face maps and on entry to its first
image. These points occur in order for all [173 transitions](boundaries.csv).
All 2,492 images match mergedKept on state, digest and consumed steps.
The 280 assignment samples match on non-cost fields. Exclude this
run's process counters.

| Interval | Total steps |
| --- | ---: |
| Last image to return from the walk | 33,061 |
| Return to start of next prefix check | 283,005,537 |
| Prefix check | 28,128 |
| Choice of maps | 692 |
| Preparation up to first image | 0 |
| Total | 283,067,418 |

The second interval alone takes **83.87%** of all the steps between
returns 1,108 and 2,492. Use [sampled stacks](positions.csv) to
choose where to look inside that interval. Of 264 samples, 224 fall
in this interval across 140 of the 173 transitions. All 224 contain
`unify_lambdas`. Of those, 108 contain `walk_bound`. The frame after
the innermost such walk is `open_record_line.open_line` in 92 samples
and `component_walk` in 16. Opening a record line computes a bound
before applying the family to a fresh variable. Test how much of
that walk can be avoided on this path. The samples establish neither
an exact share of steps nor identity of the families.

Apply [boundary](boundary.patch) to the integrated retained build
after dense logging. Use the matched command without the timing
wrapper. The patch samples at `Term.tick` on multiples of 1,048,576
remaining steps within the recorded fuel window, up to 384 stacks
of 200 frames. Bulk charges can skip sample points. Assign samples
to the next return using its entry and exit fuel. The region field
marks an image, a gap within the same comparison or a gap before a
new one. For each sample in a new gap, check the five intervals
above. No sample in these gaps fell outside the second interval.

### Fixed budget

Give both integrated processes 1,400,000,000 steps. Completed images
advance from 3,584 to 3,600 (+0.446%). Process instructions fall
1.605% and allocation falls 0.455% at these different stopping
points. Both exhaust fuel at origin 15,690 with 65,569 solves,
69,965 metas and eight pending constraints. The initial pair
advances from 3,576 to 3,592 with 65,585 solves, 69,981 metas and
eight pending. Woset remains incomplete.

## Comparing results

All 2,492 common images in each matched pair agree on comparison,
slot, level, face map, depth and solver state. The fixed-budget
pairs agree on these fields through their respective common prefixes
of 3,576 and 3,584. All sampled assignments agree on non-cost fields
within each revision (296 initial and 280 integrated).

Remove the preceding rolling digest contribution by XOR with the
previous digest times 65,599 in native integer arithmetic. The local
observation hash changes at images 25 through 32 only. A different
rolling digest persists after image 32. The raw input hashes differ
at all eight positions and the raw result hashes agree. On a
separate diagnostic run, quote both input and result at the observed
level with `Eval.quote_faces` on a fork. Include binder terms and
serialize without sharing. All 16 pairs compare byte for byte with
`cmp` in both the [initial](normal.csv) and
[integrated](normal_integrated.csv) comparisons. That covers
20,300,994 syntax visits and 49,191,002 bytes per build. Side zero
is the input and side one the result. The other checks rely on
samples and hashes, which can collide.

See [process totals](runs.csv), [image extracts](images.csv) and
[assignment extracts](assignments.csv). The map column uses a
vertical bar between entries. Image steps and bytes in a fixed
budget run stop at the last return, before fuel exhaustion.

## Why share the domain

[Previous use counts](../2026_12_18_line_arguments/usage.csv) found
six transports with a known mask reading x and an unknown quoted
mask still reading x. [Separate instantiation from quotation](quotation.csv)
in the initial revision. The first four cost 1,216 steps together.
The six total 6,714,152 steps here. The previous census measured
6,714,596 before the change to dependent result construction.
For traces 95 and 96, opening each closure takes 184 bytes and zero
steps. Quotation takes 4,964,357 and 1,748,579 steps. The
[readback roots](roots.csv) visit 451,398 and 448,999 values,
including 46,247 and 68,059 hits. Two later rows with trace zero
have unknown source masks.

The source under x is `Π (y : v1) → PathP v15 (λ _ → v3) v1 v0`.
The domain of y and the constant family name the same captured Glue.
[Shape samples](shapes.csv) find the domain physically present in
the first cell in all 44 matching Pis. Two of them already spend
2,490,266 and 882,374 steps building the filler. The other live
capture in those calls varies between a rigid at level one and
meta 69,979 applied to four arguments. The shallow environment
hash misses this difference.

| Trial against initial stock | Step delta | Instructions | Allocation | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| close | −2,061,866 | −1.048% | −0.462% | −21.120% |
| pair | −7,118,312 | −0.944% | −0.729% | −5.474% |
| chain | −4,827,650 | −1.763% | −0.729% | −28.662% |
| holes | −7,118,312 | −0.916% | −0.729% | −2.048% |
| compact | −4,827,650 | −1.779% | −0.729% | −27.313% |
| lift | −7,118,314 | −0.924% | −0.729% | −5.144% |
| liftclose | −4,827,652 | −1.777% | −0.730% | −26.454% |
| limited | −4,827,656 | −1.766% | −0.729% | −29.147% |
| factor | −6,032,560 | −2.005% | −0.824% | −28.478% |
| inline | −6,032,566 | −1.998% | −0.823% | −26.866% |
| final | −6,032,566 | −1.972% | −0.823% | −26.665% |

The table uses one matched process per row. Small layout differences
can affect instruction counts. Use separate initial trees and follow
these patch dependencies for the trials.

- [Close](close.patch) tries bounded component closure on all known
  dependent bodies.
- [Pair](pair.patch) uses the first capture for a Pi with domain
  `Var 1` when the remaining live captures fit the outer scope.
  [Chain](chain.patch) adds bounded closure of the domain to pair.
  [Holes](holes.patch) instead trims the tail and erases unused
  captures in pair. [Compact](compact.patch) adds domain closure to
  holes. Trimming alone saves no steps in either comparison.
- [Lift](lift.patch) on pair binds the domain as a fresh variable
  and quotes the remaining dependencies. [Liftclose](liftclose.patch)
  adds domain closure. [Factor](factor.patch) on liftclose looks for
  the first matching live capture of a visible Glue at any slot.
- Final uses all matching slots for a saturated Glue and applies the
  family and domain directly under the result binder. Apply
  [inline](inline.patch) **to final** for the earlier spelling of
  this layout. Apply [limited](limited.patch) to inline to restrict
  the match to the first slot of the Pi shape.

Pair and lift save more module steps than final. Final uses fewer
instructions and fewer bytes, quotes other dependencies
and handles repeated references under other binders. The diagnostic
quotation markers fall from 36 to 19. A marker counts a power of
two starting at 131,072 reads, so one quotation can emit several.

## Completed controls

Compare median process counters over three [unprobed checks](controls.csv)
per build and root. All 60 processes exited successfully with byte
identical stdout per root across all four builds. Small differences
include code layout and process variation. The largest instruction
increase after integration was 0.023%. Four of the five integrated
resident peaks rose.

| Key | Root under `Cubical/` | Initial instructions | Initial RSS | Integrated instructions | Integrated RSS |
| --- | --- | ---: | ---: | ---: | ---: |
| hex | HITs/SmashProduct/Hexagon | −0.005% | +1.041% | −0.021% | +0.553% |
| sn | HITs/Sn/Multiplication | +0.030% | +2.109% | −0.144% | +0.818% |
| nat | Data/Nat/Root | +0.127% | −0.064% | +0.007% | −0.104% |
| join | HITs/Join/Properties | +0.092% | −0.482% | +0.023% | +0.207% |
| poly | Algebra/Polynomials/UnivariateList/Base | +0.082% | −0.201% | −0.113% | +1.293% |

## Reproduction

Use the pinned OxCaml 5.4.0+ox on macOS arm64 with Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM`.
Use fresh trees and output directories per variant.

- Initial stock is `509561065d97e984518bc704832a2a048f1c997e`. The
  retained version is final. The fixed-budget pair is prior and more.
- Integrated stock is `d6bfc2aa0156db70bd794b520cd79cda7f1e1723`.
  Use mergedStock and mergedKept for the matched pair and mergedPrior
  and mergedMore for the fixed budget.
- For each retained version use just the production change to
  `eval_function.ml` from `faa60420265a91b1f6329e6b67edfd12eaa85485`.
- For Woset apply [assignment markers](../2026_12_17_woset_handlers/probe.patch),
  [image hook](../2026_12_18_glue_readback/observe.patch),
  [Glue instrumentation](../2026_12_18_glue_readback/after.patch)
  and [dense logging](../2026_12_18_level_visits/dense.patch) in order.
  For fixed budgets also apply
  [progress](../2026_12_18_identity_environments/progress.patch)
  and use `READ28=4096`.

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=2492 SOLVE23=65586 /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 \
  --eval-mode native --diagnostics compact --max-steps 1400000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

All Woset processes exit 3 at the requested cut or fuel limit.
None reaches the single-quotation cap. For completed controls use
clean builds without probes or probe variables, change the root,
append `.agda` and use 100,000,000 steps. Control labels base and
kept use the initial revision, combined and retained the integrated
revision.

### Diagnostic patches

Exclude diagnostic process costs from the tables.

- Apply [trace](trace.patch) or [shape](shape.patch) separately to
  initial stock after dense logging. Trace prints known-to-unknown
  masks and calls costing at least 40,000 steps. Match root visits
  by trace identifier. Shape selects a Pi with domain `Var 1`, a
  known mask reading x and a fibrant domain. It also prints calls
  costing over 100,000 result steps outside that selection with
  `same_domain` set to −1.
- For byte comparisons, apply [normal](normal.patch) followed by
  [bytes](bytes.patch) on each side after dense logging. Use
  `READ28=32` and set `KEPT33=1` only on the retained build. The
  integrated byte runs used 900 million steps and omitted process
  counters. In both revisions the 32 image digests and consumed
  steps agree with their corresponding matched run. Run
  in empty directories. Compare corresponding `before33_N_S.bin`
  and `after33_N_S.bin` files for N from 25 through 32 and S in
  {0, 1}. Each fork has 20 million steps. The syntax walk stops at
  depth 1,024 or eight million visits. Each term has a 64 MiB buffer.
