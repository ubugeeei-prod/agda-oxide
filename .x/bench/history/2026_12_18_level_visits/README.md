# Measure the first 256 free-level visits

[Decision 2436](../../../decisions/2436_level_visits.md) covers the
walker and the scope of the smaller table. The
[previous run](../2026_12_18_line_components/README.md) found 112
free-level samples among 192 taken outside the Glue image hook.
Here the probes count actual visits both inside and outside it.

## What happens before sharing?

Count walks at origin 15,690 and solve 65,585 in Cubical Woset
Simulation. An image is one Glue argument at one face, after application
to erased evidence. Between the returns of images 1,108 and 2,492
the original checker spent 500,849,714 steps. The following counters
partition the 280,579,018 visits across 57,367,444 queries.
[Visits](visits.csv) and [walk sizes](sizes.csv) give the breakdown.

| Path | Visits |
| --- | ---: |
| Before any table, bare rigid variable | 219,595,188 |
| Before any table, other input | 47,547,449 |
| Shared table active, leaf | 9,357,946 |
| Shared table hit | 474,693 |
| Shared table miss | 2,168,817 |
| Private table active | 1,434,925 |

95.21% of visits precede a table. Among these, 37,832,706 are bare
variables at the root. Another 116,870,710 come from closures whose
syntax mask fell back to all slots. Environments with selected slots
contribute 35,885,645 bare visits. Optimizing only the hit path would
miss most of this work.

| Visits per walk | Walks | Prefix visits | Matched descendants |
| --- | ---: | ---: | ---: |
| 1–31 | 56,043,721 | 175,540,059 | 6,446,366 |
| 32–127 | 1,154,711 | 50,922,894 | 6,572,202 |
| 128–255 | 126,290 | 29,742,852 | 27,203,212 |
| 256+ | 42,722 | 10,936,832 | 5,809,891 |

For shared live walks, index completed subtrees with at least one
prefix descendant in 8,192 direct-mapped slots. Require the same
value by identity, scope, solution count and retraction count.
A matching parent replaces the projected contribution of its children.
The union counts 46,031,671 candidate descendants, 17,938,853 at
matching roots. The within-query and across-query columns overlap.
Collisions discard candidates and actual hits change later visits
and eviction. These projections are only a guide to placement.

Nearly all small walks would pay for an immediate table. The 128–255
range shows how much reuse a 256-visit delay can miss. A separate
recency probe for completed subtrees of at
least eight prefix visits finds 494,088, 23,406,230 and 27,491,238
matching descendants in the last one, four and eight positions.
This probe matches owner and identity only. Use four as a candidate
width and measure actual visits with the usual validity checks.

## Equal progress

Use one release process per variant. All requested diagnostic stops
occur at image 2,492, solve 65,585, with 69,981 metas, eight pending
and 4,332 retractions. Simulation remains incomplete. Module steps
come from remaining fuel. Process totals include imports, probes and
exit. Allocation is cumulative. RSS measures peak resident bytes.

| At image 2,492 | Stock | Local walks and one initial bucket | Change |
| --- | ---: | ---: | ---: |
| Module steps | 1,398,578,173 | 1,339,634,047 | −4.21% |
| Steps in images | 132,616,455 | 78,747,837 | −40.62% |
| Process instructions | 1,513,799,405,714 | 1,454,148,196,333 | −3.94% |
| Allocated bytes | 281,674,254,968 | 241,684,393,216 | −14.20% |
| Peak RSS in bytes | 1,415,036,928 | 1,390,624,768 | −1.73% |

The image counter accounts for 53,868,618 of the 58,944,126 saved
steps. The rest of the check saves 5,075,508. The most frequent
cheap visits explain why this step reduction and reducing walker
allocation have different effects on instruction count.

| Variant relative to stock | Steps | Instructions | Allocation | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Early full table | −4.95% | −0.05% | +1.47% | −1.54% |
| Bare component roots and direct visits | unchanged | −3.34% | −9.38% | −2.13% |
| Also use local cursors and list loops | unchanged | −3.15% | −14.24% | −3.28% |
| Flat, also handle variable roots and cold cells | unchanged | −3.59% | −14.24% | −3.85% |
| Local loops with visit-based growth | −4.21% | −3.71% | −14.20% | +3.81% |
| Flat with step-based growth, trial | −4.21% | −3.93% | −14.20% | −1.55% |
| Tiered, kept | −4.21% | −3.94% | −14.20% | −1.73% |

The [process counters](runs.csv) show the tradeoff. The first
experiment saved 69,278,441 steps but added 4.14 GB of allocation.
The local loops alone cost 0.19% more instructions than the bare
variant. Relative to flat, tiered saves a further 0.37% of instructions
and 58,944,126 steps at a cost of 108.4 MB allocated and 2.21% more
peak RSS. The short mixed walk test charges 150,000 steps for 10,000
pairs of exact and live queries. It measures 80 bytes in total including
counter overhead on the pinned compiler.

## Check the same work

The standard hook reports its first 72 images, every thousandth,
expensive images and the requested stop. All common records match.
The retained variant prints only 77 compared with 680 for stock
because fewer images cross the reporting threshold. In a separate
pair, log every image. All 2,492 records agree on comparison, slot,
level, assignment state, depth, face map and rolling digest over
inputs and results. All 296 assignment samples agree on their
non-cost fields. Hashes can collide. These checks establish matching
progress, not successful completion.

In the full trace, process instructions fall 3.87% and allocation
falls 14.20%. Peak RSS rises 1.39%, so there is no consistent evidence
of a lower resident peak. The late window alone saves 33,115,366 of
500,849,714 steps. See the [full trace extracts](dense.csv), sampled
[images](images.csv) and [assignments](assignments.csv). In the image
extract, a vertical bar separates multiple entries in one face map.

## Completed controls

Medians of [three fresh processes](controls.csv) per variant and root.
Each process used 100,000,000 steps as the limit, one job, native
evaluation and compact diagnostics without probes. All 45 processes
exited zero with identical stdout for each root. Paths are relative
to `Cubical/` and omit `.agda`. Small deltas can include run and
code layout variation.

| Key | Root | Flat instructions | Tiered instructions | Tiered peak RSS |
| --- | --- | ---: | ---: | ---: |
| hex | HITs/SmashProduct/Hexagon | −0.47% | −0.35% | −4.20% |
| sn | HITs/Sn/Multiplication | +0.15% | +0.19% | −2.26% |
| nat | Data/Nat/Root | +0.32% | +0.48% | −0.28% |
| join | HITs/Join/Properties | −0.06% | −0.04% | +5.75% |
| poly | Algebra/Polynomials/UnivariateList/Base | +0.18% | +0.34% | +3.22% |

## What remains?

The [closure census](environments.csv) uses a non-forcing peek
on at most 65 cells per environment. The full-mask group in the late window contains
6,378,532 closures. Of these, 4,289,442 have a nonempty environment
consisting entirely of bare variables with descending consecutive
levels. These account for 70,416,600 cells. This observation does not
establish that the last level is zero. A search of the first five
possible tail positions against the latest 32 identity environments
from four transport producers associates 23,682,690 descending suffix
cells with one of those producers. The recency count includes matches
on tails after a prefix. It is a lead for a producer-side bound, not a
license to skip the rest of an arbitrary list.

## Reproduce

Use the pinned OxCaml 5.4.0+ox on macOS arm64. Set `UPSTREAM` to
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`. Start each
variant from a separate tree. Use the following revisions directly
for uninstrumented controls.

| Variant | Revision or delta |
| --- | --- |
| stock | `17a545c052119e5e5273b295b4a7c414f40edfd3` |
| flat | `6d00d4a69e0dc566080f4b5b35d833860520ff55` |
| tiered | `0e5befe39613228b3293c34ba3686517020f4ffa` |

For Woset add [assignment markers](../2026_12_17_woset_handlers/probe.patch),
[observation](../2026_12_18_glue_readback/observe.patch) and
[image hooks](../2026_12_18_glue_readback/after.patch) in that order.
Apply any additional patches below after these three.

- For the trials, apply [early](early.patch), [bare](bare.patch) or
  [local](local.patch) separately to stock. Apply [tiny](tiny.patch)
  to local and [bucket](bucket.patch) to flat.
- For `denseStock` and `denseFinal`, apply [dense](dense.patch) to
  stock and tiered respectively.
- For diagnostic counts only, apply [profile](profile.patch) to
  stock, then [shapes](shapes.patch) for root, mask and recency
  counts. Apply [environment](environment.patch) separately to stock.
  Difference the cumulative `part30` counters at the two image returns.
  The profile rows use keys 0–3 for opening, component, other live
  and rigid queries, plus four for queries without shared access.
  Sizes use floor log base two capped at 10. The environment probe
  uses keys 0–2 for empty, full and partial masks. All three diagnostic
  runs agree with stock on the 680 reported images and remaining fuel.
  Exclude their process counters.

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=2492 SOLVE23=65586 /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 1400000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Every Woset run exits 3 at the requested image with fuel remaining.
No run hits the single-quotation safety stop. For controls omit both
probe variables, change the root and use the smaller budget above.
