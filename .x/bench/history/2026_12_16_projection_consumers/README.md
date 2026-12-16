# Defer either projected family until conversion

[Decision](../../../decisions/2238_projection_consumers.md) ·
[Runs](runs.csv) · [Consumers](consumers.csv) · [Family outcomes](family.csv) ·
[Earlier rules](events.csv)

## Follow the projected value

Start from the [active path entry](../2026_12_16_projection_scope/README.md).
Count early projection hits inside each operand of the remaining lambda
comparisons. Check physical identity of the returned value and the fresh
point. A direct hit opened the very closure passed to the unifier. A
nested hit opened another closure inside that operation.

On the original 600M Simulation prefix, 6,564,729 of 7,153,498 hits
returned the operand itself with the same point. All were inspections.
Each pair had one projected side and one zero-step opening. No value
pair was physically identical. Both sides returned definitions.

| Projected operand | Direct, 3 steps | Nested, 4 steps | One-step comparisons | Seven-step comparisons |
| --- | ---: | ---: | ---: | ---: |
| Left | 1,576,301 | 1,519,564 | 3,049,044 | 46,821 |
| Right | 1,843,864 | 1,625,000 | 3,468,864 | 0 |

At 100M the corresponding 866,234 comparisons all cost one step.
The longer prefix exposes the danger of assuming this always holds.
The live projected-family guard succeeded as often as the one-step
comparison in each group. Keep conversion fuel and the projection.
Avoid allocating the other datatype application, projection and
outer lambda value. The inner relation closure is still needed.

## Measure each extension

Only the experimental driver dispatches after earlier Glue rules
decline, while the path entry is active. The original reader deferred
the right family. `both` selects either side under a shared training
budget. `pair` also accepts non-adjacent slots and skips up to four
environment cells per iteration. The index always bounds the last
slot at 32. Counts below refer to the **deferred** side.

| 600M, original checker | Profiles | Fused right | Fused left | Resumed | Fused after one path hit | Allocated bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| base | 0 | 0 | 0 | 0 | 0 | 155,569,364,256 |
| rhs | 394 | 4,513,627 | 0 | 24,924 | unmeasured | 153,981,191,160 |
| both | 484 | 4,514,359 | 4,045,267 | 158,613 | 5,634,732 | 152,560,214,480 |
| pair | 484 | 5,401,787 | 4,422,482 | 158,625 | 6,517,824 | 152,115,067,536 |

Count a link when the openings produce one early hit before comparison.
The audit saw no multiple hits on these visits. Of 6,517,908 one-step
consumers, 84 still ran ordinarily. At 600M the 46,821 longer comparisons
did not enter this reader. Another 3,306,445 fusions occurred without an
early hit in the opening. The scope predicts work even in those cases.

## Whole-checker cost

Use fresh processes with counters and replay off. Each main row is the
median of three runs per variant. The first set uses the previous
driver's checker at `a00968e4`. The second includes the semantic changes
through `bf7fba44`, including the captured-graph hash and conversion
changes. Compare only within a row.

| Checker | Limit | Baseline instructions | Both sides with gaps | Change | Allocation change | RSS change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original | 100M | 166,937,843,525 | 165,868,849,459 | −0.640% | −1.708% | −1.32% |
| Original | 600M | 965,901,282,609 | 957,419,222,380 | −0.878% | −2.220% | −1.83% |
| Updated | 100M | 168,656,037,582 | 167,082,666,274 | −0.933% | −1.700% | +2.87% |
| Updated | 600M | 961,516,498,631 | 952,083,433,640 | −0.981% | −2.224% | −12.26% |

On the original short prefix, the intermediate `rhs` and `both`
builds reduced instructions by 0.473% and 0.605% respectively
(three runs each). Their long runs are single observations. On the
updated 600M prefix, allocation fell from 155,352,208,944 to
151,897,704,544 bytes. There were 9,824,859 fusions across 484
profiles. Of those, 6,560,911 followed an early hit. All 7,250,852
earlier hits remained. Peak RSS varied across runs. Use instructions
and allocated bytes for the decision.

The completed controls created no profiles in the original audit.
Allocation increased by 248 bytes per process. Repeat the original
three runs with interleaved baselines (rows beginning with `i`,
last digit gives order within each root). The sign is unstable at this
scale. The updated controls are single pairs.

| Instructions | Original | Interleaved | Updated |
| --- | ---: | ---: | ---: |
| Hexagon | +0.085% | −0.050% | −0.032% |
| Sn | +0.101% | +0.051% | −0.068% |
| Nat | +0.198% | −0.005% | −0.034% |

## Check outcomes

All Simulation runs stop with status 3 at their resource limit.
Hexagon, Sn and Nat complete with status 0. Within each checker, root
and limit, compare status, stdout, non-allocation `stats` fields,
resource diagnostic and stop point (origin, solved, metas, pending).
The original stops are `11570 64592 69006 33` and `11452 64616 69006 0`.
The updated stops are `11570 64596 69010 33` and `11452 64620 69010 0`.
Earlier rule counters and projection counts agree across comparable
instrumented runs.

Replay the first and every 997th selected pair with isolated caches
and the projection and segment hooks disabled. Open right then left
and compare under a fresh inspection carrying the incoming replay
flag. Check fuel, depth, depth mark, both watch flags, record lines,
solution and meta counts, pending work and replay. On the updated 600M
prefix, 9,860 fused, 151 resumed and 7 ordinary cases matched. See
[native tests](../../../../agda-oxide/jit/eval/projected_family_test.ml)
for failure and exhaustion cases. The [model](../../../../agda-oxide/jit/eval/projected_family.agda)
assumes the guarded kernel rule.

## Reproduce

Start from `active` in the [previous recipe](../2026_12_16_projection_scope/README.md#reproduce)
with the same pinned OxCaml 5.4.0+ox, macOS arm64, one worker and
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`. This is `base`.
Apply each patch with `git apply --no-index -p1` inside the disposable
tree. Keep the checkout root outside that tree.

* For `shapes` apply [meter.patch](meter.patch) to `base`.
* For `rhs` apply [driver.patch](driver.patch) then [right.patch](right.patch)
  to `base` and build with the original library.
* For `pair` apply [driver.patch](driver.patch) to `base` and take the
  new library from the checkout root with the commands below.
* For `both` apply [adjacent.patch](adjacent.patch) to `pair` to
  restore the first bidirectional reader with adjacent inputs.
* Derive `audit` from `both` and `replay` from `pair` by applying
  [audit.patch](audit.patch).

```sh
LIB=agda-oxide/jit/eval
for file in projected_family.ml projected_family.mli
do
  git show "03757bcd:$LIB/$file" > "$TREE/$LIB/$file"
done
```

For `new_base`, `new_pair` and `new_replay` also update the matching
tree from the checkout root before building.

```sh
git diff a00968e4 bf7fba44 -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

Use the [build and run commands](../2026_12_16_projection_tails/README.md#reproduce)
with `TRIGGER=path` and the root, step limit, `SEG`, `DROP` and `FLOW`
in [runs.csv](runs.csv). Leave empty settings unset. For `SEG=census`
set `LEFT=count BOUNDS=count`. Use only `SEG=on DROP=on` for performance.
Use the last `stats` field for allocation and `/usr/bin/time -lp` for
instructions and maximum resident bytes.

[events.csv](events.csv) copies `fields`, `bodies`, `samples` and `route`.
[family.csv](family.csv) copies the first nine `links` counters then
the 16 extra audit counters when present. In [consumers.csv](consumers.csv)
use blocks 1, 2, 3 and 6 of `flows` (width 56) and `kinds` (width 48).
Read offsets 0, 2, 12, 6, 8, 10, 11, 14, 16, 22, 26, 30, 42 of
`flows`, adding one to offsets 12, 6 and 8 on the right. Subtract
`kinds` offset 0 from the pair count for bounded adjacent candidates.
Use offsets 32, 34–39 for the remaining columns. The sealed counter
at 33 was zero. Probes and drivers are private to this experiment.
