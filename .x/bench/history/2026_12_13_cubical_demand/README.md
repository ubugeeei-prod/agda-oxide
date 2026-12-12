# Cubical evaluator demand

Build with OxCaml 5.4.0+ox in the release profile. The samples use
macOS arm64 and the pinned Cubical v0.9 and standard library fixtures.
Apply the two CLI changes from [measurement.patch](../2026_12_13_evaluator_demand/measurement.patch)
to each source revision. Save each executable under its variant name.
Apply the [replay driver](cubical.patch) in the measurement checkout.
It lives under `.tools` because it requires the temporary CLI counters.
The [implementation audit](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49017632310)
still covers every checked-in implementation.

```sh
dune build --profile release agda-oxide/bin/agx.exe
git apply .x/bench/history/2026_12_13_cubical_demand/cubical.patch
ocaml -I +unix unix.cma .tools/cubical.ml 3 native /path/to/before.exe /path/to/after.exe
```

Each sample checks the full root and its imports in a fresh process with
one worker. Check status, path and declaration count, discard the first
pair and alternate the order of binaries and modules. Times are separate
medians. Changes are medians of within-round ratios. Steps are the
difference from 100,000,000. Allocation is cumulative. These short runs
locate changes in work and are inconclusive for small timing differences.

## Face substitution

[Three native pairs](faces.csv) compare 4dfd2449 (cube_base) with
[local readback reuse and branch selection](../../../decisions/0960_face_operands.md)
on that base (faces), before integrating the concurrent elaborator changes.

| Module | Wall seconds | Wall change | Allocated | Steps |
| --- | ---: | ---: | ---: | ---: |
| Foundations.Cubes | 1.742 → 0.603 | −65.38% | −45.19% | 8,962,386 → 5,446,037 |
| Foundations.Cubes.Subtypes | 0.445 → 0.423 | −4.69% | −6.48% | 5,256,841 → 4,866,795 |
| Categories.Constructions.Slice.Base | 0.737 → 0.630 | −14.81% | −19.70% | 13,663,562 → 10,882,483 |
| Categories.Isomorphism | 0.202 → 0.199 | −2.42% | −5.88% | 2,769,407 → 2,516,932 |
| Categories.Displayed.BinProduct | 0.177 → 0.169 | −4.83% | −7.98% | 1,705,185 → 1,342,101 |
| Foundations.HLevels | 0.120 → 0.118 | −1.20% | −1.94% | 563,527 → 546,054 |
| Data.Nat.Properties | 0.197 → 0.197 | −0.23% | 0.00% | 423,804 → 423,804 |

## Live transport slots

[Four native pairs](support.csv) compare f7079c2c (integrated_faces)
with [closure slot selection](../../../decisions/0961_transport_slots.md)
(support). This includes the intervening elaborator changes on main.

| Module | Wall seconds | Wall change | Allocated | Steps |
| --- | ---: | ---: | ---: | ---: |
| Foundations.Cubes | 0.689 → 0.679 | −0.92% | −0.03% | 5,446,037 → 5,148,261 |
| Foundations.Cubes.Subtypes | 0.482 → 0.478 | −0.54% | −0.04% | 4,866,795 → 4,571,589 |
| Categories.Constructions.Slice.Base | 0.720 → 0.586 | −19.21% | −0.52% | 10,882,483 → 4,558,870 |
| Categories.Isomorphism | 0.231 → 0.207 | −11.43% | −0.93% | 2,516,932 → 1,402,461 |
| Categories.Displayed.BinProduct | 0.198 → 0.190 | −3.76% | −0.76% | 1,342,101 → 1,089,400 |
| Foundations.HLevels | 0.137 → 0.142 | +0.63% | −0.07% | 546,054 → 486,047 |
| Data.Nat.Properties | 0.232 → 0.227 | −2.94% | 0.00% | 423,804 → 423,804 |

### Incomplete control

The pinned Woset.Simulation and Algebra.AbGroup.Base stop at
Equiv.Properties:195:74. For the [separate Woset control](../../../decisions/0939_woset_projection.md)
use Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f under its library
flags. The Simulation source hash matches the earlier profile. Run
`/usr/bin/time -l` on one fresh native-mode check with one job per variant.
All three exhausted 100 million steps with exit 3. They reach different
points, so these are costs of exhausting the budget, not throughput.

| Variant | Wall seconds | Allocated bytes | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| integrated_faces | 4.67 | 5,624,096,832 | 177,340,416 | 82,158,410,232 |
| support | 5.66 | 12,530,134,608 | 217,251,840 | 95,047,212,441 |
| extra syntax charges | 2.78 | 6,622,348,320 | 190,316,544 | 46,450,619,729 |

The last experiment charged 64 minus the remaining syntax budget on
every mask calculation. At an unsupported shape it charged all 64.
On Subtypes it spent 5,809,600 steps for the same 2,354,327,688 bytes.
Keep the fixed bound on the guard and charge visited values as before.

## Open record lines

Compare 5a88e796 (support) to [one slot](opened.csv) with projection
lookups only (three native pairs) and [four slots](record_lines.csv)
with transport and projection lookups (four native pairs). The latter
is [the retained design](../../../decisions/0963_open_record_lines.md).
Each comparison has its own baseline. The table uses the four-slot run.

| Module | Wall seconds | Wall change | Allocated | Steps |
| --- | ---: | ---: | ---: | ---: |
| Foundations.Cubes | 0.593 → 0.485 | −18.22% | −28.49% | 5,148,261 → 3,151,219 |
| Foundations.Cubes.Subtypes | 0.413 → 0.302 | −26.38% | −33.28% | 4,571,589 → 2,574,547 |
| Categories.Constructions.Slice.Base | 0.502 → 0.487 | −3.09% | −0.61% | 4,558,870 → 4,107,561 |
| Categories.Isomorphism | 0.170 → 0.170 | +0.24% | −0.45% | 1,402,461 → 1,370,060 |
| Categories.Displayed.BinProduct | 0.160 → 0.160 | +0.37% | +0.01% | 1,089,400 → 1,089,400 |
| Foundations.HLevels | 0.114 → 0.114 | −0.08% | +0.01% | 486,047 → 486,047 |
| Data.Nat.Properties | 0.190 → 0.189 | −0.51% | 0.00% | 423,804 → 423,804 |

With one slot, Subtypes used 3,992,467 steps and 2,127,063,464 bytes,
with a wall change of −7.84%. On the separate f92da774 Algebra.AbGroup.Base
control both support and record_lines reached the default checking limit.
One process per variant spent 15.33 and 14.10 CPU seconds and allocated
54,617,237,432 and 54,666,519,320 bytes respectively. These samples do
not establish a speedup on the incomplete input.
