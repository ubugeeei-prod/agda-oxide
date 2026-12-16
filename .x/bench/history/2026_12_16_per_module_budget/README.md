# Cubical coverage under the per-module step budget

[Decision 2284](../../../decisions/2284_per_module_step_budget.md) gives
the root file and every import a budget of their own. The
[four additions](additions.txt) extend the
[previous 861](../2026_12_16_chain_complex/checked.txt) to
[865 of 1,257](checked.txt) (68.81%) across builds. The
[hashes](sources.sha256) refer to the unmodified inputs from Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f.

All [16 fresh process runs](integration.tsv) used the release checker at
3fb6316c0 with `check --jobs 1 --include . --diagnostics compact` and
each evaluation mode, on a 32-vCPU Testbox with 32 checks in parallel.
No command overrode the default limits. Each mode reported the same
definitions: Module re-exports and has none, Module.Base has 260,
Module.Properties has 87 and Module.Submodule has 68. Wall times include
the concurrent runs.

## Before and after

Each sweep checks every Cubical module that the current list does not
hold, one fresh process per root with `timeout 600`, 32 at a time. Status
3 is resource exhaustion and 124 the timeout.

| Build | Roots | Checked | Rejected (1) | Resource (3) | Timeout | Killed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 73b17dc54, cumulative | 428 | 1 | 7 | 418 | 2 | 0 |
| 73b17dc54 with 2284 | 428 | 2 | 395 | 17 | 14 | 0 |
| 0915cb2fc, cumulative | 400 | 1 | 105 | 288 | 6 | 0 |
| 0915cb2fc with 2284 | 400 | 8 | 156 | 230 | 5 | 1 |
| 3fb6316c0 | 396 | 4 | 156 | 230 | 5 | 1 |

At 0915cb2fc the per-module budget added seven roots; the
[chain complex record](../2026_12_16_chain_complex/README.md) already
counts three of them together with OrderedCommRing.Univalence, which also
passed under the cumulative budget. The other four are the additions here.

Most remaining roots now stop at the first error of a shared import,
which the cumulative budget hid behind the importer's exhaustion. At
3fb6316c0 the first diagnostic of the 392 failing roots groups as follows.

| Roots | First diagnostic |
| ---: | --- |
| 196 | Cubical/Algebra/Ring/Properties.agda exhausts its own budget (lines 303–321) |
| 66 | Cubical/Homotopy/Group/Base.agda:205, cannot match on a value of a meta type |
| 49 | Cubical/Algebra/CommRing/Properties.agda:363, PathP mismatch |
| 21 | Cubical/ZCohomology/GroupStructure.agda:278, unsolved implicit argument |
| 9 | Cubical/Categories/Instances/Groups.agda:72 exhausts its own budget |
| 51 | other imports or the root itself, including 6 timeouts or kills |

At 73b17dc54 the main blockers were instead
Cubical/Algebra/Group/ZAction.agda (319 roots) and
Cubical/Homotopy/Group/Base.agda (69 roots).

```sh
timeout 600 "$EXE" check --jobs 1 --diagnostics compact --include . "$FILE"
```
