# Replaying the arguments of a partial application

A [local inspection](../../../decisions/1010_partial_spine_replay.md)
can rule out a redundant solving walk. On a chain of 32 equal
partial applications with a shared leaf the solving comparison now
takes 32 steps in cached and native modes. The reference and projection
controls take 528. A read with a mode-dependent branch still requires
replay even if the branch never assigns anything.

## Completed checks

Compare b70b1575 with the change to unify.ml alone. Use Darwin arm64,
OxCaml 5.4.0+ox, release builds and one worker per fresh process.
The [171 previously accepted Cubical v0.9 files](../2026_12_13_package_coverage_14b8bc83/cubical.json)
all retained their exact summaries in all four modes. In the
[inventory](inventory.csv), native steps fell on 163 files and
were unchanged on eight. Allocations fell on all 171. Shared
imports count once per root.

| Sum | Before | After | Change |
| --- | ---: | ---: | ---: |
| Native steps | 60,776,509 | 55,734,699 | −8.30% |
| Allocated bytes | 42,761,998,384 | 41,613,435,248 | −2.69% |

Cached and native steps agree on each file. Reference steps are
unchanged on all files and agree with projection after the change.
Repeating the native inventory against 8d77bf26 with and without this
change produced the same per-root steps and summaries as the first
comparison. Total allocation on that revision went from 42,766,268,760
to 41,617,705,848 bytes.

The [paired processes](paired.csv) include setup, imports and
release of the per-check state. Alternate the order of both builds
and roots, discard one warm-up pair, then take seven pairs. CPU
and wall changes are medians of the seven within-pair ratios.
Concurrent builds and tests affect timings.

| Root | Before steps | After steps | CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| Categories.Constructions.Slice.Base | 3,285,530 | 2,154,683 | −16.47% | −16.53% |
| Categories.Isomorphism | 1,276,792 | 1,009,307 | −6.81% | −6.82% |
| Foundations.Cubes | 1,640,226 | 1,537,767 | −1.26% | −0.56% |
| Foundations.Cubes.Subtypes | 1,139,336 | 1,065,051 | −0.52% | −0.61% |
| Data.Nat.Properties | 444,623 | 444,061 | −0.43% | −0.96% |
| Data.Rational.Solver | 17,314,919 | 17,062,057 | +1.12% | +0.96% |

Slice.Base allocated 1,253,382,376 bytes after the change, down
from 1,680,842,512. Rational.Solver took slightly longer despite
reductions in both steps and allocation. Small timing changes are
noisy. For example the separate Cubes CPU medians rose from 353
to 361 ms even though the median paired change was negative.

## What to retain

The accepted implementation borrows one stack-local flag. A trial
that also retained the last successful ordered value pair costing
at least 128 steps used 55,715,709 steps and 41,602,493,920 allocated
bytes across the same inventory. An eight-slot ring used 55,562,097
and 41,541,759,456 respectively. Both trials required the same
binder level, physical identities and at least the original remaining
depth inside one inspection. Relative to the flag alone they saved
steps on only four roots. The ring increased allocations on 134
roots. Neither table ships.

## Woset

Use Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f and the
[assignment observer](../2026_12_13_woset_assignment/observe.patch)
in separate builds with WOSET_HEAP=1. The [cuts](woset.csv) all exit
with resource status 3 during the first implicit type assignment
at Simulation.agda:694:48, meta 69116. It starts after 4,908,858
steps, down from 5,487,110. That is 578,252 more steps available
for construction at a fixed limit.

At 20M steps the live heap **increases** from 553,999,152 to
571,016,600 bytes. At the same 14,512,890 steps inside the assignment,
using a new limit of 19,421,748, the live heap is 553,999,184 bytes.
The stack depth is 78 in both aligned runs. Cumulative allocated bytes
fall from 9,817,483,872 to 9,614,852,304. The earlier 8M cut shows
the same 32-byte live difference when aligned. This change saves work
before the large assignment. Its retained output remains expensive.

In a separate [stage 6](../2026_12_13_woset_solution/README.md)
diagnostic on db30e29e, the first comparison on line 697 starts
at 5,626,102 steps instead of 6,203,691. Three visits to erased
evidence still occur before the 400M cut. The conversion does not
finish. To repeat this observation apply the unifier change after
the stage patch, omitting the later equate_on_faces hunk absent
at that revision. Count entry at depth zero and token 11825 with
64,754 solutions, and calls to reuse_erased_evidence within it.
This diagnostic depends on hypothetical earlier solutions.

## Controls and reproduction

Use the agda-oxide/bin hunks of the [meter](../2026_12_13_evaluator_demand/measurement.patch).
Build agda-oxide/bin/agx.exe with `dune build --profile release`.
Use its rounds.ml driver with the six roots above and the definition
counts 126, 78, 42, 24, 2,099 and 59 respectively. The recorded
forward order starts with Nat, followed by the four Cubical roots
and Rational. For the inventory use the
[earlier driver](../2026_12_13_cubical_sharing/inventory.patch)
with the linked fixture report, count 171 and the projection control.
Include the Cubical root or standard_library/src as appropriate.

Each of the four evaluators retains the baseline native rejection
diagnostic for nonvariant_alias, nonvariant_argument,
partial_application_spine, irrelevant_binding and
irrelevant_rigid_argument in the owned metas fixtures, and for
pinned AbGroup.Base and Equiv.Properties. The
[tests](../../../../agda-oxide/semantics/core/unify/unify_test.ml)
also exercise eta fallback, a rejected witness, rollback, active
rewriting, operand capture and exact depth and fuel boundaries.
Always skipping replay fails the nested witness case. Always
replaying fails the 32-step case. Agda 2.9.0 with double checking
and all four agx modes accepted the
[specification](../../../../agda-oxide/semantics/core/unify/unify.agda).
