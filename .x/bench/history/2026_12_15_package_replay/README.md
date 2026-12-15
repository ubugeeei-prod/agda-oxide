# Package replays after shared termination checks

## Standard library v2.4

At 9ff0772d, a5b7685d and f5e04b16, both reference batches
exited successfully for **1,187 of 1,187** paths. Follow the
[two-batch procedure](../2026_12_13_package_coverage_b15d08d6/README.md#evaluator-batches)
with the first 1,024 and final 163 paths in the pinned JSON order.
Concatenate each stream in batch order.

| Stream | SHA-256 |
| --- | --- |
| Standard output | `e417dd90492b07cd31b71ca8e28e62478f37c28cbb1ce095e49a65643363a1e9` |
| Warnings | `5ecd02bb52d0017b7471027b0c97387f484ba70059d3b53500230f2cb1865113` |

The [earlier four-mode replay](../2026_12_13_two_sphere/README.md#whole-list-replays-at-41063155)
has the same warning digest. Its stdout differs only on four counts.
Individual reference checks at fb832f99 and a0bbfcf7 already give
the newer numbers. This comparison does not establish why the
reported counts changed.

| Module | Earlier | Current |
| --- | ---: | ---: |
| Data.Integer.Properties | 2,031 | 2,030 |
| Tactic.Cong | 53 | 49 |
| Tactic.RingSolver.Core.Polynomial.Homomorphism.Addition | 240 | 244 |
| Text.Regex.Search | 96 | 76 |

## Cubical

Using f5e04b16, supply [PushoutFormula](../2026_12_15_indexed_squares/additions.txt)
and [Reduced](../2026_12_15_nested_transport/additions.txt), in order, under
the same [upstream root](../2026_12_15_nested_transport/README.md).
All four evaluators returned the same output for 53 and 50 definitions
respectively with no diagnostics.

Of six other upstream roots, GroupPath, IterativeSets.Sigma,
IterativeSets.W and Experiments.Combinatorics exhausted the default
budget in individual reference checks. We stopped IterativeSets.Pi
at 300.67 seconds with peak RSS 9,722,970,112 bytes. Sn.Multiplication
stopped at 157:5 comparing endpoints. Agda 2.8.0 accepted that file
with the library flags and --no-default-libraries. None was added.

## Termination

The [windowed traversal](../../../decisions/1446_termination_windows.md)
restores [EqRelInstance](../2026_12_15_logrel_instance/README.md) while
keeping [FullReduction](../2026_12_15_full_reduction/README.md) within
the same default limits. Use the [same one-file command and pins](../2026_12_15_logrel_symmetry/README.md)
under /usr/bin/time -lp with OxCaml 5.4.0+ox. These observations are
from the window trial on 679c8480 before integration as 394e44df.
All eight invocations exited successfully with no diagnostics and
identical output per root across the four modes. The other modes
ran in parallel after reference. Do not compare their timings directly.

| Root | Mode | Definitions | Elapsed s | User s | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| EqRelInstance | reference | 137 | 59.33 | 58.12 | 5058707456 |
| EqRelInstance | cached | 137 | 70.47 | 68.72 | 5035704320 |
| EqRelInstance | native | 137 | 70.53 | 68.66 | 5020516352 |
| EqRelInstance | projection | 137 | 71.08 | 68.94 | 5062508544 |
| FullReduction | reference | 175 | 26.67 | 26.52 | 699006976 |
| FullReduction | cached | 175 | 34.62 | 33.62 | 698990592 |
| FullReduction | native | 175 | 35.12 | 33.99 | 698826752 |
| FullReduction | projection | 175 | 35.09 | 34.00 | 696107008 |

EqRelInstance previously ran out of steps after 54.49 user seconds
at 679c8480. Its successful run uses more memory and time. A separate
reference run of the final change on 679c8480 also
checked all 137 definitions.

For an equal-output control, alternate FullReduction in reference mode.
All four runs checked 175 definitions.

| Build | Elapsed s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| 679c8480 | 71.47 | 31.80 | 700891136 | 241737412649 |
| Window | 67.62 | 32.01 | 698499072 | 245907603233 |
| Window | 38.89 | 34.97 | 698580992 | 245703610175 |
| 679c8480 | 36.01 | 35.45 | 700858368 | 241488150759 |

Instructions rose 1.74%. Mean user time fell 0.40% and peak RSS
fell 0.33%. Wall times varied with concurrent work. These observations
do not establish a speedup on FullReduction.

## Individual replays

Relative to fb832f99, the [additional projects](../2026_12_15_full_reduction/current.txt)
gained 69 paths and [agda-categories](../2026_12_15_local_builders/categories.txt)
gained 21. No new paths are counted here. The [individual results](individual.tsv)
use one process per file with `check --jobs 1 --diagnostics compact --eval-mode reference`.
Each directory below is relative to `.x/fixtures/git` and takes a
separate --include in the order shown.

| Project | Roots | Files |
| --- | --- | ---: |
| Graded Type Theory | graded_type_theory, standard_library/src | 62 |
| agda-categories | agda_categories/src, standard_library/src | 21 |
| agda-unimath | agda_unimath/src | 3 |
| LogRel-MLTT | logrel_mltt, standard_library/src | 3 |
| Standard library meta | standard_library/src, standard_library_classes, standard_library_meta | 1 |

At f5e04b16, 89 of 90 passed. The sole resource failure was
EqRelInstance, restored by the termination change above. The merged
394e44df check again returned 137 definitions. The table records
the successful build on each row.

## agda2hs

At 394e44df all four modes also checked 103 of 103 agda2hs paths
with empty stderr and identical stdout to the concatenation of the
[earlier individual reports](../2026_12_13_package_coverage_014ef8eb/agda2hs.json).
Pass all paths in report order under --jobs 1 --diagnostics compact
with the include roots agda2hs/lib/base and agda2hs/lib/containers/agda.
