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
