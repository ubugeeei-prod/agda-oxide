# Natural number arithmetic and monoid homomorphisms

The [previous 1,639 paths](../2026_12_14_library_monoids/current.txt) and
[47 more checked modules](additions.tsv) give a cumulative lower
bound of [1,686 of 9,424 files](current.txt) (17.89%) across 47 projects.
The agda-unimath total is 809 of 3,071 files (26.34%).

The three largest definition counts in the new checks were as follows.

| Module | Definitions |
| --- | ---: |
| `univalent-combinatorics.standard-finite-types` | 117 |
| `group-theory.invertible-elements-monoids` | 98 |
| `foundation.equivalence-classes` | 81 |

We used the [ag2o700 check command and pinned inputs](../2026_12_14_library_categories/README.md).
Each addition passed with its original imports in a separate process
under the default reference evaluator and limits. We count each root
once, excluding failures, timeouts and unfinished checks.

## Outcome of the 150 ag2o700 checks

The [probe log](probes.tsv) covers 150 distinct paths since the
[1,539-file inventory](../2026_12_14_library_maps/current.txt).
The earlier [categories](../2026_12_14_library_categories/README.md),
[quantification](../2026_12_14_library_quantification/README.md)
and [monoids](../2026_12_14_library_monoids/README.md) snapshots already
counted 100 successes. This final increment contributes 47 more.

| Outcome | Count |
| --- | ---: |
| Checked | 147 |
| Rejected | 3 |
| Checking limit | 0 |
| 30-second timeout | 0 |

We selected ten inputs at a time, favoring files with previously
checked dependencies and many importers. The sample measures progress
on those inputs. It does not estimate the acceptance rate for the
rest of the corpus. A rejection describes the outcome in Ag₂O and
does not establish an error in the upstream library.
