# Monoids and apartness relations

The [previous 1,605 paths](../2026_12_14_library_quantification/current.txt) and
[34 more checked modules](additions.tsv) give a cumulative lower
bound of [1,639 of 9,424 files](current.txt) (17.39%) across 47 projects.
The agda-unimath total is 762 of 3,071 files (24.81%).

The three largest definition counts in the new checks were as follows.

| Module | Definitions |
| --- | ---: |
| `logic.de-morgan-types` | 50 |
| `group-theory.monoids` | 47 |
| `foundation.equivalences-maybe` | 46 |

We used the [ag2o700 check command and pinned inputs](../2026_12_14_library_categories/README.md).
Each addition passed with its original imports in a separate process
under the default reference evaluator and limits. We count each root
once, excluding failures, timeouts and unfinished checks.
