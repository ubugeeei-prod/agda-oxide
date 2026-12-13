# Existential quantification and disjunction

The [previous 1,573 paths](../2026_12_14_library_categories/current.txt) and
[32 more checked modules](additions.tsv) give a cumulative lower
bound of [1,605 of 9,424 files](current.txt) (17.03%) across 47 projects.
The agda-unimath total is 728 of 3,071 files (23.71%).

The three largest definition counts in the new checks were as follows.

| Module | Definitions |
| --- | ---: |
| `foundation.fibered-maps` | 105 |
| `order-theory.greatest-lower-bounds-posets` | 45 |
| `logic.propositionally-decidable-types` | 42 |

We used the [ag2o700 check command and pinned inputs](../2026_12_14_library_categories/README.md).
Each addition passed with its original imports in a separate process
under the default reference evaluator and limits. We count each root
once, excluding failures, timeouts and unfinished checks.
