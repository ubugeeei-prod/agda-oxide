# Undirected graphs and symmetric operations

The [previous 2,525 paths](../2026_12_14_library_families/current.txt)
and [75 further checks](additions.tsv) bring the cumulative lower bound
to [2,600 of 9,424 files](current.txt) (27.59%) across 47 projects.
The new checks comprise 74 agda-unimath modules and TypeTopology's
`Quotient.Large-Variation`. The agda-unimath total is 1,722 of 3,071 files (56.07%).

## Selection and outcomes

The [probe log](probes.tsv) contains 150 distinct files across
18 projects. Each round selected up to 12 roots whose known local
imports had already passed. We favored modules with many importers.
When no untried roots met this criterion, we rechecked selected
earlier semantic rejections on the new build. The prior rejection
column distinguishes these groups. We excluded earlier timeouts.

| Group | Files | Checked | Rejected | Checking limit | 60-second timeout |
| --- | ---: | ---: | ---: | ---: | ---: |
| New probes | 74 | 74 | 0 | 0 | 0 |
| Earlier rejections | 76 | 1 | 75 | 0 | 0 |
| Total | 150 | 75 | 75 | 0 | 0 |

The following additions had the largest definition counts.

| Module | Definitions |
| --- | ---: |
| `TypeTopology · Quotient.Large-Variation` | 90 |
| `logic.de-morgan-embeddings` | 66 |
| `polytopes.abstract-polytopes` | 64 |

## Replay

All sampled checkouts were clean at their pinned revisions in the
[manifest](../../../fixtures/manifest.json). We used ag2o754 at
`3681dc1c`, executable SHA-256
`5459f85d469eb2a5c24d08769b1ecba4b6c2a886a65dace205c4858131a5eec3`.
Each path ran in a separate process with default limits and reference
evaluation. Up to four processes ran concurrently. From the repository
root, use `ag2o check --jobs 1 --diagnostics compact` with one
`--include` option for each manifest include directory in order,
followed by the original file path from the log.

Only checks that exited successfully and printed the expected path and
a definition count contributed to the cumulative inventory. This search
does not estimate the pass rate of the remaining files or establish
equivalence with upstream Agda.
