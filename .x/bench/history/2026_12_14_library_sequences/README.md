# Finite sequences and inverse sequential diagrams

The [previous 2,106 paths](../2026_12_14_infix_steps/current.txt) and
[99 additions](additions.tsv) bring the cumulative lower bound
to [2,205 of 9,424 files](current.txt) (23.40%) across 47 projects.
The agda-unimath total is 1,328 of 3,071 files (43.24%).

The following modules had the largest definition counts in this batch.

| Module | Definitions |
| --- | ---: |
| `synthetic-homotopy-theory.circle` | 65 |
| `foundation.quasicoherently-idempotent-maps` | 44 |
| `foundation.sequential-limits` | 41 |

The [probe log](probes.tsv) lists 100 distinct files in selection order.
Only a direct check of the original source and imports with exit status
zero, the expected path and a definition count qualifies for inclusion.

| Outcome | Count |
| --- | ---: |
| Checked | 99 |
| Rejected | 1 |
| Checking limit | 0 |
| 30-second timeout | 0 |

## Replay

We used the ag2o714 executable at revision `5e862343` with SHA-256
`55f97bd6a46c8b8c95b8bbf2528802c460f388e9bf932fda8221d1bad9f2de19`.
The agda-unimath checkout was clean at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

Run each path from the log in a separate process with default limits
and reference evaluation.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```

At most three processes ran concurrently. We chose up to 20 paths per
round, favoring those with many importers. Before each round, every local
import in the dependency inventory had to be among earlier successful
checks. The search excluded earlier failed probes and the known transitive
importers of `order-theory.join-semilattices`. The latter module is counted
only in the [prior inventory](../2026_12_14_infix_steps/README.md), where
a separate build verified it.
The success rate in this targeted sample cannot be extrapolated to the
rest of the corpus.
