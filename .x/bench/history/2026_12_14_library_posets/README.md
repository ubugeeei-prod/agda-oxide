# Large posets and meet semilattices

The [previous 2,392 paths](../2026_12_14_repeated_level_applications/current.txt) and
[50 additions](additions.tsv) bring the cumulative lower bound
to [2,442 of 9,424 files](current.txt) (25.91%) across 47 projects.
The agda-unimath total is 1,565 of 3,071 files (50.96%).

The following modules had the largest definition counts in this batch.

| Module | Definitions |
| --- | ---: |
| `order-theory.meet-semilattices` | 122 |
| `order-theory.decidable-total-orders` | 71 |
| `group-theory.concrete-groups` | 57 |

The [probe log](probes.tsv) lists 50 distinct files in selection order.
Only a direct check of the original source and imports with exit status
zero, the expected path and a definition count qualifies for inclusion.

| Outcome | Count |
| --- | ---: |
| Checked | 50 |
| Rejected | 0 |
| Checking limit | 0 |
| 30-second timeout | 0 |

## Replay

We used the [same checker](../2026_12_14_repeated_level_applications/README.md)
as the preceding snapshot. The ag2o742 executable had SHA-256
`2b07c9547ee8d4cd1933484b7cd2c811f72ff1f4d91659d7a3ae83d0d59e05f9`.
The agda-unimath checkout was clean at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

Run each path from the log in a separate process with default limits
and reference evaluation.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```

At most three processes ran concurrently. We selected up to 12 paths
per round. We required the known local imports to have passed before
that round and favored modules with many importers. We excluded prior
probes and reserved `well-ordering-principle-standard-finite-types`
for separate work. The resulting sample does not predict the acceptance
rate of the rest of the corpus.
