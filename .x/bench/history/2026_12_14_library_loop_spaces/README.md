# Functoriality of loop spaces and its importers

The [previous 2,600 paths](../2026_12_14_library_graphs/current.txt) and
[55 additions](additions.tsv) bring the cumulative lower bound
to [2,655 of 9,424 files](current.txt) (28.17%) across 47 projects.
The agda-unimath total is 1,777 of 3,071 files (57.86%).

The [preceding check](../2026_12_14_library_graphs/probes.tsv) of
`synthetic-homotopy-theory.functoriality-loop-spaces` stopped at
118:5 with an unresolved implicit argument. It now checks 42
definitions. Of the 54 other additions, 10 import it
directly and 44 through other checked modules.

The following modules had the largest definition counts in this batch.

| Module | Definitions |
| --- | ---: |
| `group-theory.torsors` | 88 |
| `synthetic-homotopy-theory.hatchers-acyclic-type` | 80 |
| `group-theory.loop-groups-sets` | 60 |

The [probe log](probes.tsv) lists 56 distinct files in selection order.
Only a direct check of the original source and imports with exit status
zero, the expected path and a definition count qualifies for inclusion.

| Outcome | Count |
| --- | ---: |
| Checked | 55 |
| Rejected | 1 |
| Checking limit | 0 |
| 90-second timeout | 0 |

## Replay

We used ag2o764, built from `b6e2ae6b` with the
[point refinement change](../../../decisions/1192_point_refinement.md).
Its executable SHA-256 was
`6dceaa992b1c21dfa69ccc36f97b2bd5b88ee579c6f18b640c468bab8021b79b`.
The agda-unimath checkout was clean at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

Run each path from the log in a separate process with default limits
and reference evaluation.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```

We first checked the repaired module. We then selected up to 12
paths per round and prioritized direct importers. All known local
imports had to pass before each round. Apart from the repaired
module, we excluded earlier probes. At most four processes ran
concurrently.

The search ended when no untried agda-unimath module outside the
excluded paths had all its known local imports checked. This is a
stopping point for the dependency-based selection procedure. The
remaining source files did not all receive direct checks.
