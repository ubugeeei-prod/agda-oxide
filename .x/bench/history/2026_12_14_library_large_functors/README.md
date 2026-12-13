# Functors into large precategories and finite types

The [previous 1,908 paths](../2026_12_14_library_pushouts/current.txt)
and [97 additions](additions.tsv) bring the cumulative lower bound
to [2,005 of 9,424 files](current.txt) (21.28%) across 47 projects.
Agda-unimath accounts for 1,128 of 3,071 files (36.73%).

The three largest definition counts in this batch were as follows.

| Module | Definitions |
| --- | ---: |
| `univalent-combinatorics.finite-types` | 133 |
| `category-theory.slice-precategories` | 79 |
| `foundation.forks` | 76 |

## Results

The [probe log](probes.tsv) lists 100 distinct source files in selection
order. A successful invocation checked the original module with its
imports, exited with status zero and printed the expected path and
a definition count.

| Outcome | Count |
| --- | ---: |
| Checked | 97 |
| Rejected | 3 |
| Checking limit | 0 |
| 30-second timeout | 0 |

## Replay

We used the [pinned agda-unimath revision and reference executable](../2026_12_14_library_pushouts/README.md)
from the pushout measurements. At repository revision `11c9afdb`,
the executable SHA-256 was
`2798effe7ad264794b707ecf76ecf1c46c57964b3e4d0946c69f5ba9f6a8a511`.
Run each path from the log in a separate process with default limits.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```

At most three checks ran concurrently. In each round of 20, the
dependency inventory had to show that all local imports had passed
in earlier rounds or snapshots. We favored paths with many importers
and excluded previous probe failures. These targeted results do not
predict the pass rate for other sources.
