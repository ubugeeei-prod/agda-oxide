# Finite types, tuples and groups

The [previous 1,686 paths](../2026_12_14_library_natural_numbers/current.txt) and
[193 more checked modules](additions.tsv) give a cumulative lower
bound of [1,879 of 9,424 files](current.txt) (19.94%) across 47 projects.
The agda-unimath total is 1,002 of 3,071 files (32.63%).

The three largest definition counts in the new checks were as follows.

| Module | Definitions |
| --- | ---: |
| `group-theory.groups` | 129 |
| `structured-types.pointed-equivalences` | 110 |
| `foundation.universal-property-set-quotients` | 93 |

## Selection and outcomes

The [probe log](probes.tsv) lists all 200 paths in selection order.
Each round of 20 favored modules with many importers whose own
dependencies appeared in the previously checked set. This is a
targeted sample. The results do not predict the acceptance rate of
the remaining sources. Only successful, direct checks of full
original modules contribute to the cumulative list.

| Outcome | Count |
| --- | ---: |
| Checked | 193 |
| Rejected | 5 |
| Checking limit | 1 |
| 30-second timeout | 1 |

## Replay

We used ag2o704, based on `e012714e` with changes to straight-line
JIT helpers. The executable SHA-256 was
`df6effd6eac6b9177ad73324939173d5df7fae00390918cd7edc90988d7638ff`.
The agda-unimath checkout was clean at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

Use the repository root and replace FILE with one path from the log.
At most four separate processes ran at once with default reference
evaluation and checking limits. Each successful run had exit code
zero and printed the expected file path and a definition count.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```
