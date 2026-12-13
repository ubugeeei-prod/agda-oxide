# Decompositions and their importers

The [previous 2,667 paths](../2026_12_14_library_record_levels/current.txt)
and [15 additions](additions.tsv) bring the cumulative lower bound to
[2,682 of 9,424 files](current.txt) (28.46%) across 47 projects.
The agda-unimath total is 1,792 of 3,071 files (58.35%).

Three modules previously stopped at an unresolved implicit argument
in the [graphs batch](../2026_12_14_library_graphs/probes.tsv).
All three now check, along with ten direct and two indirect importers.

| Module | Earlier location | Checked definitions |
| --- | --- | ---: |
| `foundation.pi-decompositions` | 315:5 | 89 |
| `foundation.sigma-decompositions` | 411:5 | 202 |
| `foundation.relaxed-sigma-decompositions` | 304:5 | 162 |

## Selection and outcomes

We checked the three modules first, then selected importers whose
known local dependencies had already passed. We also checked eight
other files that had previously stopped on unresolved implicit
arguments. We skipped earlier timeouts.

The [probe log](probes.tsv) lists 24 distinct files. Fifteen passed.
The eight additional rechecks produced the same diagnostics as
before. One importer, `foundation.fundamental-theorem-of-equivalence-relations`,
exhausted the checking budget (exit 3). No process timed out.

## Replay

We used ag2o774, built from `492f615b` with the JIT primitive
recursion change (decision 1193), the `Setω` record check (1196)
and pair reconstruction through retained projection calls (1194).
Its executable SHA-256 was
`c9ba7defdc84c276e407ccafad91c741468376fd83b9e9b2531356b3298a6bf6`.
The agda-unimath checkout was clean at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

Run each original path from the log in a separate process with
reference evaluation and default checking limits. At most three
processes ran concurrently with a 90-second timeout each.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```

Only a successful exit with the expected path and a definition count
contributes to the inventory. These measurements do not establish
upstream Agda acceptance.
