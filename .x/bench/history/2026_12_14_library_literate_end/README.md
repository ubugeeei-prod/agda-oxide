# TypeTopology files ending in a LaTeX code block

The [previous 2,694 paths](../2026_12_14_library_repeated_patterns/current.txt)
and [20 additions](additions.tsv) bring the cumulative lower bound to
[2,714 of 9,424 files](current.txt) (28.80%) across 47 projects.
TypeTopology went from 355 to 375 of 1,035 files (36.23%).

Three original sources end inside a LaTeX code block. The
[earlier probes](../2026_12_14_library_probes/probes.tsv) stopped at the
opening marker of each final block. The scanner now includes all code
through the end of each file.

| Module | Opening marker | Checked definitions |
| --- | --- | ---: |
| `Integers.Order` | 798:1 | 266 |
| `UF.SetTrunc` | 18:1 | 8 |
| `deprecated.Categories.Functor` | 3:1 | 183 |

The [probe log](probes.tsv) records 21 distinct files. After the three
initial checks, we selected importers whose known local dependencies
had passed. We skipped previous timeouts. Seventeen importers passed,
including three index modules that check their imports and report zero
local definitions. The remaining importer, `Rationals.Type`, failed
at 321:74 while checking the type of `numerator-zero-is-zero`. No
process exhausted a checking limit or timed out.

## Replay

We used ag2o783, built from `a18f6fcb` with the fixed-parameter
natural recursion change (decision 1203), fresh field squares (1204)
and the literate scanner change (1206). Its executable SHA-256 was
`2575ad72d020578b925ab72261948aac15f5d1bcfa6429a9edcf7d39b814ed8d`.
The TypeTopology checkout was clean at
`db9692d2733ffa5dca6256b6ad35e61cc53ccce3`.

Run each original path from the log in a separate process with
reference evaluation and default checking limits. At most three
processes ran concurrently with a 90-second timeout each.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/type_topology/source FILE
```

Only a successful exit with the expected path and a definition count
contributes to the inventory. These checks do not establish upstream
Agda acceptance.
