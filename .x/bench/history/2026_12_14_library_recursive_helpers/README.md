# Recursive helpers in class implementations

The [previous 2,786 paths](../2026_12_14_library_parser_combinators/current.txt)
and [four additions](additions.tsv) bring the cumulative lower bound to
[2,790 of 9,424 files](current.txt) (29.61%) across 47 projects.
Standard-library-classes went from 63 to 66 of 98 files and
standard-library-meta from 21 to 22 of 75.

The first two checks previously stopped on the recursive name `go`.
After the [local lambda change](../../../decisions/1209_recursive_where.md)
both check along with a public import and a reflection helper.

| Module | Definitions |
| --- | ---: |
| `Class.Traversable.Instances` | 15 |
| `Class.Measurable` | 29 |
| `Class.Traversable` | 0 |
| `Reflection.Utils.Debug` | 31 |

The [probe log](probes.tsv) records six original files. We selected
the two affected modules and importers whose known local dependencies
had passed. These included two checks in standard-library-meta that
previously failed while importing `Class.Traversable.Instances`.
We skipped earlier timeouts and the known checking limit in `Tactic.Eta`.

Two checks failed. `Test.Measurable` stopped at 20:3 on an unresolved
instance, and `Class.MonadTC` stopped at 427:37 on the name `findMeta`.
No process exhausted a checking limit or timed out.

## Replay

We used ag2o789, built from `306c4050` with the change in decision 1209.
Its executable SHA-256 was
`306215fa5a20cbf089fa763381533684edb5d1bf6dcf6deb3fdee1c8f7cab465`.
Both projects were clean at the pinned revisions in the
[fixture manifest](../../../fixtures/manifest.json).

Use `ag2o check --jobs 1 --diagnostics compact` with one `--include`
option per manifest include directory in order followed by the original
path in the log. Each file ran in a separate process with reference
evaluation and default checking limits. At most three processes ran
concurrently with a 90-second timeout each.

Only a successful exit with the expected path and a definition count
contributes to the inventory. These checks do not establish upstream
Agda acceptance.
