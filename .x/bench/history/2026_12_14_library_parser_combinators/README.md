# Parser combinators and large signature domains

The [previous 2,781 paths](../2026_12_14_library_list_imports/current.txt)
and [five additions](additions.tsv) bring the cumulative lower bound to
[2,786 of 9,424 files](current.txt) (29.56%) across 47 projects.
agdarsec went from 18 to 23 of 27 files.

The [record field batch](../2026_12_14_library_record_levels/probes.tsv)
stopped on a lambda pattern in `Text.Parser.Combinators` and an omitted
domain in `Text.Parser.Monad`. Both now check alongside three importers.

| Module | Definitions |
| --- | ---: |
| `Text.Parser.Combinators` | 158 |
| `Text.Parser.Monad` | 162 |
| `Text.Parser.Combinators.Char` | 104 |
| `Text.Parser.Combinators.Numbers` | 80 |
| `Text.Parser.JSON` | 97 |

The successful check of `Text.Parser.Combinators` emitted a deprecation
warning for `List.any` at 258:43.

The [probe log](probes.tsv) records ten distinct files. We rechecked five
earlier rejections across four projects and selected importers whose
known local dependencies had passed. We excluded earlier timeouts.

Five checks failed. The module applications in `Text.Parser` and
`Text.Parser.Polymorphic` reported six arguments for a module expecting
four. Equality reached `cong-canonical` at 630:26 after previously
stopping at 202:8. The diagnostics at `Calf.Prelude` 13:52 and
TypeTopology's `Dominance.Lifting` 47:15 were unchanged. No process
exhausted a checking limit or timed out.

## Replay

We used ag2o786, built from `d8765cfa` with the second projection
change (decision 1207), [lambda pattern relevance](../../../decisions/1202_irrelevant_lambda_fields.md)
and [omitted domain inference](../../../decisions/1205_unused_domain_sort.md).
Its executable SHA-256 was
`ffd769aabf4d31c519ae2a5b9cb03bec54f6f6cdb2572c664ae6f0a8cc7f1b9b`.
All four projects were clean at their pinned revisions in the
[fixture manifest](../../../fixtures/manifest.json).

Use `ag2o check --jobs 1 --diagnostics compact` with one `--include`
option per manifest include directory in order followed by the original
path in the log. Each file ran in a separate process with reference
evaluation and default checking limits. At most three processes ran
concurrently with a 90-second timeout each.

Only a successful exit with the expected path and a definition count
contributes to the inventory. These measurements do not establish
upstream Agda acceptance.
