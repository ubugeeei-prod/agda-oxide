# Modules in instance blocks and downstream checks

The [previous 2,714 paths](../2026_12_14_library_literate_end/current.txt)
and [20 additions](additions.tsv) bring the cumulative lower bound to
[2,734 of 9,424 files](current.txt) (29.01%) across 47 projects.

| Project | Previous | Added | Current | Probed |
| --- | ---: | ---: | ---: | ---: |
| standard-library-classes | 47 | 16 | 63/98 | 18 |
| standard-library-meta | 17 | 4 | 21/75 | 6 |

Three instance modules now check after the
[module scope change](../../../decisions/1208_instance_modules.md).
The following table includes two downstream checks in standard-library-meta.

| Module | Definitions |
| --- | ---: |
| `Class.Default.Instances` | 26 |
| `Class.Semigroup.Instances` | 51 |
| `Class.Applicative.Instances` | 35 |
| `Class.MonadError` | 28 |
| `Class.MonadReader` | 31 |

The [probe log](probes.tsv) records 24 distinct files. After the
three initial checks, we selected importers whose known local
dependencies had passed. We also checked two files that previously
stopped on imports from the other project. We excluded prior
timeouts and the known checking limit in `Tactic.Eta`.

Twenty files passed, including seven modules reporting zero local
definitions. Four checks failed. `Class.Monoid.Core` stopped at
26:43 on an unresolved instance of `Semigroup`.
`Class.Traversable.Instances` stopped at 22:22 on the name `go`.
The same diagnostic blocked `Class.MonadTC` and `Reflection.Utils.Debug`.
No process exhausted a checking limit or timed out.

## Replay

We used ag2o784 at `313d22a3`. Its executable SHA-256 was
`eaa4fafa9f261e1f70b0b8974f1e0fc926b9cd22cf7dc10f2fd770bd2bbe3c54`.
Both projects were clean at their pinned revisions in the
[fixture manifest](../../../fixtures/manifest.json).

Use `ag2o check --jobs 1 --diagnostics compact` with one `--include`
option per manifest include directory in order followed by the original
path in the log. Each file ran in a separate process with reference
evaluation and default checking limits. At most three processes ran
concurrently with a 90-second timeout each.

Only a successful exit with the expected path and a definition count
contributes to the inventory. These checks do not establish upstream
Agda acceptance.
