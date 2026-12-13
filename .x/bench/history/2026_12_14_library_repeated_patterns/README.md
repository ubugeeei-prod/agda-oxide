# Repeated pattern variables and their importers

The [previous 2,682 paths](../2026_12_14_library_decompositions/current.txt)
and [12 additions](additions.tsv) bring the cumulative lower bound to
[2,694 of 9,424 files](current.txt) (28.59%) across 47 projects.

| Project | Previous | Added | Current | Probed |
| --- | ---: | ---: | ---: | ---: |
| abstract-binding-trees | 8 | 7 | 15/101 | 23 |
| agda-unimath | 1,792 | 4 | 1,796/3,071 | 4 |
| TypeTopology | 354 | 1 | 355/1,035 | 1 |

We rechecked three modules where the [Miller batch](../2026_12_14_library_miller/probes.tsv)
reported a repeated pattern variable.
We also checked 25 importers whose known local dependencies
had all passed. These included two earlier rejections from experimental
and sub-normal-form directories.

| Module | Variable | Earlier location | Checked definitions |
| --- | --- | --- | ---: |
| `ScopedTuple` | `tt` | 50:15 | 34 |
| `elementary-number-theory.greatest-common-divisor-integers` | `zero-ℤ` | 300:24 | 63 |
| `Ordinals.WellOrderArithmetic` | `*` | 100:38 | 160 |

The [probe log](probes.tsv) lists 28 distinct original files.
We skipped previous timeouts and stopped when no new importer of
these modules had all its known local dependencies checked.

| Outcome | Count |
| --- | ---: |
| Checked | 12 |
| Rejected | 16 |
| Checking limit | 0 |
| 90-second timeout | 0 |

## Replay

We used ag2o776, built from `7f9d2f98` with the
[transport readback](../../../decisions/1195_transport_readback.md)
and [repeated pattern variable](../../../decisions/1197_repeated_pattern_variables.md)
changes. Its executable SHA-256 was
`a959b5933c5b3976fd1b42037b507460623a1495bfbf92371f3d38831b46c8dc`.
Each sampled project was clean at its pinned revision in the
[fixture manifest](../../../fixtures/manifest.json).

Use `ag2o check --jobs 1 --diagnostics compact` with one `--include`
option per manifest include directory in order followed by the original
path in the log. Each file ran in a separate process with reference
evaluation and default checking limits. At most three processes ran
concurrently.

Only a successful exit with the expected path and a definition count
contributes to the inventory. These measurements do not establish
upstream Agda acceptance.
