# Recursive helper after a local import

The [previous 2,794 paths](../2026_12_14_library_agdarsec/current.txt)
and [three additions](additions.tsv) bring the cumulative lower bound
to [2,797 of 9,424 files](current.txt) (29.68%) across 47 projects.
Standard-library-meta went from 22 to 25 of 75 files.

`Class.MonadTC` previously stopped at 427:37 in the
[recursive helper batch](../2026_12_14_library_recursive_helpers/probes.tsv).
Its `where` block opens `Data.Maybe` before defining the recursive
pattern lambda `findMeta`. It now checks along with two importers.

| Module | Definitions |
| --- | ---: |
| `Class.MonadTC` | 188 |
| `Class.MonadTC.Instances` | 37 |
| `Tactic.Defaults` | 2 |

The [probe log](probes.tsv) records four distinct original files.
We checked `Class.MonadTC` and then the importers whose known local
dependencies had passed. We excluded previous timeouts and the known
checking limit in `Tactic.Eta`. The remaining importer, `Reflection.TCI`,
stopped at 70:45 on a type mismatch while checking
`applyNoConstraints ∘₂ liftTC2 R.unify`. No process exhausted a
checking limit or timed out.

## Replay

We used ag2o792, built from `270bb31c` with the mixfix module argument
change (decision 1210) and recursive local lambdas after opens (1211).
Its executable SHA-256 was
`f2d2e2afc45997ebcc54ed7ba4e7afe7c5ab65f2a7e69981486c51e5c37b4347`.
Standard-library-meta was clean at the
[pinned revision](../../../fixtures/manifest.json)
`e0a5dd0fb46df9d056b1fe1296afec14e222a8ff`.

Use `ag2o check --jobs 1 --diagnostics compact` with one `--include`
option per manifest include directory in order followed by the original
path in the log. Each file ran in a separate process with reference
evaluation and default checking limits. At most three processes ran
concurrently with a 90-second timeout each.

Only a successful exit with the expected path and a definition count
contributes to the inventory. These checks do not establish upstream
Agda acceptance.
