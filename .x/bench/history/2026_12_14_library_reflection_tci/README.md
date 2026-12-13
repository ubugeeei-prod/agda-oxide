# Reflection.TCI and its importers

The [previous 2,797 paths](../2026_12_14_library_monad_tc/current.txt)
and [13 additions](additions.tsv) bring the cumulative lower bound to
[2,810 of 9,424 files](current.txt) (29.82%) across 47 projects.
Standard-library-meta went from 25 to 38 of 75 files.

The [previous batch](../2026_12_14_library_monad_tc/probes.tsv)
stopped at 70:45 in `Reflection.TCI` when checking
`applyNoConstraints ∘₂ liftTC2 R.unify`. The module now checks 36
definitions. Twelve importers also passed, including
`Tactic.Solver.Algebra` (118 definitions), `Reflection.Tactic` (47)
and `Reflection.Utils` (imports only).

## Selection and outcomes

The [probe log](probes.tsv) lists 20 distinct files. After checking
`Reflection.TCI`, we selected importers whose known local dependencies
had passed. We excluded prior timeouts and the known checking limit
in `Tactic.Eta`. Seven probes failed. No process exhausted a checking
limit or timed out.

| Module | First diagnostic |
| --- | --- |
| `Tactic.Derive.TestTypes` | Unsupported verbosity option at 2:1 |
| `Tactic.Rewrite` | Operator application at 162:6 |
| `Tactic.Inline` | No matching record in scope at 60:11 |
| `Tactic.Existentials` | Function type mismatch at 32:7 |
| `Tactic.ByEq` | Unsupported unquoting of a pattern lambda at 28:7 |
| `Tactic.Solver.Ring.Core` | Unknown type in a pattern at 163:15 |
| `Reflection.Utils.TCI` | Application of a term without a function type at 54:39 |

## Replay

We used ag2o793, built from `f2bb6709` with the partial application
change from decision 1212. Its executable SHA-256 was
`e6818be6749910473c39e70d760f70bc363664f4c85fc71dbc778524941c6c59`.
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
