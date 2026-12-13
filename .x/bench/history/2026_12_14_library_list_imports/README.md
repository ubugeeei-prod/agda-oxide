# TypeTopology lists and their importers

The [previous 2,734 paths](../2026_12_14_library_instance_scopes/current.txt)
and [47 additions](additions.tsv) bring the cumulative lower bound to
[2,781 of 9,424 files](current.txt) (29.51%) across 47 projects.
TypeTopology went from 375 to 422 of 1,035 files (40.77%).

`MLTT.List` previously stopped at 288:47 on an unresolved implicit
argument in `delete`. It now checks 142 definitions. Forty-six
importers passed as well, including eleven modules in EffectfulForcing,
nine in InductiveBars and nine in Games. Four files checked their imports
and reported zero local definitions.

## Selection and outcomes

The [probe log](probes.tsv) records 52 distinct original files.
We first checked `MLTT.List`, then selected importers whose known local
dependencies had passed. We skipped earlier timeouts.

Four checks failed with typing diagnostics. One module exhausted the
default checking budget. No process timed out.

| Module | First diagnostic |
| --- | --- |
| `MonadOnTypes.NonEmptyList` | No `Canonical-Map` instance at 156:7 |
| `DiscreteGraphicMonoids.Free` | Name out of scope at 302:8 |
| `Games.FiniteHistoryDependentRelativeMonadic` | Unresolved implicit argument at 446:21 |
| `EffectfulForcing.Internal.SystemT` | Type mismatch at 166:30 |
| `EffectfulForcing.MFPSAndVariations.Internal` | Checking limit (exit 3) |

## Replay

We used ag2o785, built from `d8765cfa` with the second projection
change from decision 1207. Its executable SHA-256 was
`c5eae831375ec3b96c3c890f0ce06a21c06ee465729d1609264b4c5525db7211`.
The TypeTopology checkout was clean at
`db9692d2733ffa5dca6256b6ad35e61cc53ccce3`.

Run each original path from the log in a separate process with reference
evaluation and default checking limits. At most three processes ran
concurrently with a 90-second timeout each.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/type_topology/source FILE
```

Only a successful exit with the expected path and a definition count
contributes to the inventory. These checks do not establish upstream
Agda acceptance.
