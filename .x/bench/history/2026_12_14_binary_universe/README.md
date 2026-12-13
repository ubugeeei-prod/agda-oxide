# Univalence in the binary universe

The [combined inventory](checked.txt) adds three original files to
the [previous 785](../2026_12_14_weak_equivalence/checked.txt).
The Cubical f92da774 lower bound is now 788 of 1,257 files
(62.69%).

| Module under Cubical | Checked definitions |
| --- | ---: |
| `Foundations.Univalence.Universe` | 26 |
| `Data.FinSet.Binary.Small.Properties` | 47 |
| `Data.FinSet.Binary.Small` | 0 |

The first module previously stopped at 64:28 inside `El-un-equiv`.
The second applies that module to `Binary`. The third is the public
importer. Agda 2.8.0 accepted all three using
`--no-default-libraries` and the original `cubical.agda-lib` flags.
The four [Ag2O evaluator checks](modes.tsv) produced identical
output for every added file.

## Selection

The [probe log](probes.tsv) records 33 distinct targets in this batch.
We used imports to select files whose known local dependencies had
passed. We checked each original source in a separate process with
default checking limits and at most two concurrent processes.
A timeout records that the process exceeded its wall-clock limit
and contributes no checked file.

| Outcome | Files |
| --- | ---: |
| Checked | 3 |
| Rejected | 21 |
| Checking limit | 5 |
| Timeout | 4 |

## Replay

The 1,257 Agda sources under `Cubical/` and `cubical.agda-lib` matched
the Git blobs at `f92da774dd687f717fd0db4e095768e1b73c7a8f`. The integrated Ag2O
executable used for this batch at `e55ef9fa` had SHA-256
`fab0e3256f457f25b7c5ea8795e951ceefb0869f1e4831fb1a93885b134e89fd`.

Run `ag2o check --jobs 1 --diagnostics compact --include ROOT FILE`
with the original source path. For the added files also pass
`--eval-mode MODE` with each of `reference`, `cached`, `native` and
`projection`. Only successful checks reporting the expected original
path and a definition count contribute to the inventory.
