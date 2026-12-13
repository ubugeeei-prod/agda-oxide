# New checks of agda-unimath imports

The [previous 2,205 paths](../2026_12_14_library_sequences/current.txt) and
[94 additions](additions.tsv) bring the cumulative lower bound
to [2,299 of 9,424 files](current.txt) (24.40%) across 47 projects.
The agda-unimath total is 1,422 of 3,071 files (46.30%).

The following modules had the largest definition counts in this batch.

| Module | Definitions |
| --- | ---: |
| `foundation.split-idempotent-maps` | 117 |
| `foundation.fibered-equivalences` | 99 |
| `set-theory.cumulative-hierarchy` | 89 |

The [probe log](probes.tsv) lists 100 distinct files in selection order.
Only a direct check of the original source and imports with exit status
zero, the expected path and a definition count qualifies for inclusion.

| Outcome | Count |
| --- | ---: |
| Checked | 94 |
| Rejected | 6 |
| Checking limit | 0 |
| 30-second timeout | 0 |

## Measurement scope

We used the [same ag2o714 executable, pinned inputs and procedure](../2026_12_14_library_sequences/README.md).
Across 2 batches, 193 of 200 previously uncounted paths passed.
The cumulative list adds each successful path exactly once to the
[2,106-file inventory](../2026_12_14_infix_steps/current.txt).
