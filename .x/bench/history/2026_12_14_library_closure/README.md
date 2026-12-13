# Additional dependency checks in agda-unimath

The [previous 2,299 paths](../2026_12_14_library_imports/current.txt) and
[68 additions](additions.tsv) bring the cumulative lower bound
to [2,367 of 9,424 files](current.txt) (25.12%) across 47 projects.
The agda-unimath total is 1,490 of 3,071 files (48.52%).

The following modules had the largest definition counts in this batch.

| Module | Definitions |
| --- | ---: |
| `elementary-number-theory.divisibility-integers` | 150 |
| `elementary-number-theory.modular-arithmetic` | 106 |
| `foundation.types-with-decidable-existential-quantifications` | 93 |

The [probe log](probes.tsv) lists 72 distinct files in selection order.
Only a direct check of the original source and imports with exit status
zero, the expected path and a definition count qualifies for inclusion.

| Outcome | Count |
| --- | ---: |
| Checked | 68 |
| Rejected | 4 |
| Checking limit | 0 |
| 30-second timeout | 0 |

## Measurement scope

We used the [same ag2o714 executable, pinned inputs and procedure](../2026_12_14_library_sequences/README.md).
Across 3 batches, 261 of 272 previously uncounted paths passed.
The cumulative list adds each successful path exactly once to the
[2,106-file inventory](../2026_12_14_infix_steps/current.txt).

The search ended when no untried agda-unimath module outside the
excluded paths had all its known local imports checked. This is a
stopping point for the dependency-based selection procedure. The
remaining source files did not all receive direct checks.
