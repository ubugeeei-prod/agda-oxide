# Dependent families and their importers

The [previous 2,446 paths](../2026_12_14_mixed_locals/current.txt) and
[79 additions](additions.tsv) bring the cumulative lower bound
to [2,525 of 9,424 files](current.txt) (26.79%) across 47 projects.
The agda-unimath total is 1,648 of 3,071 files (53.66%).

The following modules had the largest definition counts in this batch.

| Module | Definitions |
| --- | ---: |
| `order-theory.finitely-graded-posets` | 122 |
| `univalent-combinatorics.2-element-types` | 93 |
| `elementary-number-theory.bezouts-lemma-natural-numbers` | 83 |

The [probe log](probes.tsv) lists 80 distinct files in selection order.
Only a direct check of the original source and imports with exit status
zero, the expected path and a definition count qualifies for inclusion.

| Outcome | Count |
| --- | ---: |
| Checked | 79 |
| Rejected | 0 |
| Checking limit | 1 |
| 60-second timeout | 0 |

## Replay

We used the [same checker](../2026_12_14_mixed_locals/README.md)
as the preceding snapshot. The ag2o745 executable had SHA-256
`5a963e6b1111ab2d96eb800a2c9022dcd4c02377348acc7eb596418b3bdc3803`.
The agda-unimath checkout was clean at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

Run each path from the log in a separate process with default limits
and reference evaluation.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```

At most four processes ran concurrently. We selected up to 12 paths
per round. We required the known local imports to have passed before
that round and favored modules with many importers. We excluded prior
probes including `finite-group-theory.transpositions`. The resulting sample
does not predict the acceptance rate of the rest of the corpus.

## Combined checks

The same `01a61496` checker passed all [774 known Cubical modules](../2026_12_14_ordinal_base/checked.txt)
on `f92da774` under the default limits. Run `ag2o check --jobs 1 --diagnostics compact --include ROOT FILE`
on 72 original files and 22 modules containing only a module header and
imports. The 727 imports and 72 direct paths cover 774 distinct originals
after deduplication. The import modules do not count towards coverage.
The same set of 774 modules passed again after [the blocked call
optimization](../2026_12_14_blocked_reads/README.md) at `b9e1d4dc`.

The standard library replay used `--eval-mode reference --jobs 2` with up
to 512 paths per invocation. All 1,187 results and stderr matched the
previous run byte for byte. Separately, 142 project Agda files passed
with identical output in reference, native, cached and projection modes.
The additional projects total above remains cumulative.
