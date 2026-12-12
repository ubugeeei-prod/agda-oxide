# Test offsetting package verdicts by source path

With three files accepted and three rejected, a second run can lose two
previously accepted files and gain two others. A comparison must expose
all four changes. The [row tests](../bench/corpus_rows_test.ml) reverse
the input order and reuse basenames under different directories. They
check the exact paths and directions in `changes` and require both
unchanged files to contribute to `transitions`.

Use small temporary schema 1 reports so mutation tests exercise the same
reader and comparison as the command without building Git checkouts.
Changing the timeout or a shared dependency pin must prevent comparison
even when every row matches. The reports omit the optional row digest
to exercise the checks for missing files, invalid source extensions and
stale acceptance counts. The [collector suite](../bench/corpus_test.ml)
continues to check digests and real history separately.

## Mutation evidence

At `938314be`, keep the collector, comparison and report format unchanged
and run the same command before and after adding three cases.

```sh
./x mutate .x/bench/corpus.ml .x/bench/corpus_rows_test.ml
```

| Row cases | Module sites | Detected | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| [10](../bench/history/2026_12_12_corpus_summary_counts/after.txt) | 243 | 101 | 142 | 0 | 0 |
| [13](../bench/history/2026_12_12_corpus_verdict_changes/after.txt) | 243 | 142 | 101 | 0 | 0 |

The baseline rerun matched the [previous run](0855_corpus_summary_counts.md)
byte for byte. The additional cases detect all 11 previously surviving
mutants in `compare_fixture`, including a subtraction in the transition
counter, an inverted change predicate and skipped input checks. The
remaining 101 survivors across the module include size limits, metadata
checks and collection paths outside these cases.

Both 13-case suites and the bench formatting check passed with two
Dune jobs. Only the row suite ran against mutants.
