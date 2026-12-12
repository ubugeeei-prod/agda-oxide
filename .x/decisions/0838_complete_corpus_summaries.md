# Require a complete success record for a corpus check

At `0f4954c2` a checker that exited zero after writing only
`checked A.agda (` earned an acceptance. The reproducer failed in the
[row tests](../bench/corpus_rows_test.ml) before the fix. Validate the
whole line emitted by [the CLI](../../agda-oxide/bin/cli.ml), including
the requested file, a nonnegative decimal definition count in its
printed form and a final newline. Extra output also invalidates the
record. Keep the existing rules for warnings and nonzero exits.

A malformed success record is a process failure. Preserve its output
and exit code, count it as incomplete and fail the run after writing
the snapshot. The [collector integration test](../bench/corpus_test.ml)
runs a mock checker on three files and verifies one acceptance, one
internal failure and one truncated response with exit code zero.

## Focused mutation evidence

Isolate row tests from the temporary Git repositories that the
integration suite creates. Hold the corrected implementation fixed and
run the following command with the two classification cases, then with
all eight cases.

```sh
./x mutate .x/bench/corpus.ml .x/bench/corpus_rows_test.ml
```

| Row tests | Module sites | Detected | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Classification](../bench/history/2026_12_12_corpus_rows/classification.txt) | 224 | 21 | 203 | 0 | 0 |
| [Extended](../bench/history/2026_12_12_corpus_rows/extended.txt) | 224 | 82 | 142 | 0 | 0 |

The extended cases cover binary output, signals, warning counts,
incomplete checks, package totals, tracked source boundaries and
comparison inputs. The denominator includes the whole module, including
filesystem operations and subprocesses outside the focused suite.
Run the 12 integration cases separately. Both suites and the bench
format check passed with two Dune jobs.

The success line identifies the checked file and claims a count.
Verifying the number of definitions independently remains outside the
collector's evidence.
