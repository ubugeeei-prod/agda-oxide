# Require complete warning lines before counting an acceptance

At `e8189882`, the [corpus collector](../bench/corpus.ml) accepted a
successful summary accompanied by `A.agda:0:1: warning: unused name`.
Integer parsing also allowed signs, hexadecimal syntax and separators.
Filtering out empty lines hid blank output and a missing final newline.

[Diag.span and the compact renderer](../../lib/diag/diag.ml) require
one-based positions and emit decimal coordinates and a final newline.
Require that representation for every warning on a zero exit. Empty
standard error still means no warnings. Preserve warning order and allow
colons in messages. Share the decimal check with the [success summary](0838_complete_corpus_summaries.md),
where zero is a valid definition count.

The [row tests](../bench/corpus_rows_test.ml) reproduced the zero-line
acceptance before the fix. A mock checker now runs through the collector
with three zero exits. A complete warning earns one acceptance with a
warning. An interrupted line yields `process_failure` and 65,537 bytes on
standard error yield `output_limit`. Both failures count as incomplete.
The test reads back the resulting rows and verifies the digest and counts.

## Evidence

A local replay checked the stored standard error of 22,511 accepted rows
in 58 readable package snapshots at `e8189882`. All passed the warning
parser, including 48 rows with warnings. The snapshot reader rejected
60 older entries before replay. No historical results were rewritten.

The original 13-case run reproduced [142 detections at 243 sites](0864_corpus_verdict_changes.md).
Sharing the decimal parser changed the sites. Hold the corrected collector
fixed for both rows below.

```sh
./x mutate .x/bench/corpus.ml .x/bench/corpus_rows_test.ml
```

| Cases | Module sites | Detected | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| [13](../bench/history/2026_12_12_corpus_warning_lines/before.txt) | 241 | 139 | 102 | 0 | 0 |
| [16](../bench/history/2026_12_12_corpus_warning_lines/after.txt) | 241 | 158 | 83 | 0 | 0 |

The added checks catch a one-byte increase in the output limit, skipped
batch collection, corrupt row serialization and a reversed digest check.
The mutation run covers the module with the row suite alone. All 16 row
cases, the separate 13 integration cases and the bench format check passed
with two Dune jobs. No test waits for a real 30-second timeout.
