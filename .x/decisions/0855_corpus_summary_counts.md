# Reconcile corpus summaries before comparing a package

At `dd2d1c5d`, comparison accepted a report in which one checker crashed
but the run claimed zero incomplete checks. The [integration case](../bench/corpus_test.ml)
changes only `summary.incomplete` from one to zero. The package rows
and their digest still match, so [row integrity](0800_corpus_snapshot_integrity.md)
alone cannot detect the discrepancy.

Check each report independently. Require distinct fixture names and
nonnegative outcome counts that sum to the fixture total. Derive
incomplete checks by subtracting accepted and rejected files from that
total. Guard additions against integer overflow and reconcile total,
accepted and incomplete counts with the run summary.

[Focused comparisons](0831_focused_package_checks.md) can still compare
one package against a larger run. Only the selected package needs a row
file. Counts for other packages must agree with the report, but verifying
them against their underlying rows would require those files.

## Evidence

Both versions of the snapshot reader accepted the same 41 package
snapshots covering 28,439 rows across the tracked history at `dd2d1c5d`.
Both rejected the same 60 older entries. This local replay considered
33 reports with fixtures and skipped one file without fixtures.

Hold the corrected implementation fixed and run the [row suite](../bench/corpus_rows_test.ml)
before and after adding two cases for grouped counts and invalid inputs.

```sh
./x mutate .x/bench/corpus.ml .x/bench/corpus_rows_test.ml
```

| Cases | Module sites | Detected | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| [8](../bench/history/2026_12_12_corpus_summary_counts/before.txt) | 243 | 82 | 161 | 0 | 0 |
| [10](../bench/history/2026_12_12_corpus_summary_counts/after.txt) | 243 | 101 | 142 | 0 | 0 |

The mutation run covers the whole module with the row suite alone.
The 13 Git-backed integration cases ran separately. Both suites and
the bench format check passed with two Dune jobs.
