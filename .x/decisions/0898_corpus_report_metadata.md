# Check warning counts across a focused corpus comparison

At `ff0fa3d9`, a comparison could select one package from a report in
which a different package claimed two accepted files with warnings but
only one acceptance. The [row regression](../bench/corpus_rows_test.ml)
reproduced this with otherwise balanced totals.

Apply the [dashboard inventory rules](0817_dashboard_fixture_counts.md)
when [reconciling package summaries](0855_corpus_summary_counts.md).
Every fixture needs a name and at least one file. When the warning
count is present, require a nonnegative value no greater than the
accepted count. The selected fixture still has its exact count checked
against its rows. For other packages the report can only establish
bounds without opening extra row files. Keep supporting older reports
that omit the optional count.

## Evidence

A local replay across 46 tracked reports with fixtures accepted the same
66 package snapshots covering 51,524 rows before and after the change.
Both runs rejected the same 60 older entries. One report had no fixtures
and was excluded.

The original 16 cases reproduced the [previous result](0873_corpus_warning_lines.md)
of 158 detections at 241 sites. Hold the corrected collector fixed for
the two runs below.

```sh
./x mutate .x/bench/corpus.ml .x/bench/corpus_rows_test.ml
```

| Cases | Module sites | Detected | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| [16](../bench/history/2026_12_13_corpus_report_metadata/before.txt) | 249 | 164 | 85 | 0 | 0 |
| [19](../bench/history/2026_12_13_corpus_report_metadata/after.txt) | 249 | 175 | 74 | 0 | 0 |

The additional cases check the warning boundary, a one-file legacy
package and malformed metadata including zero limits, incorrect JSON
types and a 64-character digest containing non-hexadecimal digits.
The remaining mutants include the report size limit and unrelated
collection paths. The 19 row cases, 13 separate integration cases and
bench format check passed with two Dune jobs.
