# Check ignored library files before publishing package results

At `d895efd9`, the collector rejected ignored Agda sources but missed
ignored `.agda-lib` files. The [CLI](../../agda-oxide/bin/cli.ml) reads
flags and include directories from the library that owns a module. A
local check of `module A where` succeeded, then reported `OptionError`
after adding a library with an unknown flag. The same check succeeded
with `--no-libraries`. Git status can stay clean during this change.

Check for ignored sources and library files in each fixture and its
dependencies before starting and again before writing `results.json`.
Check ignored sources in both modes. Skip library files when library
discovery is disabled. The scan treats the entire pinned checkout as
input, including files that might be reached through an import.
Observing both boundaries cannot detect a file added and removed
between them.

The [integration case](../bench/corpus_test.ml) reproduced a published
acceptance when a mock checker created an ignored library during the
run. The corrected collector retains the per-file evidence, withholds
the report and refuses a retry before creating a new output directory.
The same fixture still works with `--no-libraries`. A read-only scan
found no ignored sources or library files in the five local fixture
checkouts. No package counts were recomputed.

## Mutation evidence

The original suite reproduced the [previous result](0898_corpus_report_metadata.md)
of 175 detections at 249 sites. Hold the corrected implementation fixed
for the following two runs.

```sh
./x mutate .x/bench/corpus.ml .x/bench/corpus_rows_test.ml
```

| Cases | Module sites | Detected | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| [19](../bench/history/2026_12_13_ignored_libraries/before.txt) | 250 | 175 | 75 | 0 | 0 |
| [21](../bench/history/2026_12_13_ignored_libraries/after.txt) | 250 | 181 | 69 | 0 | 0 |

The new row cases detect all three mutations of the ignored input
check and three mutations of include directory validation. The 21 row
cases, 14 separate integration cases and bench format check passed
with two Dune jobs.
