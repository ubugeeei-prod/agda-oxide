# Verify both execution slots before showing paired measurements

At `07bd2078`, the [dashboard](../bench/dashboard.ml) displayed a paired
comparison even when both variants claimed to have run first. The two
lists of pair identifiers matched, but the CSV order column went unused.
The new [regression case](../bench/dashboard_test.ml) failed before the
fix because the renderer accepted the repeated slot.

Group the selected workload by pair identifier and give each pair two
slots. Require one before sample and one after sample, each with positive
wall time, in distinct slots 1 and 2. Either variant may run first. CSV
rows may be reordered. Compute the two medians after checking every pair.
The check cannot establish how the measurements were taken or whether
the two processes returned equivalent output.

## Evidence

A local probe used the displayed verification date and counts (138
modules with tests and specifications and 4,524 cases), the [package
report](../bench/history/2026_12_13_package_coverage_5b691046/results.json)
and the [raw serial samples](../bench/history/2026_12_11_shared_import_state/trunk_samples.csv).
The result matched the [tracked SVG](../bench/dashboard.svg) byte for
byte. This replay did not run a new full verification.

The original eight cases detected 74 of 154 mutants. The changed pairing
code has a different set of sites. Hold that implementation fixed and
run the following command with the old and extended suites.

```sh
./x mutate .x/bench/dashboard.ml .x/bench/dashboard_test.ml
```

| Cases | Sites | Detected | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| [8](../bench/history/2026_12_13_dashboard_pairs/before.txt) | 150 | 71 | 79 | 0 | 0 |
| [12](../bench/history/2026_12_13_dashboard_pairs/after.txt) | 150 | 97 | 53 | 0 | 0 |

The extended cases detect zero pair identifiers and durations, excess
test or specification counts, incorrect acceptance and warning bounds,
and missing chart labels and bars. The survivors include buffer sizing,
hash randomization and SVG layout coordinates. All 12 dashboard cases
and the bench format check passed with two Dune jobs.
