# Record path assignment

Repeat the [projected path control](../2026_12_12_projected_path_inference/README.md)
on Darwin arm64, OxCaml 5.4.0+ox. Use the same Cubical v0.9
`Foundations.Equiv.Properties` command, one warm-up per build and
[nine alternating pairs](control.csv). Check that each fresh CLI emits
the same successful 82-definition summary. The baseline is `938314be`.
The candidate includes both projected paths and
[record path assignment](../../../decisions/0868_record_path_assignment.md).
This measures their cumulative cost.

| Build | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.24 | 0.22 | 51,593,216 | 2,073,264,823 |
| After | 0.24 | 0.22 | 51,625,984 | 2,073,760,989 |

Median RSS increased by 32 KiB, instructions by 0.024%. Wall and
user medians were unchanged. Other validation ran concurrently.
