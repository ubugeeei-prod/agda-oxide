# Indexed tail descent control

Compare the OxCaml 5.4.0+ox development build at `dd2d1c5d` with
the same checkout plus [decision 0851](../../../decisions/0851_indexed_tail_descent.md)
on Darwin arm64. Use the pinned standard library v2.4 `src` directory
as `SRC`. The affected substitution module stops at different
declarations in the two builds. Its dependency `Data.Vec.Properties`
exercises indexed recursion with the same successful result.

Run each build as a fresh process with
`agx check --jobs 1 --safe --include SRC SRC/Data/Vec/Properties.agda`.
Each invocation returned an identical 275-definition summary. Discard
one warm-up pair, alternate the build order and collect nine pairs
with `/usr/bin/time -lp`. [Samples](control.csv) give these medians.

| Measure | Before | After |
|---|---:|---:|
| Wall seconds | 0.84 | 0.84 |
| User CPU seconds | 0.79 | 0.79 |
| Peak RSS bytes | 143,572,992 | 143,704,064 |
| Retired instructions | 6,782,759,619 | 6,786,793,165 |

Median RSS increased by 128 KiB and retired instructions by 0.06%.
Both remain within the range of the baseline observations.
