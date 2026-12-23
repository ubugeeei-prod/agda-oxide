# One readback table per refined context

## Instructions

Callgrind instruction counts of release builds with `--jobs 1`, before and
after the [change](../../../decisions/3729_context_readback.md). The counts of
one build repeat to within 0.05%.

| Module | Before M | After M | Change |
| --- | ---: | ---: | ---: |
| `foundation.fundamental-theorem-of-equivalence-relations` | 130,065 | 104,422 | −19.7% |
| `foundation.partitions` | 36,206 | 36,130 | −0.2% |
| `globular-types.transitive-globular-types` | 11,678 | 11,653 | −0.2% |
| `Function.Bundles` | 489 | 486 | −0.7% |
| `Data.Nat.Properties` | 2,946 | 2,946 | 0.0% |
| `Data.List.Properties` | 5,351 | 5,358 | +0.1% |
| `Cubical.Data.Nat.Properties` | 1,240 | 1,241 | 0.0% |
| `Categories.Morphism` | 1,235 | 1,234 | 0.0% |

The gain is concentrated in modules that split large records. The first
module takes about half of the time of many agda-unimath roots, because
every check starts from source.

## Paired corpus

A second and third stratified sample compared `89b2b0846` with this change
and the [settled prefix](../2026_12_23_settled_meta_prefix/README.md)
together, under the same 20-second timeout.

| Files | Before CPU s | After CPU s | Change | Accepted |
| ---: | ---: | ---: | ---: | --- |
| 247 | 1,205.98 | 1,107.99 | −8.1% | 178 → 183 |
| 203 | 1,102.50 | 1,028.41 | −6.7% | 135 → 145 |

The first row used the key before literals were added. Every file that
finished under both builds had identical output, and the summed peak memory
of those files did not change (31,152 and 31,170 MB for the first row).
