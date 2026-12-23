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

## Corpus

Callgrind instruction counts for 80 corpus files, drawn at random from those
that finish within three seconds, with `a0bdf32d2` against `b07cff9aa`.

| | Before M | After M | Change |
| --- | ---: | ---: | ---: |
| Total | 337,111 | 336,822 | −0.09% |

The best file changed by −1.3% and the worst by +0.5%. In the three slowest
of them the increase is marking by the major collector, whose last slice falls
before or after the exit. The gain is therefore limited to the modules that
split large records.

**Correction.** This record first reported 8.1% and 6.7% less CPU time over
two samples. The script always ran the old build first, which
[favors the second build](../2026_12_23_settled_meta_prefix/README.md#corpus),
so those figures are withdrawn. With the order balanced, two samples of 247
files showed no difference beyond noise. Every file that finished under both
builds had identical output, and the summed peak memory did not change.
