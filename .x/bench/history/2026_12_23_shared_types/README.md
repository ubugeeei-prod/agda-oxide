# Types that share their parts

Release builds of `8b10b5d26` before and after the
[change](../../../decisions/3749_shared_types.md), on a 32-vCPU testbox.

## Scaling

One module with `id : {A : Set} → A → A` and a term `id id … zero`, checked
under a 20-second timeout. Every row that finished was accepted.

| Copies of `id` | Before s | After s |
| ---: | ---: | ---: |
| 16 | 0.00 | 0.00 |
| 31 | timeout | 0.00 |
| 64 | timeout | 0.00 |
| 128 | timeout | 0.00 |
| 256 | timeout | 0.00 |
| 512 | timeout | 5.11 |

## Corpus

Callgrind instruction counts for 76 files drawn at random from those that
finish within three seconds: 252,607 M → 252,671 M (+0.03%). The files range
from −0.5% to +0.6%. In the files that grew most, the increase is marking by
the major collector, whose last slice falls before or after the exit.

A paired run of 247 files gave no difference in output on any file that
finished under both builds. Its CPU times are not reported, because the
script [favored the second build](../2026_12_23_settled_meta_prefix/README.md#corpus).
