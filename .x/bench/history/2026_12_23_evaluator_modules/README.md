# Split the evaluator without changing its cost

Nine commits move steps of `core/eval` and `core/term` into modules of
their own and name the parts of long functions. They should not change any
result, step count or cost. The comparison is between `78fd422b9` and the
same nine commits on top of it, before they were rebased, in release builds
on one 32-core testbox.

## Results and exact steps

| List | Files | Differing results or step counts |
| --- | ---: | ---: |
| standard library | 151 | 0 |
| TypeTopology | 115 | 0 |
| agda-unimath | 149 | 0 |
| Cubical | 155 | 0 |

`agx check` ran on 14,727 files with a limit of 20 seconds, 30 at a time.
Ten outputs differed: files near the limit, and specifications that the
commits edit. All ten agree between the two builds when checked again
with a limit of 240 seconds.

## Allocation and instructions

Minor words over the whole lists, and instructions counted by callgrind over
the first 12 files of each list.

| List | Minor words before | after | Instructions before | after | Ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| standard library | 7,388,480,235 | 7,388,455,045 | 12,211,133,238 | 12,202,662,980 | 0.9993 |
| TypeTopology | 28,913,792,844 | 28,913,792,844 | 176,133,829,674 | 176,033,696,549 | 0.9994 |
| agda-unimath | 65,940,992,281 | 65,940,992,281 | 48,317,530,338 | 48,280,187,082 | 0.9992 |
| Cubical | 6,761,764,423 | 6,761,477,961 | 25,507,896,390 | 25,444,182,959 | 0.9975 |

## CPU time

Twelve files from Cubical, the standard library and graded type theory, 0.18
to 5.2 seconds each, ran 12 times per build in rotated order. The sum
of the medians is 0.997 of the original. A second copy of the original
build gives 0.998, so the timing shows no difference.
