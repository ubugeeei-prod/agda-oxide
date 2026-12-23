# Minor heaps of crowded batches

Release builds on a 32-vCPU Linux machine with the default number of workers,
before and after the [change](../../../decisions/3738_crowded_minor_heap.md).
Runs alternate between the builds. Output was identical in every run.

| Batch | Runs each | Wall s | CPU s | Peak RSS MB |
| --- | ---: | ---: | ---: | ---: |
| 40 smallest files of `Data`, standard library | 12 | 3.21 → 2.46 (−23%) | 37.3 → 22.5 | 1,922 → 2,646 |
| 96 files, standard library | 6 | 5.61 → 4.23 (−25%) | 81.5 → 53.2 | 2,814 → 3,780 |
| 64 files of `Cubical.Data` | 6 | 2.73 → 1.99 (−27%) | 56.9 → 38.2 | 2,047 → 2,692 |
| 40 files of `order-theory`, agda-unimath | 3 | 26.35 → 18.91 (−28%) | 429.6 → 289.5 | 8,847 → 12,834 |

Each row gives the run with the median wall time. The slowest run after the
change was faster than the fastest run before it in every batch. The Cubical
batch exits with 1 under both builds.

## Choosing the size and the number of workers

Best of two runs over 64 standard library files, as wall seconds and peak
RSS in MB.

| Workers | Default (1 Mi) | 2 Mi | 4 Mi | 8 Mi | 16 Mi |
| ---: | --- | --- | --- | --- | --- |
| 32 | 4.32, 2,546 | 3.60, 3,022 | 3.25, 3,538 | 3.01, 4,455 | 2.94, 6,413 |
| 16 | 2.93, 2,692 | 3.00, 2,811 | 3.01, 3,044 | 2.95, 3,400 | 2.97, 4,363 |
| 8 | 3.50, 1,801 | 3.58, 1,800 | 3.62, 1,838 | 3.63, 2,068 | 3.65, 3,028 |
| 4 | 5.01, 951 | 5.03, 975 | 5.25, 1,178 | 5.27, 1,335 | 5.26, 1,661 |

Worker counts between 16 and 32 were not measured. Widening the heap of a
single-file check once its major heap was large changed times by −13% to
+21% across eight files, so that was not adopted.
