# Small naturals in the JavaScript backend

[Decision 1397](../../../decisions/1397_javascript_small_naturals.md) holds a
natural up to 2⁵³ − 1 as a `number` and a larger one as a `bigint`, where
the backend used to hold every natural as a `bigint`.

## Measurement

The workload is [`core_bench.mjs`](../../editor/core_bench.mjs) on the
editor rope compiled with `--target js`. "Before" is the rope compiled at
86fc745c7 and driven by the bench as it was then, with `bigint` arguments.
"After" is this change and the bench with number arguments. The runs used
Node 26.13.1 on Apple Silicon, on a shared host with a load average of
2.4–3.4.

The 10 MB input is `synthetic:10000000:long`. Each build ran six times,
interleaved. The table lists sorted times in ms and the median:

| Operation | Before | Median | After | Median |
| --- | --- | ---: | --- | ---: |
| load | 207.0 208.3 208.5 212.1 213.2 215.3 | 210.3 | 128.4 130.5 130.7 131.7 132.7 135.5 | 131.2 |
| 10,000 single inserts | 52.9 54.4 55.0 55.0 55.6 56.0 | 55.0 | 56.1 57.3 58.2 58.9 58.9 59.0 | 58.5 |
| 100,000 `line-start` | 77.9 81.1 82.7 85.3 88.1 96.0 | 84.0 | 75.2 76.9 78.3 78.5 79.9 82.4 | 78.4 |
| 100,000 `line-of` | 68.1 68.7 70.7 71.1 71.9 72.3 | 70.9 | 74.9 76.3 76.3 76.5 77.2 83.4 | 76.4 |
| 1,000 60-line reads | 4.8 4.8 5.1 5.2 5.2 5.4 | 5.2 | 4.5 4.6 4.6 4.7 4.7 4.7 | 4.7 |
| insert at 10,000 cursors | 34.9 35.1 35.5 40.9 42.5 43.2 | 38.2 | 31.5 31.7 31.7 31.8 32.5 32.8 | 31.8 |
| retained by the rope | 15.5 MB in every run | | 10.3 MB in every run | |

The 1M-line input is `synthetic:2000000:short`, three interleaved runs:

| Build | Load, ms | Retained by the rope |
| --- | --- | ---: |
| Before | 97.3 98.9 100.1 | 77.5 MB |
| After | 61.0 60.3 60.6 | 51.6 MB |

## Results

- **Load.** The 10 MB load is 38% faster and retains 34% less. The
  1M-line file's break offsets, which decision 1362 measured at 77 MB,
  retain 33% less.
- **Edits and reads.** A 10,000-cursor edit is 17% faster, `line-start` 7%
  faster and a window read 10% faster.
- **Regressions.** A single insert is 6% slower and `line-of` 8% slower.
  Their tree walks call `$natAdd`, `$natSub` and `<` per node, where a
  `bigint` operation was an inline operator. Emitting the number fast path
  inline is a possible follow-up, for arguments that can be evaluated
  twice.
