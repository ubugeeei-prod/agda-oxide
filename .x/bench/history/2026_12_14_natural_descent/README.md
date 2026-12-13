# Closed natural calls with leading accumulators

Compared 11c9afdb and [1179](../../../decisions/1179_natural_descent.md)
on Apple arm64 using the pinned OxCaml compiler. The two new cases were
accepted by Agda 2.8.0 but refused by both original execution paths.

| Closed entry | Portable result | Linked result | Host object bytes |
| --- | ---: | ---: | ---: |
| Leading accumulator, sum 9 8 | 45 | 45 | 928 |
| Fibonacci, fib 0 1 10 | 55 | 55 | 1,136 |
| Existing accumulator-last sum 5 (square 3) | 24 | 24 | 808 |

The first two inputs use the recurrences in
[lower_nat.agda](../../../../agda-oxide/aot/lower_nat.agda).
Each CLI probe had one standalone module with its own closed `main`.
The AOT check used `ag2o build -o` followed by execution. Object sizes use
`ag2o build object`. Both orientations of the cyclic swap were also tested
through the two library APIs. Neither reached object publication.

## Existing recursion cost

The 808-byte control object was byte-identical throughout. Five alternating
pairs of complete CLI `build object` runs measured with `/usr/bin/time -lp`
gave median retired instructions 56,975,220 → 57,555,096 and median peak
RSS 12,238,848 → 12,271,616 bytes. A second five-pair run with executable
paths of equal length gave 57,277,060 → 56,775,651 instructions and
12,222,464 → 12,238,848 bytes. The small instruction difference changed
direction across runs.

The portable microbenchmark checks a single module once, then verifies the
result of `Jit.run` on each call. Its entry is `triangle 8 9`, expected 45,
with the original argument order. After 500 warmup calls, each process
measured 80,000 calls using `Sys.time` and `Gc.allocated_bytes`. The table
reports one median per variant over seven process
samples, reversing variant order on alternate rounds.

| Variant | Median CPU ns/call | Allocated bytes/call |
| --- | ---: | ---: |
| 11c9afdb | 1,893.3 | 6,064 |
| Boxed mask | 1,990.5 | 6,408 |
| Unboxed mask | 1,936.8 | 6,216 |

The unboxed implementation removes the per-step mask allocation. The larger
frames and callbacks still cost an additional 152 bytes per run, and median
CPU time rose 2.3% on the existing workload.
