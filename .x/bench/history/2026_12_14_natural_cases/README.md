# Runtime natural case selection

The [driver](natural_cases.ml) checks a module once. Its entry calls
a helper with arguments n + 1 and max(0, n − 2047). For n from 0
through 2047 the helper returns (n + 1)². The remaining 2,048 inputs
return n + 1 + 3(n − 2048), using the predecessor from the split.
The baseline at 11c9afdb refused this module. Compare portable and
native preparation from the same checked snapshot on the candidate.
The driver verifies every output independently, tests overflow at
max_int and requires a nonempty native body before timing. It checks
every timed checksum and the [history test](natural_cases_test.ml)
recomputes them using sums of squares and arithmetic progressions.

Run `dune exec -j 3 .x/bench/history/2026_12_14_natural_cases/natural_cases.exe`
on Apple Silicon macOS with the pinned OxCaml 5.4.0+ox and Cranelift
0.134.0. For the straight-line control, run
`dune exec -j 3 .x/bench/history/2026_12_14_unary_jit/unary.exe`
on 11c9afdb and again with the case changes. Each executable alternates
backend order across five pairs. Report median process CPU milliseconds
and Gc.allocated_bytes over the timed loops. The measurements exclude
source checking, command parsing, output, Rust allocations and the
executable mapping. Preparation includes lowering and a fresh handle.

## [Case workload](cases.csv)

| Work per sample | Portable ms | Native ms | Portable OCaml bytes | Native OCaml bytes |
| --- | ---: | ---: | ---: | ---: |
| 128 fresh preparations with one call each | 0.116 | 18.588 | 270,416 | 1,550,416 |
| 64 fresh preparations with 4,096 calls each | 15.498 | 11.692 | 21,101,648 | 4,968,528 |
| One retained handle, 2,097,152 calls | 122.699 | 20.117 | 167,772,240 | 33,554,512 |

The 208-byte native body ran 1.33 times as fast for full batches
including preparation and 6.10 times as fast with a retained handle.
Preparing for one input cost about 145 µs natively and 0.91 µs on the
portable evaluator. These ratios depend on branch sizes and frequency.
The native block computes both arms even when one is rarely selected.

## [Baseline](baseline.csv) and [candidate](control.csv) straight-line control

The [existing driver](../2026_12_14_unary_jit/unary.ml) uses the same
loop counts. The native body stayed at 184 bytes and all checksums
matched between binaries.

| Backend and work | Before ms | After ms | Before OCaml bytes | After OCaml bytes |
| --- | ---: | ---: | ---: | ---: |
| Portable preparation | 0.132 | 0.135 | 229,456 | 284,752 |
| Portable batch | 21.709 | 21.999 | 44,144,208 | 21,108,816 |
| Portable reuse | 174.973 | 172.129 | 352,321,616 | 167,772,240 |
| Native preparation | 18.575 | 19.562 | 1,444,944 | 1,513,552 |
| Native batch | 11.494 | 13.136 | 4,915,792 | 4,950,096 |
| Native reuse | 19.118 | 19.698 | 33,554,512 | 33,554,512 |

Building nested blocks adds preparation work even for a straight-line
program. Native batch time increased by 14.3% in this run. The two
binaries were measured sequentially, so differences include machine
load variation. Portable reuse dropped from 168 to 80 OCaml bytes per
call by traversing the instructions directly without allocating a
recursive closure. Native reuse still costs 16 OCaml bytes per call.

## Returning an array of results

Use `dune exec .x/bench/history/2026_12_14_natural_cases/natural_cases.exe -- --batch`
to reproduce the [five alternating pairs](batch.csv) on Apple Silicon.
The [batch API](../../../decisions/1183_natural_batches.md) and repeated
`Nat_jit.call` both consume an existing array of 4,096 inputs and produce
a fresh array in order. Validate every array against the same expected
values inside the timed loop. Compare medians from one binary. Include
preparation in each of 64 iterations for fresh handles. Prepare once
outside the timer for 128 iterations with a retained handle.

| Backend and work | Scalar calls ms | Batch ms | Scalar calls OCaml bytes | Batch OCaml bytes |
| --- | ---: | ---: | ---: | ---: |
| Native fresh | 13.461 | 12.083 | 7,070,288 | 2,874,960 |
| Native retained | 8.974 | 6.950 | 12,588,112 | 4,197,456 |
| Portable fresh | 16.466 | 10.885 | 23,203,408 | 2,234,960 |
| Portable retained | 32.587 | 21.788 | 46,142,544 | 4,205,648 |

The portable batch wins when preparing a fresh handle for this program.
The native batch wins with reuse. These array timings include the output
comparison, so they cannot be compared directly with the checksum loop.

For an end-to-end check, repeat the [4,096-input CLI example](../2026_12_14_unary_object/README.md)
on `67aa8840` and the batch change. One warmup followed by five pairs in
alternating order gave identical output. Median retired instructions
fell from 135,155,040 to 131,331,106, with median peak RSS falling from
12,845,056 to 12,500,992 bytes. Both medians were 0.01 s at the resolution
of `/usr/bin/time -lp`.
