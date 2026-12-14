# Descending series with a runtime step

[Decision 1279](../../../decisions/1279_decreasing.md) · [Samples](samples.csv) · [Driver](../2026_12_14_tail_calls/tail_calls.ml)

Build `.x/bench/history/2026_12_14_tail_calls/tail_calls.exe` with Dune
on Apple M2 Max, OxCaml 5.4.0+ox and Cranelift 0.134.0. Use
`--runtime-stride` to add n to 0 at each of n calls, or
`--decreasing` to subtract n from n². Each program sums the same n + 1
terms and returns n²(n + 1)/2. Run `--check` first. All five runs agreed
byte for byte on inputs 1 through 256 repeated 16 times. The
[driver test](../2026_12_14_tail_calls/tail_calls_test.ml) computes
the same values by accumulating the triangular numbers.

Time the five variants below in order and again in reverse. Each
row gives the median of ten CPU samples of four batches. Fresh includes
preparing the program for each batch. Reused uses one prepared handle.
Measurements exclude source checking and Rust allocations.

- Before runs the increasing control at dcbaeef6.
- Change runs the same increasing control with the selected implementation.
- Host caps a decreasing distance at the largest native natural.
- Decreasing uses the full unsigned word for the internal native distance.
- Fused has one separate instruction for subtraction of the product.
  It directly tests the high half and compares the low half to the minuend.

| Build | Backend | Preparation | Body bytes | CPU ms | OCaml bytes |
| --- | --- | --- | ---: | ---: | ---: |
| Before | Native | Fresh | 180 | 4.6595 | 210672 |
| Before | Native | Reused | 180 | 3.9465 | 131248 |
| Before | Portable | Fresh | 0 | 117.578 | 159312 |
| Before | Portable | Reused | 0 | 117.2135 | 131760 |
| Change | Native | Fresh | 180 | 4.82 | 210896 |
| Change | Native | Reused | 180 | 3.9835 | 131248 |
| Change | Portable | Fresh | 0 | 110.665 | 159536 |
| Change | Portable | Reused | 0 | 110.208 | 131760 |
| Host | Native | Fresh | 280 | 8.367 | 226288 |
| Host | Native | Reused | 280 | 7.2895 | 131248 |
| Host | Portable | Fresh | 0 | 110.2835 | 160464 |
| Host | Portable | Reused | 0 | 110.557 | 131792 |
| Decreasing | Native | Fresh | 260 | 7.373 | 221936 |
| Decreasing | Native | Reused | 260 | 6.389 | 131248 |
| Decreasing | Portable | Fresh | 0 | 109.8195 | 160464 |
| Decreasing | Portable | Reused | 0 | 109.6075 | 131792 |
| Fused | Native | Fresh | 220 | 6.7305 | 219376 |
| Fused | Native | Reused | 220 | 5.7925 | 131248 |
| Fused | Portable | Fresh | 0 | 107.45 | 159504 |
| Fused | Portable | Reused | 0 | 107.7525 | 131728 |

The increasing control retained its native size and reuse allocation.
Fresh native CPU rose 3.4% and reused CPU rose 0.94%. Each new
preparation allocated 56 more OCaml bytes. Reused portable CPU fell 6.0%.

Fused was fastest on the new program, but the new instruction affected
dispatch on existing arithmetic. In a separate paired run on the
increasing control, reused portable CPU rose from 117.059 to 126.836 ms.
Grouping all three multiplication cases under one portable range check
avoided this regression. Compared with Host, the selected implementation
saves 20 native bytes and 12.4% of reused native CPU on the new program.
The two supported backends may cap at different values because both
limits cover all possible inputs to the subtraction.

The [CLI tests](../../../../agda-oxide/bin/agx_test.ml) start at 17
so saturation occurs within the first few calls. They compare JIT,
linked AOT and a C caller for 0 through 4,096 and check wide products
at depth 16. Internal distances of 2⁶⁴ and 2⁶⁴ + 16 must both yield
a zero terminal parameter. A source multiplication still reports
overflow on the selected path.
