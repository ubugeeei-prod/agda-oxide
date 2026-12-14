# Exact differences in native successor arms

[Decision 1262](../../../decisions/1262_exact_difference.md) · [Samples](samples.csv)

On Apple M2 Max, build
`dune build .x/bench/history/2026_12_14_tail_calls/tail_calls.exe`
with OxCaml 5.4.0+ox and Cranelift 0.134.0. Compare bd6a9d0d and the
candidate. For each row use the corresponding `--CASE` flag with the
[driver](../2026_12_14_tail_calls/tail_calls.ml). All four `--check`
outputs on both backends and builds match the same 4,096-line reference
for n(n + 1)/2, cycling over n = 1 through 256.

Run before, after, after, before. Each process takes five samples per
configuration, each covering four batches. Median CPU milliseconds,
native body bytes and OCaml allocated bytes below compare ten samples
per build. Negative percentages mean lower CPU time. Fresh includes
preparation for each batch, reused prepares once outside timing. All
rows exclude source checking and Rust allocation.

| Case | Backend | Preparation | Body B, old / new | CPU ms, old / new | Change | OCaml B, old / new |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| changing | Native | Reused | 200 / 160 | 6.429 / 3.806 | -40.8% | 131248 / 131248 |
| changing | Native | Fresh | 200 / 160 | 7.131 / 4.505 | -36.8% | 203760 / 198704 |
| changing | Portable | Reused | 0 / 0 | 97.046 / 95.486 | -1.6% | 131696 / 131696 |
| changing | Portable | Fresh | 0 / 0 | 97.149 / 95.587 | -1.6% | 153200 / 153200 |
| fixed | Native | Reused | 176 / 156 | 5.985 / 4.227 | -29.4% | 131248 / 131248 |
| fixed | Native | Fresh | 176 / 156 | 6.736 / 4.931 | -26.8% | 203504 / 200976 |
| fixed | Portable | Reused | 0 / 0 | 98.353 / 100.263 | 1.9% | 131664 / 131664 |
| fixed | Portable | Fresh | 0 / 0 | 98.785 / 99.996 | 1.2% | 155600 / 155600 |
| second-order | Native | Reused | 272 / 252 | 8.727 / 8.643 | -1.0% | 131248 / 131248 |
| second-order | Native | Fresh | 272 / 252 | 9.695 / 9.700 | 0.0% | 237776 / 235248 |
| second-order | Portable | Reused | 0 / 0 | 140.205 / 138.772 | -1.0% | 131920 / 131920 |
| second-order | Portable | Fresh | 0 / 0 | 139.422 / 138.568 | -0.6% | 156528 / 156528 |
| guarded | Native | Reused | 504 / 456 | 7.877 / 4.031 | -48.8% | 131248 / 131248 |
| guarded | Native | Fresh | 504 / 456 | 9.605 / 5.619 | -41.5% | 304464 / 296880 |
| guarded | Portable | Reused | 0 / 0 | 76.569 / 76.619 | 0.1% | 132144 / 132144 |
| guarded | Portable | Fresh | 0 / 0 | 76.425 / 76.971 | 0.7% | 169200 / 169200 |

The changing loop lost 40 native bytes. Its reused CPU time fell by
40.8%. Guarded loops improved the most at 48.8%. For two preceding
answers, fresh time was effectively unchanged. Fixed portable time
rose by 1.9% on reuse. No portable configuration allocated more.

## Representation trials

In a first paired run, a separate instruction for exact differences
increased median portable CPU time by 3.9–6.3%. A Boolean flag in
the binary instruction brought this range to −0.6% through +1.6%
but admitted meaningless combinations such as an exact addition.
A distinct arithmetic operation with its own portable arm cost
4.4–7.9% more portable time. Sharing the portable subtraction arm
narrowed that to −0.7% through +2.2%, with 80 extra bytes per fresh
preparation. The table uses this shared arm with the helper closure
removed. These are small hot loops on one machine. The changes in
CPU time do not predict a speedup for type checking or startup.

## Linked executable

Build the [advancing parameter sample](../../../../agda-oxide/semantics/jit/runtime/README.md#advancing-parameters)
with `ag2o build --nat -o sum sample.agda` on each revision. Supply one
comma-separated argument with the integers 1 through 4,096. Compare
stdout against (n + 1)(n + 6)/2 for each input, including a warmup and
one JIT run per revision. All outputs matched. Alternate the first
executable over [eight pairs](linked.csv) with `/usr/bin/time -lp`.
These runs include process startup, argument processing and printing.

| Median | Before | After |
| --- | ---: | ---: |
| Retired instructions | 328,017,510 | 243,937,536.5 |
| Cycles | 63,733,068.5 | 40,172,376.5 |
| Peak RSS bytes | 1,409,024 | 1,409,024 |
| Wall seconds | 0.02 | 0.01 |

Retired instructions fell by 25.6%. Wall time has only 10 ms resolution.
