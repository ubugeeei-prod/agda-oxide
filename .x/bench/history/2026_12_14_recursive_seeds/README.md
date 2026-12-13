# Recursive initial values

Build the [driver](../2026_12_14_tail_calls/tail_calls.ml) with
`dune build .x/bench/history/2026_12_14_tail_calls/tail_calls.exe`.
Run `--chain` at e3a00ca4 and after [the change](../../../decisions/1235_recursive_seeds.md).
Run `--recursive-seed` between those controls. The former adds a running
sum through n − 1 to a separate count of n. The latter initializes
the count with that sum. Both use 2n − 1 steps for each input n from
1 to 256. All three `--check` outputs matched across 4,096 inputs.

Apple M2 Max, OxCaml 5.4.0+ox, Cranelift 0.134.0. The source check
precedes timing. Each entry reports median CPU milliseconds and OCaml
bytes for four batches across five samples. The measurements exclude
mapped pages and Rust allocations. Other jobs shared the host.

| Backend | Preparation | [Before](before.csv) | [After](after.csv) | [Recursive seed](seed.csv) |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 162.821 / 169,488 | 157.996 / 168,240 | 156.972 / 169,424 |
| Portable | Reused | 162.362 / 132,048 | 157.790 / 132,048 | 156.326 / 131,984 |
| Native | Fresh | 14.598 / 272,208 | 14.615 / 270,960 | 14.322 / 259,600 |
| Native | Reused | 13.212 / 131,248 | 13.167 / 131,248 | 13.314 / 131,248 |

The control saved 312 OCaml bytes per preparation. Reuse allocations
and the 396-byte native body stayed fixed. Fresh native time rose 0.12%.
The recursive initializer produced 344 native bytes.

For the [CLI case](../../../../agda-oxide/bin/agx_test.ml) with
`main n = pick n (N._-_ n 4095)`, compare JIT, standalone executable
and a C host linked to the object. Inputs 0 through 4094 gave n + 3.
For 4096 through 8191 each gave k(k + 1)/2 with k = n − 4095.
All 8,191 values matched on each path. Inputs 4095 and 8192 exhausted
the shared budget. The maximum natural input overflowed in the seed.
