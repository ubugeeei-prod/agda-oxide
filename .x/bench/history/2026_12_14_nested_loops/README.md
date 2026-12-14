# A recursive call in each iteration

Build the [driver](../2026_12_14_tail_calls/tail_calls.ml) with
`dune build .x/bench/history/2026_12_14_tail_calls/tail_calls.exe`.
Run `--chain` on d6767656 and after [nested lowering](../../../decisions/1243_nested_loops.md).
Run `--nested` between those controls. For each input n in 1 through
256 both programs compute the same triangular number in 2n − 1 steps.
The nested program adds one to the prior answer in a tail-recursive
helper after the first iteration. All three `--check` outputs matched
for 4,096 inputs on both backends.

The table gives median CPU milliseconds and OCaml bytes over five
samples of four batches each on Apple M2 Max, OxCaml 5.4.0+ox and
Cranelift 0.134.0. Fresh includes preparing each batch. Source checking
precedes measurement. Byte counts exclude Rust and mapped memory.
Other jobs shared the machine.

| Backend | Preparation | [Before](before.csv) | [After](after.csv) | [Nested](nested.csv) |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 156.958 / 168,240 | 157.923 / 168,432 | 289.545 / 175,696 |
| Portable | Reused | 157.047 / 132,048 | 157.979 / 132,048 | 289.211 / 132,144 |
| Native | Fresh | 14.850 / 270,960 | 14.715 / 271,376 | 18.899 / 299,408 |
| Native | Reused | 13.196 / 131,248 | 13.189 / 131,248 | 17.316 / 131,248 |

The sequential control now costs 48 more portable or 104 more native
OCaml bytes per preparation. The reused control's allocations and
396-byte native body were unchanged. The nested program has a 424-byte
body and takes longer on both backends despite equal step counts.

The [CLI example](../../../../agda-oxide/semantics/jit/runtime/README.md#calling-a-helper-on-each-iteration)
runs a growing inner sum. Agda checked the results for 0 through 91.
At 90 it returns 121575 after 4,095 steps. At 91 the two loops need
4,186 steps. The JIT and executable fail a mixed batch with status 3
and no results. The C host checks all 91 successful inputs, the −2 limit
result and a second successful call at 90.
