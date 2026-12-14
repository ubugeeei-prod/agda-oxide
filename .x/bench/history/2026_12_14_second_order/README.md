# Two preceding answers in a natural loop

Build the [driver](../2026_12_14_tail_calls/tail_calls.ml) with
`dune build .x/bench/history/2026_12_14_tail_calls/tail_calls.exe`.
Run `--primitive` at ff85822a and after [the change](../../../decisions/1249_second_order.md).
Between those controls run `--second-order` on the new build.
Both compute T(n) = n(n+1)/2. The two-answer version uses
T(k+2) = T(k+1) + (T(k+1) − T(k)) + 1.
All three `--check` outputs matched for 4,096 inputs cycling over
1 through 256, on both backends.

Median CPU milliseconds / OCaml bytes over five samples of four
batches on Apple M2 Max with OxCaml 5.4.0+ox and Cranelift 0.134.0.
Fresh prepares code per batch. Checking precedes timing. OCaml bytes
exclude Rust and executable mappings. Other jobs shared the machine.

| Backend | Preparation | [Before](before.csv) | [After](after.csv) | [Two answers](rolling.csv) |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 94.974 / 148,496 | 95.254 / 148,784 | 137.946 / 156,336 |
| Portable | Reused | 94.338 / 131,664 | 95.170 / 131,664 | 138.203 / 131,920 |
| Native | Fresh | 6.864 / 196,400 | 6.754 / 196,688 | 10.102 / 237,584 |
| Native | Reused | 6.014 / 131,248 | 6.000 / 131,248 | 8.580 / 131,248 |

The control costs 72 extra OCaml bytes per preparation. Its native
body stays at 156 bytes. Computing the same sum with two answers
takes more arithmetic, a 272-byte body and more time on both paths.
The benefit is the ability to compile direct recurrences such as
[Fibonacci](../../../../agda-oxide/jit/README.md#two-preceding-answers).
The CLI and C host tests check all 91 representable Fibonacci answers
and overflow at 91 on the 63-bit natural backend.
