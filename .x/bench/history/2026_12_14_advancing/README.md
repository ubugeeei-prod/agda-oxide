# Advancing a parameter in a natural fold

Build the [driver](../2026_12_14_tail_calls/tail_calls.ml) with
`dune build .x/bench/history/2026_12_14_tail_calls/tail_calls.exe`.
Run `--fixed` at 01b64aca and after [the change](../../../decisions/1256_advancing.md).
Between the controls run the changed build with `--changing`.
All three `--check` outputs agree on 4,096 inputs cycling over
1 through 256 on both backends. The fixed form adds k + 1 in each
step. The changing form starts with n and adds n − 1 down to zero.
Both use n steps for n(n + 1)/2.

Apple M2 Max, OxCaml 5.4.0+ox and Cranelift 0.134.0. Each cell gives
median CPU milliseconds / OCaml bytes for five samples of four
batches. Fresh prepares each batch. Source checking precedes timing.
Byte counts exclude Rust and mapped memory. Other jobs shared the host.

| Backend | Preparation | [Before](before.csv) | [After](after.csv) | [Changing](changing.csv) |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 98.867 / 154,864 | 99.458 / 155,600 | 96.109 / 153,200 |
| Portable | Reused | 99.111 / 131,664 | 99.247 / 131,664 | 95.237 / 131,696 |
| Native | Fresh | 6.822 / 202,768 | 6.761 / 203,504 | 7.166 / 203,760 |
| Native | Reused | 6.030 / 131,248 | 5.991 / 131,248 | 6.328 / 131,248 |

The fixed control costs 184 more OCaml bytes per preparation. Its
176-byte native body and reuse allocations stayed unchanged. The
changing form has a 200-byte native body and ran more slowly than
the fixed form on the native backend. The portable run was faster.

The [CLI example](../../../../agda-oxide/semantics/jit/runtime/README.md#advancing-parameters)
starts at 3. Agda 2.8.0 double-checked nine concrete equations.
The JIT and executable match (n + 1)(n + 6)/2 for n from 0 through
4,096. A mixed batch containing 4,097 fails without partial output.
A C host accumulates each expected sum independently, checks −2
at 4,097 and calls the same object again at 4,096.
