# Calling one predecessor with two seeds

[Decision 1282](../../../decisions/1282_single_answer.md) · [Driver](../2026_12_14_tail_calls/tail_calls.ml) · [First trial](initial.csv) · [Final trial](samples.csv)

## Runtime measurements

Use `dune build .x/bench/history/2026_12_14_tail_calls/tail_calls.exe`
at `f3fc9541` and with the new schedule. The host was a shared Apple
M2 Max with OxCaml 5.4.0+ox and Cranelift 0.134.0. Run the rolling
control (`--second-order`) before and after, the primitive control
(`--primitive`) before and after, then `--older` and `--recent` on
the new build. Repeat in reverse order. For each invocation, also
run with `--check` and compare the 4,096 output rows byte for byte.

Each variant sums 1 through n. The older step adds 2k + 3 to the
answer at k. The recent step adds k + 2 to the answer at k + 1.
Each sample checks four batches of 4,096 inputs against n(n + 1)/2,
with 16 repetitions of 1 through 256 in a batch. Warm up once, then
time either one preparation per batch or reuse of the prepared
program. The medians below cover ten samples per configuration.
CPU time includes output allocation and verification. It excludes
source checking. OCaml allocation excludes Rust and executable pages.

| Program | Backend | Preparation | Code bytes | CPU ms | OCaml bytes |
| --- | --- | --- | ---: | ---: | ---: |
| rolling before | Native | Fresh | 252 | 9.8655 | 236,592 |
| rolling before | Native | Reused | 252 | 8.6095 | 131,248 |
| rolling before | Portable | Fresh | – | 138.5815 | 157,872 |
| rolling before | Portable | Reused | – | 138.629 | 131,920 |
| rolling after | Native | Fresh | 216 | 9.6735 | 233,200 |
| rolling after | Native | Reused | 216 | 8.538 | 131,248 |
| rolling after | Portable | Fresh | – | 120.3425 | 157,936 |
| rolling after | Portable | Reused | – | 120.5825 | 131,920 |
| primitive before | Native | Fresh | 136 | 4.2545 | 195,568 |
| primitive before | Native | Reused | 136 | 3.5605 | 131,248 |
| primitive before | Portable | Fresh | – | 96.427 | 150,192 |
| primitive before | Portable | Reused | – | 96.3185 | 131,664 |
| primitive after | Native | Fresh | 136 | 4.2695 | 193,904 |
| primitive after | Native | Reused | 136 | 3.562 | 131,248 |
| primitive after | Portable | Fresh | – | 92.965 | 150,256 |
| primitive after | Portable | Reused | – | 93.0635 | 131,664 |
| older | Native | Fresh | 180 | 3.143 | 229,776 |
| older | Native | Reused | 180 | 2.3005 | 131,248 |
| older | Portable | Fresh | – | 58.6695 | 173,136 |
| older | Portable | Reused | – | 58.5455 | 131,824 |
| recent | Native | Fresh | 184 | 4.423 | 227,600 |
| recent | Native | Reused | 184 | 3.664 | 131,248 |
| recent | Portable | Fresh | – | 101.5485 | 171,088 |
| recent | Portable | Reused | – | 101.4495 | 131,760 |

Initially the reused portable rolling control rose from 139.182 to
149.446 ms. Returning a terminal split directly, copying up to four
registers inline and using the live index bounds brought the final
paired comparison to 13.0% less CPU. The native rolling body shrank
by 36 bytes. Native primitive preparation and execution together
rose 0.015 ms. Fresh portable controls allocated 16 more bytes per
preparation. The new schedules perform different amounts of work.
These timings cover the portable evaluator and JIT only.

## Executable and C object checks

Use the following `sample.agda` for the older case.

```agda
module sample where
import Agda.Builtin.Nat as N

f : N.Nat → N.Nat
f N.zero = 3
f (N.suc N.zero) = 7
f (N.suc (N.suc k)) = N._+_ k (f k)

main : N.Nat → N.Nat
main n = f n
```

For the recent case replace the zero and step clauses with
`f N.zero = N.suc 4611686018427387903` and
`f (N.suc (N.suc k)) = N._+_ k (f (N.suc k))`. The baseline refused
both programs. Run each with `ag2o run --nat INPUTS sample.agda`,
`ag2o build --nat -o program sample.agda` followed by `./program INPUTS`,
and a C host linked to `ag2o build object --nat sample.agda > sample.o`.
Use ascending batches of up to 4,096 comma-separated inputs.

All three paths matched all 12,291 successful results. For the older
case use 0 through 8,193. With m = ⌊n / 2⌋, expect 3 + m(m − 1) at
even n and 7 + m² at odd n. For the recent case use 1 through 4,097
and expect 7 + (n − 1)(n − 2)/2. The C host independently computed
each next term by addition. It observed −1 for recent input zero and
−2 for older inputs 8,194 and 8,195 and recent input 4,098. Retrying
the last successful input after exhaustion returned the same answer.
