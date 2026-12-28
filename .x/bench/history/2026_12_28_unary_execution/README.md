# Unary execution without an object compiler

[Decision 3880](../../../decisions/3880_unary_execution.md) separates
execution and emission. Compare `32d8dd023` (before) with the initial
separation (plan). Both use the same [nine programs](../../natural/README.md).
On macOS arm64 with OxCaml 5.4.0+ox, use the release profile and a fresh
process per [sample](processes.csv).

```sh
dune build --root . --profile release -j 5 .x/bench/natural/natural.exe
/usr/bin/time -lp _build/default/.x/bench/natural/natural.exe --work all 1
```

Run 0, 1 and 4 batches in that order three times. The table reports
median retired instructions over the whole process. Zero includes
startup, checking, reference answers and preparation. Each additional
batch runs 4,096 inputs per program and checks every answer. The
single-program rows use four batches once each. No run requests an
object. The old executable produced a nonempty native body for every
program in the separate timing suite.

| Batches per program | Before | Plan |
| ---: | ---: | ---: |
| 0 | 110,291,828 | 95,102,365 |
| 1 | 876,343,046 | 17,667,024,672 |
| 4 | 3,174,895,274 | 70,388,024,694 |

Preparation gets cheaper. Running the unmodified interpreter costs
20.2 times as many instructions for the one-batch workload, including
preparation. This measurement covers the runtime workload only.
