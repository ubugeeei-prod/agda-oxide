# Unary execution without an object compiler

[Decision 3880](../../../decisions/3880_unary_execution.md) separates
execution and emission. [Decision 3881](../../../decisions/3881_unary_fold_prefixes.md)
summarizes eligible loop prefixes and reuses completed positions within
a batch. All builds use the same [nine programs](../../natural/README.md).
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

| Batches per program | Before | Plan | Folds | Final | Final change |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 110,291,828 | 95,102,365 | 94,694,311 | 95,313,316 | -13.6% |
| 1 | 876,343,046 | 17,667,024,672 | 683,511,689 | 128,505,759 | -85.3% |
| 4 | 3,174,895,274 | 70,388,024,694 | 2,450,344,622 | 228,542,167 | -92.8% |

- **Before** is `32d8dd023` with the original machine-code backend.
- **Plan** is `687bc62df` with the ordinary interpreter. The one-batch
  workload needs 20.2 times as many instructions as before.
- **Folds** includes the loop summaries. To repeat this intermediate
  run on the final code, disable just the guarded `Loop` branch of
  `Nat_jit.batch`. The count falls below the original even before
  reusing repeated inputs.
- **Final** includes both optimizations. Median peak RSS for one
  batch falls from 27,656,192 to 24,100,864 bytes.

The sum, series and digit sum each have 4,096 distinct inputs. Their
additive prefixes now take constant work. Factorial, the two Fibonacci
programs, power and nested use 16 to 91 distinct inputs each, repeated
within one batch. The latter gain from reuse. The straight-line runtime
division program does not enter either shortcut. Its four-batch process
cost increased from 49,881,365 to 52,980,676 instructions in one sample.

The [earlier](before.csv) and [current](after.csv) CPU timings use
`--rounds 3` on the same shared machine. Preparation and batches have
different tradeoffs. For example, the factorial preparation median fell
from 252 to 8 microseconds, while its retained batch rose from 59.1 to
172.6 microseconds. Timing is secondary to work counts. All nine host
object sizes agree.

## Distinct inputs through the CLI

Repeat the CLI measurements three times. For each source use input 42,
then a comma-separated list of the 512 distinct numbers 0 through 511. Use `/usr/bin/time -lp ag2o run --nat INPUTS FILE` and the same
file paths under this directory for both versions. The [raw counters](cli.csv)
include process startup, checking, lowering, execution and printing.
The entries below are medians. For input n, compare against the sum
of 1 through n, the sum of 0 through n−1, or the sum of their squares.

| Program | Before, one | Final, one | Before, 512 | Final, 512 | Ratio at 512 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [sum](sum.agda) | 84,621,752 | 82,118,594 | 87,758,076 | 83,385,833 | 0.95× |
| [arena](arena.agda) | 88,828,976 | 84,695,344 | 99,371,252 | 248,955,747 | 2.51× |
| [squares](squares.agda) | 84,991,925 | 82,496,080 | 88,749,207 | 160,065,837 | 1.80× |

All outputs agreed. Both `dump clif --nat` and `build object --nat`
produced byte-identical artifacts for each of these three programs.
The list construction and traversal in `arena` and the multiplication
inside the sum of squares still dispatch each step. Removing native
execution is a regression there. The nine-program aggregate cannot
predict the cost of an arbitrary loop.

## Checking control

Run each CLI three times with Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` at `$UPSTREAM`.

```sh
/usr/bin/time -lp ag2o check --eval-mode native --jobs 1 --max-steps 100000000 \
  --diagnostics compact --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

All six runs checked 288 definitions. [Process counters](woset.csv)
give medians of 153,097,578,652 and 153,101,060,389 instructions
(+0.0023%). This is within the spread of repeated runs. The installed
checker exercises neither unary execution nor the experimental EvalJIT.
