# Running compiled JavaScript beside the evaluator, JIT and AOT

On Apple Silicon with the pinned OxCaml compiler and Node 26.13.1, compare
the first JavaScript backend with the existing ways to run a natural
function. The machine was shared and heavily loaded (load average about 40),
so retired instructions from `/usr/bin/time -lp` are the comparable figure;
wall-clock times are only indicative. Three runs each; all outputs agreed
(8,002,000 for every input).

The workload is the triangle number of 4,000 by structural recursion, the
unary entry `main (suc n) = suc n + main n`, run 4,096 times:

| Process | Retired instructions | Peak footprint |
| --- | ---: | ---: |
| `node` importing the compiled module and calling `main 4000n` 4,096 times | 3.86 G | 33 MB |
| `node` importing the module only | 0.33 G | 13 MB |
| `./triu INPUTS` (AOT, `ag2o build --nat`) | 0.38 G | 1.0 MB |
| `ag2o run --nat INPUTS` (check, JIT compile and run) | 0.40 G | 5.6 MB |
| `ag2o check` of the module alone | 0.05 G | 5.1 MB |

Per call, the compiled JavaScript retires about 0.86 M instructions after
startup, and the AOT executable about 0.09 M including input parsing, so
JavaScript is roughly nine times slower here. Naturals are `bigint`s; every
step allocates. A small-integer representation behind a range check is the
first optimization to measure.

The evaluator, checking `triangle 4000 0 ≡ 8002000` by `refl` with an
accumulator, retired about 8 M instructions more than checking the module
without the proof, so one call costs roughly ten times the compiled
JavaScript's per-call cost. A single JavaScript call took 0.39 ms after a
2.6 ms import.

Fibonacci is not comparable across the backends: the JIT and AOT recognize
the two-preceding-results recurrence and run it linearly (256 calls of
`fib 25` in about 10 ms), while the JavaScript backend runs the doubly
recursive definition as written (one `fib 25` in 4 to 7 ms). The evaluator
checked `fib 25 ≡ 75025` in about 30 ms more than the module alone.

[Backend record](../../../decisions/1341_compile_agda_to_javascript_and_wasm.md)
