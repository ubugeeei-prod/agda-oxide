# Natural programs for the JIT and AOT

[`natural.ml`](natural.ml) checks nine unary `Nat → Nat` programs of the
kinds the [natural runtime](../../../agda-oxide/jit/runtime/README.md#compiling-a-natural-function-at-runtime)
supports. Each pairs checked source with an OCaml reference and 4,096
inputs. Every timed batch is compared with that reference.

| Program | Shape | Inputs |
| --- | --- | --- |
| `factorial` | primitive recursion under multiplication | 0–20, repeated |
| `fibonacci_tail` | tail call with two accumulators | 0–89, repeated |
| `fibonacci_direct` | two preceding answers | 0–89, repeated |
| `power` | fixed parameter | 0–15, repeated |
| `sum` | primitive recursion with a successor | 0–4,095 |
| `series` | runtime stride | 0–4,095 |
| `nested` | helper loop on each iteration | 0–90, repeated |
| `digit_sum` | literal division in a fold | 0–4,095 |
| `runtime_division` | input-dependent divisor | 0, 1,000,003, … |

[`natural.agda`](natural.agda) shows that the two Fibonacci programs
compute the same function and that `sum` is the triangle number.

## Running the suite

```sh
dune build --root . --profile release .x/bench/natural/natural.exe
./_build/default/.x/bench/natural/natural.exe --check
./_build/default/.x/bench/natural/natural.exe --rounds 15
```

`--check` compares both backends with every reference and prints the
largest expected result of each program. The default run alternates
the default and explicitly portable paths in each round. For each path it
reports the median CPU time of one preparation and of one batch, the
time per input, the generated body size and the size of the equivalent
host object. Record each run under `history/` with its commit, and
compare runs only on the same host.

For process counters use `--work PROGRAM BATCHES`. Give a program from
the table or `all` and 0 to 1,024 batches. Zero includes startup, checking,
reference construction and one default preparation per program. A positive
count adds that many batches of 4,096 inputs, each checked against the
reference. This mode skips object emission and the comparison backend.

## Recorded runs

- [Separating unary execution and object emission](../history/2026_12_28_unary_execution/README.md)
- [2026-12-14 at `cdb7030d`](../history/2026_12_14_natural_suite/README.md)
- [Front ends at `01ae97e23`](../history/2026_12_14_erased_front_end/README.md)
