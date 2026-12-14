# Natural programs for the JIT and AOT

[`natural.ml`](natural.ml) checks nine unary `Nat → Nat` programs of the
kinds the [natural runtime](../../../agda-oxide/jit/README.md#compiling-a-natural-function-at-runtime)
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
./_build/default/.x/bench/natural/natural.exe --front-ends 31
```

`--front-ends` compares the HIR and erased front ends of
[decision 1354](../../decisions/1354_native_erased_front_end.md): whether
their host objects are identical, the median time to lower an entry to a
plan and to prepare native code, and the code sizes.

`--check` compares both backends with every reference and prints the
largest expected result of each program. The default run alternates
the native and portable backends in each round. For each backend it
reports the median CPU time of one preparation and of one batch, the
time per input, the native body size and the size of the equivalent
host object. Record each run under `history/` with its commit, and
compare runs only on the same host.

## Recorded runs

- [2026-12-14 at `cdb7030d`](../history/2026_12_14_natural_suite/README.md)
- [Front ends at `01ae97e23`](../history/2026_12_14_erased_front_end/README.md)
