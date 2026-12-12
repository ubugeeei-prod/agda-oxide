# Direct projection from curried lambda arguments

Compare 6ce70052 with the [direct lookup](../../../decisions/0914_curried_argument_projection.md)
added to its evaluator. All builds used the pinned OxCaml 5.4.0+ox compiler,
Dune release profile and the same kernel `-O3` flags on macOS 26.0 arm64.

## Type checking

Each command checked one module and its imports in a fresh process with
`agx check --jobs 1 --include ROOT FILE` in the default reference mode.
The [runner](measurement.patch) verifies exit status and the exact checked
path and declaration count. It reverses the order of both modules and
binaries on alternate rounds and discards the first pair per module.
Elapsed time includes child launch and collection. Both binaries reported
`Gc.allocated_bytes ()` at exit. Darwin `/usr/bin/time -lp` supplied retired
instructions and peak resident bytes. Changes below are medians of seven
within-pair percentage changes. GB denotes decimal cumulative allocation.

| Module | Definitions | Allocated GB, before → after | Allocation change | Instructions change | Peak RSS change | Elapsed change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 59 | 27.053 → 22.624 | −16.37% | −1.07% | −0.95% | −0.60% |
| Cubical.Foundations.Cubes.Subtypes | 24 | 3.873 → 3.337 | −13.84% | −1.14% | −1.66% | +0.25% |
| Data.Bool.Solver | 118 | 0.857 → 0.804 | −6.18% | −0.12% | −0.46% | +0.22% |
| Data.Nat.Properties | 2,099 | 0.667 → 0.625 | −6.34% | −0.28% | −0.44% | +0.39% |

The [raw measurements](packages.csv) show little movement in elapsed time.
A [separate instrumented build](counts.patch) counted each projected
multi-argument application and the environment cells it previously created.
On all four modules the reduction in measured bytes equals 24 times the
[cell count](counts.csv). Data.Rational.Solver saved 4,428,814,008 bytes,
while median peak RSS moved from 338.5 to 335.4 MB.

Three further checks of Data.Rational.Solver used Darwin
`sample PID 5 1 -mayDie -file OUTPUT` on the candidate, with no shape counters.
There were 10,345 main-thread samples across the three processes, each of
which completed with 59 definitions. Of the collapsed top frames, 17.14%
were in `Eval.eval_application_from` (collecting application arguments),
16.14% in `Eval.run` (case-tree execution), 11.79% in `Eval.eval`, 7.98% in
`Term.lookup` and 7.68% in `Eval.apply_body`. Inlining affects attribution.
The [per-process counts](samples.csv) are independent of the timing runs.

## Applying existing values

Prebuild the closure, its environment and the argument list. Supply distinct
values, check physical identity of the result, and check depth and remaining
steps after each batch. The partial case supplies its missing argument before
checking identity. Each [batch](micro.csv) runs `1,200,000 / arity` calls.
The table gives separate medians over nine pairs in ns and bytes per call.
Allocation is rounded to whole bytes, including 80 bytes per batch for
measurement.

| Shape | Arguments | ns before → after | Bytes before → after |
| --- | ---: | ---: | ---: |
| Middle | 3 | 6.93 → 6.45 | 48 → 0 |
| Captured | 3 | 7.56 → 6.20 | 48 → 0 |
| Middle | 8 | 12.19 → 9.88 | 168 → 0 |
| Last | 32 | 37.70 → 22.97 | 744 → 0 |
| Middle | 128 | 197.05 → 132.65 | 3,048 → 0 |
| Partial | 8 | 15.20 → 19.29 | 240 → 240 |
| Computed body | 8 | 16.96 → 21.60 | 240 → 240 |

A [one-entry plan](plan.patch) keyed by the physical identity of the lambda
body stored its binder count and result index. Preparing it inspected at most
128 additional lambdas. It sped up several [repeated calls](plan_micro.csv)
to a single closure. In [five pairs of package checks](plan_packages.csv),
Data.Rational.Solver and Cubical.Foundations.Cubes.Subtypes took 10.49% and
10.31% longer than the direct scan. Retired instructions rose 7.99% and
8.97%. A [fused local loop](fused.patch) returned through a captured local
function. It allocated 64 bytes even on a one-binder identity, so the
[fused comparison](fused_micro.csv) stopped after the application probe.

## Replay

Use separate checkouts at 6ce70052. Apply the change to
`agda-oxide/semantics/core/eval.ml` from the implementation commit in the
candidate only. Apply [measurement.patch](measurement.patch) in both checkouts
and build with the repository toolchain:

```sh
dune build --profile release agda-oxide/bin/agx.exe trial/project.exe trial/rounds.exe
```

Run the driver from a workspace containing the pinned standard library
2a5a0dec and Cubical b150186d fixtures. BEFORE and AFTER below name the two
absolute `_build/default` directories.

```sh
"$AFTER/trial/rounds.exe" micro "$BEFORE" "$AFTER" 9
"$AFTER/trial/rounds.exe" packages "$BEFORE" "$AFTER" 7
```

The counts, plan and fused patches apply to separate copies of the same
baseline. The plan CSVs compare direct scan (before) with cache (after).
The fused CSV compares the original evaluator (before) with the fused loop
(after).

## Source and resource boundaries

Use the [curried depth fixture](../2026_12_13_curried_depth/README.md#step-boundaries)
with `middle : run (λ x y z → y) ≡ 2` and append the declarations below.

```agda
capture : (Nat → Nat → Nat → Nat) → Nat → Nat
capture f x = f x 7 9

outer : (x : Nat) → capture (λ _ _ _ → x) 1 ≡ x
outer x = refl
```

Both binaries accepted all eight declarations with 595 steps and reported
resource exhaustion at 594. Changing the expected middle value to 1 produced
the same typing error at line 15, column 10 with 528 steps and exhaustion at
527. All four checker modes reproduced both boundaries. Upstream Agda 2.8.0
with `--no-libraries --double-check` independently accepted the first file
and rejected the second equality.
