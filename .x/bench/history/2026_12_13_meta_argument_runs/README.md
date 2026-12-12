# Evaluating meta applications over consecutive variables

Compare release builds of 066084a8 on macOS 26.0 arm64 using the pinned
OxCaml 5.4.0+ox compiler. The candidate adds the
[variable-run evaluator](../../../decisions/0929_meta_argument_runs.md).
The reference and native modes both call this evaluator. Each comparison uses
the same mode on both sides.

## Type checking

The runner alternated binary and module order, discarded one warm-up pair per
module and retained seven pairs. Each fresh process checked one module with
one job. The runner verified the full output including the checked declaration
count (2099 for Nat, 118 for Bool, 24 for Subtypes and 59 for Rational).
The tables give separate elapsed-time medians and median within-pair changes.
Darwin time reports retired instructions and peak RSS in bytes. The two CLIs
also report OCaml bytes allocated over the lifetime of the process.

**Native mode** ([seven pairs](native.csv))

| Module | Seconds before → after | Elapsed | Instructions | Allocated | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 4.307 → 4.108 | −3.57% | −5.77% | −18.78% | +3.18% |
| Cubical.Foundations.Cubes.Subtypes | 0.495 → 0.459 | −6.65% | −7.25% | −20.39% | −2.80% |
| Data.Bool.Solver | 0.287 → 0.277 | −2.54% | −3.05% | −9.93% | −1.77% |
| Data.Nat.Properties | 0.226 → 0.219 | −2.44% | −2.65% | −10.30% | −0.10% |

**Reference mode** ([seven pairs](packages.csv))

| Module | Seconds before → after | Elapsed | Instructions | Allocated | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 4.231 → 4.062 | −3.91% | −5.89% | −18.92% | +3.08% |
| Cubical.Foundations.Cubes.Subtypes | 0.484 → 0.458 | −5.47% | −7.25% | −20.39% | −2.39% |
| Data.Bool.Solver | 0.284 → 0.257 | −3.55% | −3.06% | −9.93% | −1.93% |
| Data.Nat.Properties | 0.209 → 0.216 | −1.89% | −2.63% | −10.30% | −0.03% |

## Where the work occurs

Two 1 ms samples of baseline native checks of Data.Rational.Solver placed
the application collector at the top of the stack in 720 and 799 samples.
The main thread had 4010 and 3994 samples respectively.
[Collapsed frame counts](samples.csv)

A separate instrumented build walked source application heads. Of the
36,935,453 applications headed by a meta in Data.Rational.Solver, 27,240,162
had a solution consisting of lambdas ending in a variable after consuming the
arguments. In 22,770,992 of those calls, the variables occupied consecutive
caller slots in reverse application order. Counts include unary calls.
The evaluator uses the shortcut starting at arity two.
[Counts](counts.csv) · [Instrumentation](counts.patch)

## Applying a meta in an open context

The probe evaluates prebuilt syntax in an environment of distinct neutrals.
The argument interval starts at caller slot one and has unused slots above
and below it. The probe checks the identity of a selected value, applies
a partially evaluated closure to check its result, and compares the entire
unresolved spine. It checks depth and fuel after each batch. Each process
runs the integer part of 1,200,000 divided by arity. The table reports
median elapsed nanoseconds and rounded allocated bytes per call over nine
alternating pairs. The allocation counter costs 80 bytes per batch.
[Raw measurements](micro.csv)

| Case | Arity | Wall ns before → after | Bytes before → after |
| --- | ---: | ---: | ---: |
| project | 2 | 13.00 → 8.78 | 24 → 0 |
| project | 3 | 17.60 → 11.60 | 48 → 0 |
| project | 8 | 33.37 → 13.89 | 168 → 0 |
| project | 32 | 76.96 → 47.68 | 744 → 0 |
| project | 128 | 374.84 → 280.06 | 3048 → 0 |
| capture | 8 | 26.67 → 13.84 | 168 → 0 |
| computed | 8 | 37.51 → 41.30 | 408 → 240 |
| open | 8 | 158.63 → 128.39 | 704 → 344 |
| gap | 8 | 31.50 → 33.67 | 168 → 168 |
| partial | 8 | 37.41 → 38.54 | 408 → 240 |

## Alternatives

In exploratory native-mode comparisons, classifying the meta after collecting
all the arguments (meta) saved only 0.26% of allocation on Rational.
Recognizing a contiguous run only for projections (context) saved 15.17%.
Extending it to unresolved spines and computed or partial bodies (slice)
saved 18.78%. Caching solution shapes in a bounded table (plan) used more
instructions than that version. Running ordinary named functions directly
over a variable run as well (forward) saved 21.51% of baseline allocation
but also used more instructions than slice on Rational and Subtypes.
The final evaluator recognizes the first two valid slots together. Other
trials changed how variable heads were looked up (head), applied syntactic
lambdas (beta), or collected neutral heads (spine). These short trials informed
selection. The seven-pair comparisons above measure the published version.
[Median paired changes for all four modules](trials.csv)

## Replay

Start with two checkouts of 066084a8 and apply only the production eval.ml
diff from the implementation commit to the candidate. In both checkouts apply
the earlier [measurement harness](../2026_12_13_case_bindings/measurement.patch)
followed by the [meta probe patch](probe.patch). Build both executables in each checkout.

```sh
dune build --profile release agda-oxide/bin/agx.exe trial/probe.exe trial/rounds.exe
```

Run from a workspace with the pinned standard library (2a5a0dec) and Cubical
(b150186d) fixtures. BEFORE and AFTER point to the release builds' absolute
_build/default directories.

```sh
"$AFTER/trial/rounds.exe" packages "$BEFORE" "$AFTER" 7 native
"$AFTER/trial/rounds.exe" packages "$BEFORE" "$AFTER" 7
"$AFTER/trial/rounds.exe" micro "$BEFORE" "$AFTER" 9
```

## Source and budget controls

Save this source as context_meta.agda. Both binaries accepted its five
definitions at 537 steps and reported resource exhaustion at 536. Changing
the expected value of concrete from 2 to 1 produced the same typing diagnostic
at line 19, column 12 at 542 steps and exhaustion at 541. Reference, cached,
native and projection modes agreed on exit status and diagnostic text.
Agda 2.8.0 with --double-check --no-libraries accepted the valid source and
rejected the incorrect equality.

```agda
module context_meta where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

id : {A : Set} → A → A
id x = x

apply : {A B : Set} → (A → B) → A → B
apply f x = f x

choose : {A : Set} → A → A → A
choose x y = x

open-result : (x y z : Nat) → apply id (choose y z) ≡ y
open-result x y z = refl

concrete : apply (choose 2) 3 ≡ 2
concrete = refl
```
