# Selecting fields without intermediate bindings

Compare release builds from bc3dd2dc with and without the
[field selection change](../../../decisions/0942_field_observations.md).
Both used OxCaml 5.4.0+ox on macOS 26.0 arm64. The modes have separate baselines.

## Full module checks

Each fresh process ran agx check with one job. The runner alternated module
and binary order, discarded a warm-up pair for each module, and retained
seven pairs. It checked the output path and the number of definitions
(59 for Rational, 24 for Subtypes, 118 for Bool and 2099 for Nat).
The tables show separate elapsed-time medians and median within-pair
changes. Wall time includes launch and collection. Darwin time reports
retired instructions and peak resident bytes, and the CLI reports cumulative
OCaml allocations at exit.

**Native mode** ([seven pairs](native.csv))

| Module | Seconds before → after | Elapsed | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 3.793 → 3.790 | −0.24% | −2.88% | −3.64% | −1.80% |
| Cubical.Foundations.Cubes.Subtypes | 0.432 → 0.434 | +0.71% | −0.63% | <0.01% | +0.11% |
| Data.Bool.Solver | 0.255 → 0.254 | −0.41% | −0.44% | −0.50% | −0.04% |
| Data.Nat.Properties | 0.204 → 0.206 | −0.15% | <0.01% | −0.41% | +0.48% |

**Reference mode** ([seven pairs](reference.csv))

| Module | Seconds before → after | Elapsed | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 3.709 → 3.649 | −0.47% | −2.00% | −1.55% | −0.39% |
| Cubical.Foundations.Cubes.Subtypes | 0.430 → 0.434 | +1.06% | −0.62% | <0.01% | +0.11% |
| Data.Bool.Solver | 0.247 → 0.248 | +0.12% | −0.08% | <0.01% | +0.01% |
| Data.Nat.Properties | 0.198 → 0.199 | −0.45% | −0.08% | <0.01% | +0.12% |

The native Rational check allocated 17,109,275,344 bytes before and
16,485,917,800 after, a saving of 623,357,544 bytes per check. Its paired
elapsed time fell by 0.24%. Native Subtypes took 0.71% longer even as its
instruction count fell. These runs show a reduction in evaluator work
with mixed effects on whole-module elapsed time.

## Where the work occurs

In a 1 ms baseline sample of a native Rational check, the application
collector was the most frequent top frame, with 437 samples. The variable-run
helper had 333 and the case-tree evaluator had 189. A separate instrumented
build counted exact field calls over validated variable intervals and selected
branches that bind slot zero immediately before a body. The counts distinguish
branches returning slot zero or one from those evaluating a closed head.
The field call counter requires the installed tree identity and arity to match.
[Sampled frames](samples.csv) · [Counts by module](counts.csv) · [Counter patch](counts.patch)

The [exploratory trials](trials.csv) used the same native-mode checks. The
alias trial specialized variable alias bodies after creating the branch
environment. The split trial also fused nonterminal field aliases. The
terminal trial constructed an environment only when the terminal body
needed it. The field_run trial used the rightmost caller value on a saturated
projection. The leaves trial extended it to constructors and opaque globals.
That extension saved more bytes on Rational but retired more instructions
than field_run there. The single_scan trial combined the two selected
reductions and checked one variable per scan iteration. The lookup trial
also changed generic environment lookup and skip operations. It added
instructions on Subtypes relative to baseline. The pairs trial retained the
existing generic lookup and checked up to two consecutive variables or lambda
binders per loop iteration.

## Per-call controls

The probe evaluates prebuilt syntax and checks the value, depth and step
count on each batch. It uses an exact projection over a caller interval, a gap
control, and a unary constructor branch that returns the alias, a constant,
or an application. The case application builds a binding environment for its
computed result. Two additional caller slots follow the projection's
argument interval. Numbers below are medians over nine alternating pairs,
with 1,200,000 divided by arity calls per process. Bytes are rounded per call
and include 80 bytes of measurement overhead per batch.
[Raw per-call measurements](micro.csv)

| Case | Arity | ns before → after | Bytes before → after |
| --- | ---: | ---: | ---: |
| field | 2 | 10.57 → 8.48 | 24 → 0 |
| field | 3 | 12.00 → 8.95 | 48 → 0 |
| field | 8 | 21.76 → 10.94 | 168 → 0 |
| field | 32 | 73.61 → 31.28 | 744 → 0 |
| gap | 8 | 23.51 → 23.64 | 168 → 168 |
| alias | 1 | 21.52 → 17.59 | 96 → 48 |
| constant | 1 | 30.85 → 28.29 | 120 → 72 |
| application | 1 | 26.79 → 25.33 | 144 → 144 |

## Replay

Use two checkouts of bc3dd2dc. Apply only the production core/eval.ml diff
from the implementation commit to the candidate. Apply the
[measurement harness](../2026_12_13_case_bindings/measurement.patch)
and then the [probe changes](probe.patch) to both checkouts. Build both
with the pinned compiler.

```sh
dune build --profile release agda-oxide/bin/agx.exe trial/rounds.exe trial/probe.exe
```

From a workspace with the pinned standard library and Cubical fixtures,
pass the absolute _build/default directories of the two checkouts.

```sh
"$AFTER/trial/rounds.exe" packages "$BEFORE" "$AFTER" 7 native
"$AFTER/trial/rounds.exe" packages "$BEFORE" "$AFTER" 7
"$AFTER/trial/rounds.exe" micro "$BEFORE" "$AFTER" 9
```

## Source and resource controls

Save the source below as observations.agda. Both binaries accepted its
11 definitions at 568 steps and exhausted the budget at 567. Changing the
expected result in concrete to 8 gave the same typing diagnostic at line 30,
column 12 at 573 steps and exhaustion at 572. Reference, cached, native
and projection modes agreed on exit status, diagnostics and successful
output. Agda 2.8.0 with --double-check --no-libraries accepted the original
source and rejected the incorrect equality.

```agda
module observations where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data Box (A : Set) : Set where
  wrap : A → Box A

unwrap : {A : Set} → Box A → A
unwrap (wrap x) = x

tag : {A : Set} → Box A → Bool
tag (wrap x) = true

record Pair (A B : Set) : Set where
  constructor pair
  field first : A

read : (A B : Set) (p : Pair A B) → A
read A B p = Pair.first p

open-result : (x : Nat) → unwrap (wrap x) ≡ x
open-result x = refl

tag-result : (x : Nat) → tag (wrap x) ≡ true
tag-result x = refl

concrete : read Nat Bool (pair 7) ≡ 7
concrete = refl
```
