# Depth checks in curried application

Compare 07bd2078 with [the shared binder loop](../../../decisions/0887_curried_depth.md).
Both builds used the pinned OxCaml 5.4.0+ox development profile on
macOS 26.6.2 arm64. The Eval library used `-O3 -zero-alloc-check all`.

## Package checks

Run `agx check --jobs 1 --include ROOT PATH` in a fresh process for each
measurement, alternating order and discarding a warm-up pair per root.
Use the pinned Cubical checkout b150186d and the standard library 2a5a0dec
src directory as include roots. Check exit status zero, no diagnostics and
the exact output `checked PATH (N definitions)` followed by a newline. Wall
time includes launch and collection with `/usr/bin/time -lp`, which supplies
user CPU time, peak resident bytes and retired instructions. Other builds
ran concurrently. The CPU timer resolves 10 ms.

Medians of the [paired checks](packages.csv)

| Module | N | Pairs | Wall ms | User CPU s | Peak RSS change | Instructions change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cubical.Foundations.Cubes.Subtypes | 24 | 11 | 1020.269 → 950.258 | 0.99 → 0.92 | −0.13% | −6.99% |
| Cubical.Foundations.Cubes.Dependent | 18 | 11 | 259.802 → 258.308 | 0.24 → 0.24 | +0.03% | −0.13% |
| Data.Nat.Properties | 2099 | 9 | 395.964 → 386.441 | 0.36 → 0.35 | +0.02% | −0.72% |
| Data.Rational.Solver | 59 | 5 | 8306.056 → 7922.534 | 8.22 → 7.81 | −0.33% | −7.47% |

Median wall time decreased by 6.86% for Subtypes and 4.62% for
Rational.Solver. The before and after instruction ranges are disjoint
on both modules.

The small changes on Dependent and Nat.Properties fall within the range
of observations. Both increased median peak RSS by 16 KiB.

In a pilot, taking [two binders](double.csv) per iteration with a shortcut
for an empty tail reduced Subtypes wall time by 8.15% relative to baseline
over three pairs. It saved fewer instructions there than the
[single binder loop](single.csv), 6.37% against 7.02%, and increased
Dependent instructions by 0.50%. Keep the simpler loop.

## Applying existing values

[The native probe](applied.csv) linked the original Eval source as Before
and the candidate as Eval. With no steps and a depth limit of one,
prebuild n nested lambdas returning the innermost variable, then call
`apply_all` on the same value and n distinct natural literals. Assert
physical identity with the last argument and a released depth on every
iteration. Each batch took the integer part of 1,500,000 divided by n
iterations after a full major collection. Alternate order and discard
the first pair. Report median `Sys.time` and `Gc.allocated_bytes` deltas
per call across nine measured pairs. Both measurements include assertions.

| Arguments | Before ns | After ns | Bytes in both builds |
| ---: | ---: | ---: | ---: |
| 1 | 10.011 | 9.193 | 0 |
| 2 | 11.767 | 10.033 | 24 |
| 4 | 22.827 | 13.992 | 72 |
| 8 | 45.835 | 17.840 | 168 |
| 32 | 184.469 | 54.379 | 744 |
| 128 | 734.170 | 230.585 | 3048.01 |

## Step boundaries

Both builds accepted the following file with `--max-steps 562`. Change
the module name to wrong_binder and the expected middle value from 2 to 1.
Both builds produced identical type errors at line 15, column 10 with
`--max-steps 532`. Each file reported resource exhaustion one step below
its boundary in both builds. Agda 2.8.0 with `--no-libraries --double-check`
confirmed acceptance and rejection.

```agda
module binders where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

run : (Nat → Nat → Nat → Nat) → Nat
run f = f 1 2 3

first : run (λ x y z → x) ≡ 1
first = refl

last : run (λ x y z → z) ≡ 3
last = refl

middle : run (λ x y z → (λ _ → y) z) ≡ 2
middle = refl

pick : (Nat → Nat) → Nat → Nat → Nat
pick f _ = f

surplus : pick (λ x → x) 4 5 ≡ 5
surplus = refl
```
