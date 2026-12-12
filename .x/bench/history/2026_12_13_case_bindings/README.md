# Passing application arguments to case trees

Compare c86edecf with the [case binder change](../../../decisions/0921_case_argument_bindings.md)
applied to that revision. The pinned OxCaml 5.4.0+ox release builds used the
same kernel flags on macOS 26.0 arm64. The previous
[checker samples](../2026_12_13_curried_projection/README.md#type-checking)
identified both sides of the handoff.

## Type checking

Each pair checks the same module in separate processes with one job. The
runner alternates binary and module order, discards the first pair for each
module, and verifies the exact output path and declaration count. Wall time
includes launch and collection. Both CLIs report cumulative OCaml allocation
at exit. Darwin time supplies retired instructions and peak resident bytes.
The tables report separate wall-time medians and median within-pair
percentage changes. Small wall-time differences are sensitive to scheduling. An allocation
reduction describes total allocations across the check.

**Reference mode** ([7 pairs](packages.csv))

| Module | Baseline → candidate, seconds | Elapsed | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 4.226 → 4.161 | −2.31% | −2.73% | −2.24% | +0.79% |
| Cubical.Foundations.Cubes.Subtypes | 0.493 → 0.480 | −2.14% | −2.71% | −1.53% | −0.10% |
| Data.Bool.Solver | 0.275 → 0.277 | +1.10% | −0.41% | −0.69% | +0.32% |
| Data.Nat.Properties | 0.221 → 0.221 | −0.49% | −0.61% | −0.74% | +0.21% |

**Native mode** ([5 pairs](native.csv))

| Module | Baseline → candidate, seconds | Elapsed | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 4.176 → 4.038 | −3.72% | −2.36% | −1.49% | +0.68% |
| Cubical.Foundations.Cubes.Subtypes | 0.490 → 0.468 | −5.67% | −3.24% | −1.52% | +0.13% |
| Data.Bool.Solver | 0.257 → 0.255 | −0.02% | −0.56% | −0.69% | +0.25% |
| Data.Nat.Properties | 0.204 → 0.202 | −1.15% | −0.75% | −0.73% | +0.03% |

## Applying a named definition

The [application probe](micro.csv) evaluates prebuilt application syntax in an
open environment of distinct values. It checks physical identity on successful
calls, exact spines on partial or blocked calls, and depth and fuel after
each batch. The split control uses a literal test with an empty table and a
fallback. The blocked control substitutes a rigid neutral for its scrutinee.
Each batch runs the integer part of 1,200,000 divided by arity. The table
gives separate medians over nine pairs. Bytes are rounded per call and
include the counter's 80 bytes per batch.

| Case | Arity | Wall ns before → after | Bytes before → after |
| --- | ---: | ---: | ---: |
| body | 1 | 9.98 → 8.97 | 48 → 24 |
| body | 2 | 14.17 → 13.30 | 96 → 72 |
| body | 3 | 16.78 → 14.85 | 144 → 120 |
| body | 8 | 29.92 → 25.87 | 384 → 360 |
| body | 32 | 96.19 → 81.01 | 1536 → 1512 |
| bound | 8 | 32.56 → 28.22 | 408 → 408 |
| split | 8 | 35.32 → 30.75 | 384 → 384 |
| partial | 8 | 138.09 → 132.58 | 728 → 728 |
| blocked | 8 | 143.10 → 138.02 | 736 → 736 |

## Where the saved work comes from

The collector can recognize the ordinary call immediately in reference mode.
In cached and native mode only a one-argument Boolean call can reach the
family plan. Passing longer calls directly to their tree supplies the allocation
savings there. Projection mode retains its multi-argument plan lookup and uses
the shared binder traversal on a miss. With the direct entry restricted
to reference mode, the [native control](native_generic.csv) allocated just
eight more bytes per check than baseline across the four modules. To replay
that control, use the guard `st.evaluation = Uncached` in the collector.

A [separate baseline build](counts.patch) counted syntactically named
function applications with an installed tree and no builtin. In a single
Data.Rational.Solver check, 12,075,009 calls exactly saturated the initial
Bind nodes and reached a Body. Another 9,601,583 exactly saturated the
binders and reached a constructor split. The [source-shape counts](shapes.csv)
distinguish arity, saturation, terminal node, and whether the arguments
formed a contiguous run of variables through the end of the caller's
environment. The count build did not supply the timings.

The [alternatives](trials.csv) each used the same baseline and module checks.
The [shared-suffix trial](shared_suffix.patch) recognized contiguous variables
and ran the body in the caller's environment. It cut Rational.Solver
allocation by 6.46% but took 7.89% longer. The [syntax prewalk](prewalk.patch)
recognized a saturated call before filling the callee environment directly.
It saved 7.15% allocation and took 12.29% longer on the same root. The
[two-argument collector](two_arguments.patch) saved 3.73% allocation there
but executed 6.83% more instructions. Its extra dispatch ran while collecting
the spine. These three trials used five, three and three measured pairs.

The collector-only and case-tree-only trials used seven pairs. The latter
also reused an arbitrary singleton argument list as the environment, as did
an intermediate combined build. This failed the quoted-operand regression.
The published implementation shares only the collector's own fresh singleton.

## Replay

Use two checkouts of c86edecf. Apply only the evaluator diff from the
implementation commit to the candidate. Apply [measurement.patch](measurement.patch)
to both, then build in each checkout:

```sh
dune build --profile release agda-oxide/bin/agx.exe trial/probe.exe trial/rounds.exe
```

From a workspace with the pinned standard library 2a5a0dec and Cubical
b150186d fixture checkouts, pass the absolute paths of the two
`_build/default` directories as BEFORE and AFTER.

```sh
"$AFTER/trial/rounds.exe" packages "$BEFORE" "$AFTER" 7
"$AFTER/trial/rounds.exe" packages "$BEFORE" "$AFTER" 5 native
"$AFTER/trial/rounds.exe" micro "$BEFORE" "$AFTER" 9
```

Each trial patch applies independently to c86edecf.

## Source and resource controls

Save the following source as bind_call.agda. Both releases accepted its six
declarations at 559 steps and exhausted the budget at 558. Changing the
expected value of concrete to 1 produced the same typing diagnostic at line
23, column 12 at 564 steps and exhaustion at 563. Reference, cached, native
and projection modes reproduced all four outcomes. Upstream Agda 2.8.0
with --double-check --no-libraries accepted the valid file and rejected the
incorrect equality.

```agda
module bind_call where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

choose : Nat → Nat → Nat → Nat
choose x zero    y = x
choose x (suc _) y = y

apply₂ : (Nat → Nat → Nat) → Nat → Nat → Nat
apply₂ f x y = f x y

middle : Nat → Nat → Nat → Nat
middle x y z = y

at-zero : (x y : Nat) → choose x zero y ≡ x
at-zero x y = refl

at-suc : (x y : Nat) → apply₂ (choose x) (suc zero) y ≡ y
at-suc x y = refl

concrete : middle 1 2 3 ≡ 2
concrete = refl
```
