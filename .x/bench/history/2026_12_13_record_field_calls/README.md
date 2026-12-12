# Evaluating record field calls

The release builds compare 3ba9b5af with the [field-call specialization](../../../decisions/0936_record_field_calls.md)
applied to that revision. Both used OxCaml 5.4.0+ox on macOS 26.0 arm64.
The modes have separate baselines.

## Checking packages

Each fresh process ran agx check with one job. Binary and module order
alternated, one warm-up pair per module was discarded, and seven pairs were
retained. The runner checked the output path and declaration count (59 on
Rational, 24 on Subtypes, 118 on Bool and 2099 on Nat). Elapsed seconds
include launch and collection. The tables report separate elapsed medians and
median within-pair changes. Darwin time supplies retired instructions and peak
resident bytes. The two CLIs report cumulative OCaml allocation at exit.

**Native mode** ([measurements](native.csv))

| Module | Seconds before → after | Elapsed | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 4.224 → 4.023 | −2.85% | −2.57% | −5.48% | −0.25% |
| Cubical.Foundations.Cubes.Subtypes | 0.476 → 0.465 | −2.33% | −1.83% | −3.75% | −0.53% |
| Data.Bool.Solver | 0.283 → 0.285 | +0.34% | −0.59% | −2.37% | +0.19% |
| Data.Nat.Properties | 0.225 → 0.225 | +0.71% | −1.25% | −2.54% | −0.31% |

**Reference mode** ([measurements](reference.csv))

| Module | Seconds before → after | Elapsed | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 3.903 → 3.828 | −1.45% | −1.46% | −1.60% | +1.03% |
| Cubical.Foundations.Cubes.Subtypes | 0.450 → 0.439 | −1.71% | −0.74% | −0.74% | +0.64% |
| Data.Bool.Solver | 0.258 → 0.262 | +0.06% | −0.50% | −1.28% | +0.01% |
| Data.Nat.Properties | 0.209 → 0.211 | −0.57% | −1.00% | −1.48% | −0.09% |

On Rational the native check allocated 18,101,556,192 bytes before the
change and 17,109,229,600 bytes after it. The reference check saved
287,788,216 bytes from the shared evaluator change. Wall-time differences
on the two shortest modules were below 1% in both modes.

## Choosing the reduction

Two 1 ms profiles of baseline native Rational checks still placed variable
reads, application collection, consecutive meta calls and case-tree binding
among the top frames. A separate build counted the syntactic operations.
Of 3,869,624 meta results with a projection body, 3,869,070 projected once
from a variable. In direct named cases, 5,689,718 bodies projected once from
a variable, always the last consumed binder. Of these, 2,885,468 had three
binders. The counter build supplied no timings.
[Sampled frames](samples.csv) · [Counts](counts.csv) · [Counter patch](counts.patch)

The [three-pair exploratory comparisons](trials.csv) use the same native
baseline. The source-application cache (recipe) scanned on misses and still
had to validate the caller interval on hits. It added 9.52% instructions on
Rational. Recursively interpreting projection chains (projections) saved
1.59% of allocation there but handled the common variable result through
an extra helper. Recognizing the single-field case directly (direct) kept the
same allocation saving with fewer instructions. The fields_trial also
specialized lookup in short reversed constructor field lists. Its instruction
results varied by module. The wrapper trial added a 256-entry table of
function trees consulted at call time. The published trial classified field
calls once during tree installation. The final implementation keeps the
single-field reduction and installation-time classification in cached and
native modes. It uses the existing constructor field lookup.

## Checking the boundary

The allocation regression evaluates a solved meta that projects a caller
record 100,000 times. The returned field has the original object's identity.
Only the measurement counter's 80 bytes were allocated over the batch.
Other cases exercise captured records, unresolved spines, partial calls that
rewrite, withheld or replaced trees, surplus application, and exact depth
and step limits.

Save the source below as fields.agda. Baseline and candidate accepted all nine
definitions at 561 steps and reported resource exhaustion at 560. Replacing
the expected value 2 in concrete with 3 gave the same diagnostic at line 25,
column 12 at 566 steps and resource exhaustion at 565. Reference, cached,
native and projection modes agreed on exit status, output and diagnostics.
Upstream Agda 2.8.0 with --double-check --no-libraries accepted the original
file and rejected the incorrect equality.

```agda
module fields where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Pair (A B : Set) : Set where
  constructor pair
  field
    first : A
    second : B

id : {A : Set} → A → A
id x = x

read : {A B : Set} → Pair A B → A
read p = Pair.first p

open-result : (x y : Nat) → read (pair x y) ≡ x
open-result x y = refl

call-field : Pair (Nat → Nat) Nat → Nat → Nat
call-field p x = Pair.first p x

concrete : call-field (pair id 5) 2 ≡ 2
concrete = refl
```

## Replay

Use two checkouts of 3ba9b5af and apply the production changes to core/term.ml,
core/eval.ml and elab/session.ml from the implementation commit to the
candidate. Apply the [measurement harness](../2026_12_13_case_bindings/measurement.patch)
to both. Build each with the pinned toolchain.

```sh
dune build --profile release agda-oxide/bin/agx.exe trial/rounds.exe
```

From a workspace with the pinned standard library and Cubical fixtures, give
the runner absolute paths to the two _build/default directories.

```sh
"$AFTER/trial/rounds.exe" packages "$BEFORE" "$AFTER" 7 native
"$AFTER/trial/rounds.exe" packages "$BEFORE" "$AFTER" 7
```
