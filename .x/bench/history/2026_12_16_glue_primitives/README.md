# External Glue operations in Kitcat

Kitcat at `c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37` supplies
`src/Core/Glue.lagda.md` with SHA-256
`842b5351d0d380dab87f5433e1e5477402691645db96d1d0ea6ce583af20f7fd`.
Agda 2.8.0 accepted the original module in a scratch copy with the
package options.

```sh
cd src
agda --no-default-libraries --ignore-interfaces Core/Glue.lagda.md
```

Use the pinned OxCaml 5.4.0+ox build of `agda-oxide/bin/agx.exe` on
the shared Apple M2 Max. Each process checks the full import graph at
default limits, with `ROOT` set to Kitcat's source directory.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Core/Glue.lagda.md"
```

The baseline at 36c05e44 failed on line 17 at the first primitive.
The patch checked six definitions with identical output in each mode.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.14 | 0.13 | 37421056 | 1360076148 |
| Cached | 0.14 | 0.13 | 37388288 | 1356621822 |
| Native | 0.15 | 0.14 | 37404672 | 1357645365 |
| Projection | 0.14 | 0.14 | 37257216 | 1361422611 |

## Equal work

For the shared embedded path use `cost_glue.agda` with this source.
Repeat the final two lines 200 more times, changing the theorem name in
each copy to `observe-0` through `observe-199`.

```agda
{-# OPTIONS --safe --cubical #-}
module cost_glue where
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue; prim^unglue; _≃_)
open import Agda.Primitive.Cubical using (i1)
open import Agda.Builtin.Sigma using (fst)
open import Agda.Builtin.Cubical.Path using (_≡_)
total : ∀ {a b} {A : Set a} {B : Set b} (e : B ≃ A) (z : B) → A
total {A = A} {B} e z = prim^unglue {A = A} {φ = i1} {T = λ _ → B} {e = λ _ → e} z
total-β : ∀ {a b} {A : Set a} {B : Set b} (e : B ≃ A) (z : B) → total e z ≡ fst e z
total-β e z _ = fst e z
```

Run the command above in reference mode with the file's directory
as the include root and `cost_glue.agda` as input. All 12 processes in
three A, B, B, A groups checked 202 definitions with identical output.
Agda also accepted the control. [Samples](samples.tsv) include the
first process's higher wall time.

| Median | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 0.02 | 0.02 | 23527424 | 246556096 |
| Patch | 0.02 | 0.02 | 23592960 | 246052828.5 |

Median RSS rose by 64 KiB. Instruction counts differed by about 0.2%.
The short runs support no speed claim.

## Controls

Agda 2.8.0 with `--no-libraries --double-check --ignore-interfaces`
and all four local modes agreed on two accepted controls and nine
rejections. The accepted cases use the embedded equivalence with a
total-face computation, and a separate contraction record with a
computing extension. Rejections cover the base binder, erasure,
universe, map direction, introduction result, elimination input,
incompatible face, and duplicate imports in both orders. For erasure
Agda diagnosed use of an erased variable and Ag2O rejected the
primitive signature.

Two additional cases with postulated extensions, one with reversed
contraction paths, were accepted by Agda. Ag2O conservatively reports
unsupported evidence. Neither contributes a package success.

Lint, 111 pragma cases, 116 expression cases, 135 elaboration cases,
145 evaluator cases, 255 unification cases and 34 JIT Glue cases
passed, together with the primitive and interval differentials.
All six affected specification files passed upstream double checking
and local checking. The revised endpoint model passed in all four
modes.
