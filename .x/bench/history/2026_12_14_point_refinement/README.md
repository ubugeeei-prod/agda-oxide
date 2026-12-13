# Fresh metavariables after refining a point

Compare the baseline checker (ag2o760) and 2827bca0 with
[decision 1192](../../../decisions/1192_point_refinement.md) on
macOS arm64, OxCaml 5.4.0+ox. Build the CLI with
`dune build -j 2 agda-oxide/bin/agx.exe`.

## Compatibility

Use agda-unimath 6ccc9c78 and run
`ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include ROOT/src ROOT/src/synthetic-homotopy-theory/functoriality-loop-spaces.lagda.md`.
The reference baseline stopped at 118:5 with an unsolved implicit
argument. Reference, cached, native and projection modes checked all
42 definitions with the change at default limits. Agda 2.8.0 accepted
the original with its package flags and `--double-check`.

The four evaluators and Agda 2.8.0 with `--double-check --no-libraries`
accepted both orientations of the point equation, the corresponding
cases with the map packed in a record, and a reduced three-step
calculation on loops. They rejected an unrelated point, a residual
unconstrained parameter, a self-dependent replacement and splitting
through a record without eta. The safe context specification passed
Agda with `--double-check` and all four evaluators (172 definitions).
All 9 context cases and 69 index cases passed.

## Equal-output comparison

Repeat the last definition in Wide.agda with suffixes 0 through 95.
The blocked choice of point exercises the existing residual projection
case on both builds. Agda checked the workload with
`--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --without-K #-}
module Wide where
open import Agda.Builtin.Equality using (_≡_; refl)

record P : Set₁ where
  constructor pt
  field A : Set
        a : A
open P using (A; a)
same : {T : Set} (x : T) → x ≡ x
same x = refl

open import Agda.Builtin.Bool using (Bool; true; false)
choose : {T : Set} → Bool → T → T
choose true t = t
choose false t = t
test0 : {X Y : P} (f : A X → A Y) (b : Bool) → choose b (f (a X)) ≡ a Y → a Y ≡ a Y
test0 {X} f b refl = same (choose b (f (a X)))
```

Pass Wide.agda eight times in each invocation of
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds reported 102 definitions for each operand. One warmup
pair preceded [eight measured pairs](pairs.csv), alternating build
order starting with the candidate.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| initial | 0.09 | 0.065 | 23,232,512 | 624,051,153 |
| after | 0.09 | 0.070 | 23,404,544 | 624,506,245.5 |

Median wall time was unchanged, user time rose by 5 ms, peak RSS
rose by 168 KiB and retired instructions rose by 0.073%.
