# Constant path types and Cubical Mini Foundations.Base

[Decision 2180](../../../decisions/2180_reversed_path_types.md)

## Original source

Use Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e`. The SHA-256
of `src/Foundations/Base.agda` is
`1d08ec179e2278154ce7bcbd688331dee74c284c1d30a9f72429de335780b01e`.
Agda 2.8.0 accepted the full module with
`agda --no-default-libraries src/Foundations/Base.agda`.
Run `ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src src/Foundations/Base.agda`
with the original library flags and default limits.

| Mode | 8e9699e3 | 8146e74f |
| --- | --- | --- |
| Reference | Unsolved implicit at 679:5 | 124 definitions |
| Cached | Unsolved implicit at 679:5 | 124 definitions |
| Native | Unsolved implicit at 679:5 | 124 definitions |
| Projection | Unsolved implicit at 679:5 | 124 definitions |

In a separate copy change `left p` to `left (symₚ p)` only on line 679.
Agda rejected `symₚ p` at 679.31–37 with unequal terms. All four modes
rejected the reversed endpoints at 679:36.

## Reduced controls

All four modes and `agda --double-check --no-libraries` accepted the
following source and its variant with `i` instead of `~ i`. All
rejected replacing `~ i` with `i0`, `i ∧ ~ i` or `i ∧ i0` as
unresolved. The baseline left the reversed case unsolved.

```agda
{-# OPTIONS --safe --cubical #-}
module t where
open import Agda.Primitive.Cubical using (I; i0; i1) renaming (primINeg to ~_; primIMin to _∧_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
consume : {F : I → Set} → ((i : I) → F (~ i)) → ⊤
consume _ = tt
call : (A : Set) (x y : A) → (I → x ≡ y) → ⊤
call A x y f = consume f
```

The native suites passed 258 unification, 110 instance, 68 declaration,
41 generalization and 136 elaboration cases plus four differentials.

## Equal results

Use OxCaml 5.4.0+ox. Warm both builds on the original. In module
`cost_path_type` keep the options and imports above, then use the
following lines. Repeat the `callN` pair for N from 0 through 383.
The second operand resolves the family on the baseline too. Both
builds accept 385 definitions.

```agda
consume : {F : I → Set} → ((i : I) → F (~ i)) → ((i : I) → F i) → ⊤
consume _ _ = tt
callN : (A : Set) (x y : A) → (I → x ≡ y) → ⊤
callN A x y f = consume f f
```

Rename the module to `cost_path_hole` and append the following for
the negative control. Both builds report an unsolved implicit at 779:16.

```agda
point : {F : I → Set} → ((i : I) → F (i0)) → ⊤
point _ = tt
call : (A : Set) (x y : A) → (I → x ≡ y) → ⊤
call A x y f = point f
```

Run fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference .tools/MODULE.agda`.

| Workload | Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Path type | 8e9699e3 | 0.02 | 0.01 | 22528000 | 167976989 |
| Path type | 8146e74f | 0.02 | 0.01 | 22560768 | 167012692 |
| Path type | 8146e74f | 0.02 | 0.01 | 22528000 | 167129042 |
| Path type | 8e9699e3 | 0.02 | 0.01 | 22528000 | 167502309 |
| Path hole | 8e9699e3 | 0.02 | 0.01 | 22544384 | 169588626 |
| Path hole | 8146e74f | 0.02 | 0.01 | 22577152 | 168868148 |
| Path hole | 8146e74f | 0.02 | 0.01 | 22593536 | 168869909 |
| Path hole | 8e9699e3 | 0.02 | 0.01 | 22560768 | 170021704 |

Mean instructions fell 0.399% on success and 0.551% on rejection.
Mean RSS increased 0.073% and 0.145% respectively. Wall and user
times matched at timer precision.
