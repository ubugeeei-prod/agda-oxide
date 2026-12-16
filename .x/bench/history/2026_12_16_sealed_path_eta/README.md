# Eta conversion for sealed paths

[Decision 2176](../../../decisions/2176_sealed_path_eta.md)

On Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e` run
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src src/Foundations/Base.agda`.
Reference, cached, native and projection all advanced from 522:25
on `d9d1cce7` to 661:50 on `480a8b92`. The path transport proof still
contains an unsolved implicit argument. Agda 2.8.0 accepted the
original with `agda --no-default-libraries src/Foundations/Base.agda`.

## Controls

All four modes and `agda --double-check --no-libraries` accepted the
following source and the reverse direction of the implication.

```agda
{-# OPTIONS --safe --erased-cubical #-}
module t where
open import Agda.Builtin.Cubical.Path using (_≡_)
opaque
  keep : {A : Set} {x y : A} → x ≡ y → x ≡ y
  keep p i = p i
eta : {A : Set} {x y : A} (P : x ≡ y → Set) (p : x ≡ y) → P (keep p) → P (λ i → keep p i)
eta P p u = u
```

Each rejected replacing `P (keep p)` with `P p`, or using an independent
`q : x ≡ y` inside the lambda. Alternatively replace both lines of
`eta` with this path between paths.

```agda
eta : {A : Set} {x y : A} (p : x ≡ y) → keep p ≡ (λ i → keep p i)
eta p j = keep p
```

The path passed. Changing its body to `p` or `λ i → keep p j` failed
the endpoint check. The baseline rejected all three positive controls.
The native suites passed 257 unification, 110 instance, 68 declaration,
41 generalization and 136 elaboration cases plus four differentials.

## Equal results

Use OxCaml 5.4.0+ox and warm both builds with the original module.
Use the first control in module `cost_sealed`. Repeat the following
pair of lines in place of `eta` with N from 0 through 383. Both
executables check 385 definitions.

```agda
etaN : {A : Set} {x y : A} (P : x ≡ y → Set) (p : x ≡ y) → P (λ i → keep p i) → P (λ i → keep p i)
etaN P p u = u
```

Rename the module to `cost_mismatch` and append the following to
exercise an unequal prefix. Both runs reject the conversion at 776:15.

```agda
eta : {A : Set} {x y : A} (P : x ≡ y → Set) (p q : x ≡ y) → P (keep p) → P (λ i → keep q i)
eta P p q u = u
```

Run fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference .tools/MODULE.agda`.

| Workload | Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Sealed | d9d1cce7 | 0.03 | 0.02 | 24969216 | 284786304 |
| Sealed | 480a8b92 | 0.03 | 0.02 | 24969216 | 285248299 |
| Sealed | 480a8b92 | 0.03 | 0.02 | 24969216 | 284973842 |
| Sealed | d9d1cce7 | 0.03 | 0.02 | 24969216 | 284719752 |
| Mismatch | d9d1cce7 | 0.03 | 0.02 | 25067520 | 286772780 |
| Mismatch | 480a8b92 | 0.03 | 0.02 | 24969216 | 286840836 |
| Mismatch | 480a8b92 | 0.03 | 0.02 | 24969216 | 286374286 |
| Mismatch | d9d1cce7 | 0.03 | 0.02 | 25034752 | 287285954 |

Mean instructions increased 0.126% on success and fell 0.147% on
rejection. Mean RSS was unchanged on success and fell 0.327% on
rejection. Wall and user times matched at timer precision.
