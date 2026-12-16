# Reflection under later binders

[Decision 2178](../../../decisions/2178_inner_path_reflection.md)

On Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e` run
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src src/Foundations/Base.agda`.
Reference, cached, native and projection all advanced from 661:50
on `480a8b92` to 679:5 on `8e9699e3`. Agda 2.8.0 accepted the original
with `agda --no-default-libraries src/Foundations/Base.agda`.

## Controls

All four modes and `agda --double-check --no-libraries` accepted this
standalone test. The baseline left the path unsolved.

```agda
{-# OPTIONS --safe --cubical #-}
module t where
open import Agda.Primitive.Cubical using (I; i0; i1) renaming (primINeg to ~_; primIMin to _∧_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
record See {A : Set} (f : I → I → A) : Set where
  constructor seen
use : {A : Set} {x y : A} {p : y ≡ x} → See (λ i j → p (~ i)) → ⊤
use _ = tt
go : {A : Set} {x y : A} (q : x ≡ y) → See (λ i j → q i) → ⊤
go {A} {x} {y} q s = use {A} {x} {y} s
```

Agda rejected using `q j` because the inferred path cannot depend on
the later variable. It rejected changing the final two hidden arguments
of `use` to `{x} {x}`, `{y} {y}` or `{y} {x}` as unequal terms. All
four modes rejected each mutation with an unsolved argument.
The native suites passed 257 unification, 110 instance, 68 declaration,
41 generalization and 136 elaboration cases plus four differentials.

## Equal results

Use OxCaml 5.4.0+ox. Warm both builds on the original. In module
`cost_older`, replace the lines starting at the `use` declaration
with the following, repeating the two lines for `goN` for N from
0 through 299. The extra operand supplies a solution on the baseline
too. Both builds accept 303 definitions.

```agda
use : {A : Set} {x y : A} {p : y ≡ x} → See (λ i j → p (~ i)) → See (λ i j → p j) → ⊤
use _ _ = tt
goN : {A : Set} {x y : A} (q : x ≡ y) → See (λ i j → q i) → See (λ i j → q (~ j)) → ⊤
goN {A} {x} {y} q s t = use {A} {x} {y} s t
```

Rename the module `cost_bad_left` and append the following for the
failure control. Both builds report an unsolved argument at 613:22.

```agda
other : {A : Set} {x y : A} {p : y ≡ x} → See (λ i j → p (~ i)) → ⊤
other _ = tt
go : {A : Set} {x y : A} (q : x ≡ y) → See (λ i j → q i) → ⊤
go {A} {x} {y} q s = other {A} {y} {y} s
```

Run fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference .tools/MODULE.agda`.

| Workload | Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Older | 480a8b92 | 0.02 | 0.02 | 24264704 | 222498322 |
| Older | 8e9699e3 | 0.02 | 0.02 | 24133632 | 224981962 |
| Older | 8e9699e3 | 0.02 | 0.02 | 24100864 | 224682667 |
| Older | 480a8b92 | 0.02 | 0.02 | 24215552 | 222093808 |
| Bad left | 480a8b92 | 0.02 | 0.02 | 24182784 | 224055440 |
| Bad left | 8e9699e3 | 0.02 | 0.02 | 24182784 | 226241485 |
| Bad left | 8e9699e3 | 0.02 | 0.02 | 24215552 | 226409659 |
| Bad left | 480a8b92 | 0.02 | 0.02 | 24182784 | 224097532 |

Mean instructions increased 1.141% on success and 1.004% on rejection.
Mean RSS changed by −0.507% and +0.068% respectively. User and wall
time matched at timer precision.
