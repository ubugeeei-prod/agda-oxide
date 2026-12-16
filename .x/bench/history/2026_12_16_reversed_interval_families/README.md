# Constant families on a reversed interval

[Decision 2173](../../../decisions/2173_reversed_interval_families.md)

On Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e` run
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src src/Foundations/Base.agda`.
Reference, cached, native and projection all advanced from 350:9 on
`36c05e44` to 503:32 on `1c0279c9`. An inline record translation
remains unsupported. Agda 2.8.0 accepted the original with
`agda --no-default-libraries src/Foundations/Base.agda`.

## Controls

Use a matching module declaration. All four modes and
`agda --double-check --no-libraries` accepted the first source
with either `~ i` or `i`. They rejected `i0`, `i ∧ i0` and `i ∧ ~ i`
with unresolved inference. The baseline failed to infer `F` at `~ i`.

```agda
{-# OPTIONS --safe --cubical #-}
module t where
open import Agda.Primitive.Cubical using (I; i0; i1) renaming (primINeg to ~_; primIMin to _∧_)
open import Agda.Builtin.Unit using (⊤; tt)
consume : {F : I → Set} → ((i : I) → F (~ i)) → ⊤
consume _ = tt
call : (A : Set) → (I → A) → ⊤
call A f = consume f
```

Replace everything after the imports with the following. All five
accepted the reversal and rejected both mutations, returning `p i`
in `turn` and changing the result of `reverse` to `x ≡ y`.

```agda
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
turn : {F : I → Set} {x : F i1} {y : F i0} →
       PathP (λ i → F (~ i)) x y → PathP F y x
turn p i = p (~ i)
reverse : (A : Set) (x y : A) → x ≡ y → y ≡ x
reverse A x y p = turn p
```

The native unification, instances, declarations, generalization and
elaboration suites passed 256, 110, 68, 41 and 135 cases respectively
plus four differentials.

## Equal results

With OxCaml 5.4.0+ox, warm both executables on the original. Repeat
the two lines for `callN` below for N from 0 through 639. The second
operand determines the family on the baseline too. Both builds check
641 definitions.

```agda
{-# OPTIONS --safe --cubical #-}
module cost_interval where
open import Agda.Primitive.Cubical using (I; i0; i1) renaming (primINeg to ~_; primIMin to _∧_)
open import Agda.Builtin.Unit using (⊤; tt)
consume : {F : I → Set} → ((i : I) → F (~ i)) → ((i : I) → F i) → ⊤
consume _ _ = tt
callN : (A : Set) → (I → A) → ⊤
callN A f = consume f f
```

For the rejection control rename the module to `cost_endpoint`, add
a blank line and append the following. Both builds report the same
unsolved implicit argument at 1291:11.

```agda
endpoint : {F : I → Set} → ((i : I) → F i0) → ⊤
endpoint _ = tt
bad : (A : Set) → (I → A) → ⊤
bad A f = endpoint f
```

Run fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference .tools/MODULE.agda`.

| Workload | Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Interval | 36c05e44 | 0.01 | 0.01 | 22380544 | 162288014 |
| Interval | 1c0279c9 | 0.01 | 0.01 | 22282240 | 160453686 |
| Interval | 1c0279c9 | 0.01 | 0.01 | 22282240 | 160063352 |
| Interval | 36c05e44 | 0.02 | 0.01 | 22380544 | 162131865 |
| Endpoint | 36c05e44 | 0.01 | 0.01 | 22528000 | 171243310 |
| Endpoint | 1c0279c9 | 0.02 | 0.01 | 22511616 | 170436934 |
| Endpoint | 1c0279c9 | 0.02 | 0.01 | 22511616 | 170258729 |
| Endpoint | 36c05e44 | 0.02 | 0.01 | 22544384 | 171533276 |

Mean retired instructions fell 1.203% on success and 0.607% on rejection.
Mean peak RSS fell 0.439% and 0.109% respectively. Mean wall time
changed by −0.005 s on success and +0.005 s on rejection, each below
one timer tick.
