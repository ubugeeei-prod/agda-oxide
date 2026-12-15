# Explicit sorts in dependent telescopes

[Decision 2155](../../../decisions/2155_dependent_family_sorts.md)

In Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e` both
files failed on `Foundations/Pi/Base.agda:123:5` at `424f828f`.
At `236b2e24` they passed with the original package flags and
default budgets. Agda 2.8.0 checked the originals with
`agda --no-default-libraries src/FILE`. Run
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src src/FILE`.
Reference, cached, native and projection agreed on the results.

| File under src | Definitions |
| --- | ---: |
| Foundations/Pi/Base.agda | 46 |
| Foundations/Notation/Membership.agda | 33 |

Check the [standalone dependent family](../../../../agda-oxide/semantics/elab/declarations/declaration_blocks_test.ml)
under its test options and a matching module declaration. All four modes
and `agda --double-check --no-libraries` accepted the typed family and its
application. Both mutations, `(a : A) → B a → _` and
`(a : A) → _ → Set w`, raised `CantGeneralizeOverSorts` in Agda under
`-Werror`. Ag2O refused both on the undecided warning path.
The native declaration, generalization and elaborator suites passed
66, 41 and 134 cases respectively, plus four differentials.

## Equal results

Use OxCaml 5.4.0+ox. For this control omit the fatal warning flags on
both builds so both check the same 320 definitions. Write the following
as `.tools/cost_pi.agda`. Repeat the `CN` declaration with `N` from zero
through 319, then repeat the two lines for `useN` over the same range.

```agda
{-# OPTIONS --safe --erased-cubical #-}
module cost_pi where
open import Agda.Primitive using (Level)
private variable
  u v w : Level
  A : Set u
  B : A → Set v
  CN : (a : A) → B a → Set w
useN : (a : A) (b : B a) → CN a b → CN a b
useN _ _ x = x
```

Warm both executables with the variable declarations alone. An initial
candidate launch took 0.58 s wall and 0.01 s user time. For the full
source use fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference .tools/cost_pi.agda`.

| Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 424f828f | 0.04 | 0.03 | 24477696 | 317523430 |
| 236b2e24 | 0.04 | 0.03 | 24674304 | 318271704 |
| 236b2e24 | 0.03 | 0.03 | 24674304 | 318031897 |
| 424f828f | 0.03 | 0.03 | 24444928 | 317293858 |

Mean wall time was 0.035 s on both builds. Mean retired instructions
grew 0.234% and mean peak RSS grew 0.871%.
