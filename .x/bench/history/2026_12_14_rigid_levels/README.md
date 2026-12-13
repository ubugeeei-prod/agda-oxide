# Rigid applications inside universe levels

[Decision 1172](../../../decisions/1172_rigid_levels.md) covers
these agda-unimath files at 6ccc9c784201eb7c07f0cdc4eb646d20c5d36817.
Use `ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT/src ROOT/src/FILE`
from a separate working directory with ROOT set to the checkout.
Agda 2.8.0 checked each original with `--double-check` and the
package flags. Each file also passed with the reference, cached,
native and projection evaluators at default limits.

| FILE | Rejection at 6de9a220 | Definitions after |
| --- | --- | ---: |
| foundation/large-binary-relations.lagda.md | 72:55 | 25 |
| category-theory/large-precategories.lagda.md | 53:41 | 43 |
| orthogonal-factorization-systems/global-function-classes.lagda.md | 86:3 | 24 |

All four evaluators and Agda 2.8.0 agreed on six reduced controls.
The original order works with and without a join. Swapping the
operands fails in both cases, as do repeating the first index and
adding an extra successor. The native suites passed 210 unification
cases, 90 metavariable cases and one level differential case.

## Equal-output comparison

Use Wide.agda below, repeating the last five lines for suffixes 0
through 127 on Family. The joined version also checks in the earlier
build because a top-level operand of the maximum can already wait
for a solution. Agda accepted the file with
`--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --without-K #-}
module Wide where

open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Sigma using (Σ; fst)

Box : (l : Level) → Set (lsuc l)
Box l = Σ (Set l) (λ A → A)
unbox : {l : Level} → Box l → Set l
unbox P = fst P

module Family0 {α : Level → Level} {β : Level → Level → Level}
  (A : (l : Level) → Set (α l))
  (R : {l k : Level} → A l → A k → Box (β l k ⊔ l ⊔ k)) where
  rel : {l k : Level} → A l → A k → Set (β l k ⊔ l ⊔ k)
  rel x y = unbox (R x y)
```

Build 6de9a220 with the pinned compiler on Apple Silicon (before)
and add the level change (final). Pass Wide.agda 16 times to each
fresh process running
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds reported 130 definitions for each operand. One warmup
pair preceded [eight measured pairs](pairs.csv), alternating the
order starting with final.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| before | 0.240 | 0.21 | 31,301,632 | 1,969,235,061 |
| final | 0.245 | 0.21 | 29,687,808 | 1,972,442,557 |

Median retired instructions rose 0.16% and peak RSS fell 5.16%.
Median user time stayed flat. The extra inspection preserves the
existing result here and allows the three comparisons above to wait.
