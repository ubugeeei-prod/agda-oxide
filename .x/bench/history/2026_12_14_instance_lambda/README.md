# Lambda checking under instance search

[Decision 1164](../../../decisions/1164_instance_lambda.md) addresses
the nested telescope searches in these agda-unimath modules at
6ccc9c784201eb7c07f0cdc4eb646d20c5d36817. Both passed with the package
flags and Agda 2.8.0 `--double-check`, and with the reference evaluator
at default limits. Use
`ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT/src ROOT/src/FILE`
with ROOT set to the checkout.

| FILE | Definitions | Earlier blocker |
| --- | ---: | --- |
| category-theory/composition-operations-on-binary-families-of-sets.lagda.md | 17 | 206:15 |
| orthogonal-factorization-systems/function-classes.lagda.md | 43 | 105:41 |

All four evaluators and Agda 2.8.0 agreed on the six regression
controls using a code for a dependent function type. They also
checked the nested telescope example, and rejected an ambiguous
case with a local instance field. In the latter, the final argument
to `infer (λ x → use (λ y → y)) alternative` fixes the type of
`x` to a record carrying an instance competing with the default.
The failed search identified both candidates. These checks do not
establish coverage for indirect dependents. A separate probe of
`elementary-number-theory/addition-integers.lagda.md` next stopped
at `foundation-core/maybe.lagda.md` on injectivity without K.

## Equal-output comparison

Use this source as Wide.agda and repeat the last two lines for
suffixes 0 through 191. This checks the common path where an instance
immediately determines a lambda's first binder. The newly accepted
nested case would give different outputs across builds. Agda 2.8.0
accepted the workload with `--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --without-K #-}
module Wide where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool)

data Code : Set₁ where
  arr : (A : Set) → (A → Set) → Code

instance
  arrow : {A : Set} {B : A → Set} → Code
  arrow {A} {B} = arr A B

El : Code → Set
El (arr A B) = (x : A) → B x

use : {{c : Code}} → El c → El c
use f = f

ex0 : Nat → Bool → Nat
ex0 = use (λ x y → x)
```

On Apple Silicon, build dea0778a with the integer alias change
(before), then add the lambda change (try2) using the same pinned
compiler. Pass Wide.agda 16 times to a fresh process running
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds reported 197 definitions for every operand. After one
warmup pair, alternate the order for [eight measured pairs](pairs.csv),
starting with try2.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| before | 0.09 | 0.07 | 22,781,952 | 803,510,302.5 |
| try2 | 0.09 | 0.07 | 22,642,688 | 801,828,679.5 |

Median retired instructions decreased by 0.21% and elapsed time
was unchanged. The differences are small relative to run-to-run
variation.
