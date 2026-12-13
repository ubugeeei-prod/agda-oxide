# Infix expressions inside reasoning steps

[Decision 1180](../../../decisions/1180_infix_steps.md) covers
`order-theory/join-semilattices.lagda.md` in agda-unimath at
6ccc9c784201eb7c07f0cdc4eb646d20c5d36817.
With ROOT set to that checkout, run
`ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT/src ROOT/src/order-theory/join-semilattices.lagda.md`.
The baseline stopped at 507:15. The new build checked all 112
definitions with all four evaluators. Agda 2.8.0 accepted the original with its package
flags and `--double-check`.

All four evaluators and Agda 2.8.0 agreed on nine focused controls.
They accepted steps with a tighter, equal or lower precedence inner
infix, a simple step and an ordinary comparison. They rejected a
missing proof, a missing delimiter, a pair of non-associative
inner infixes and a claim that the two-step result was 209 instead
of 208. A separate ambiguous control remains a known difference
described in the decision. Native tests passed 31 mixfix and 21
operator cases.

## Equal-output comparison

Use Wide.agda below, repeating its final two lines for suffixes
0 through 95 on result. Setting the private disjunction to level
25 lets both builds parse the same 16-step chains. Agda accepted
the workload with `--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe #-}
module Wide where

open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

module Reason (k : Nat) where
  infixl 1 start_
  infixl 0 step

  start_ : Nat → Nat
  start_ n = n

  step : Nat → Nat → Nat → Nat
  step n m p = (n * k) + m + p

  syntax step u z v = u ≤ z by v

private
  _≤_ : Nat → Nat → Nat
  x ≤ y = x * y
  infixr 25 _∨_
  _∨_ : Nat → Nat → Nat
  x ∨ y = x + y

result0 : Nat
result0 = let open Reason 1 in start 1 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4 ≤ 2 ∨ 3 by 4
```

Build 61db273a with the pinned compiler on Apple Silicon (before),
then add the resolver change (after). Pass Wide.agda eight times to
each fresh process running
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds reported 388 definitions for each operand. One warmup
pair preceded [eight measured pairs](pairs.csv), alternating the
order starting with after.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| before | 0.12 | 0.105 | 25,133,056 | 1,248,486,777 |
| after | 0.12 | 0.100 | 25,403,392 | 1,255,329,250 |

Median retired instructions rose 0.55% and peak RSS rose 264 KiB.
Wall time stayed flat. These costs were measured on chains already
accepted before the change.

## Package coverage

The [direct checks](additions.tsv) add 1 original files to the
[previous inventory](../2026_12_14_let_pattern_synonyms/current.txt).
The [combined list](current.txt) covers 2,106 of 9,424 files (22.35%)
across the 47 additional projects, including 1,229 of 3,071 in agda-unimath.
