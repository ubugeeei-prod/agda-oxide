# Record inversion at lifted unit

[Skipping a fieldless eta record](../../../decisions/1150_empty_eta_field.md)
lets all four evaluators check the unchanged
`Cubical/HITs/James/Stable.agda` at f92da774 with 34 definitions.
Run `ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT ROOT/Cubical/HITs/James/Stable.agda`
with the checkout as ROOT.

Agda 2.8.0 checked the original using the upstream package flags.
It also checked a scratch copy after prepending just
`{-# OPTIONS --double-check #-}` to the target. Passing
`--double-check` globally to all dependencies stops earlier in
`Cubical/Foundations/Prelude.agda` at 588:39 with `ShouldBePath`.
Agda checked the reduced controls and the specification using
`--safe --double-check --no-libraries`. Reference, cached, native
and projection modes agreed on all reduced checks.

## Combined replay

The [previous 751 modules](../2026_12_14_susp_product/README.md),
[Hilton–Milnor](../2026_12_14_lossy_path_pruning/README.md) and this
module passed in the same build. Checking 73 inputs separately with
the default limits confirms 753 distinct modules of 1,257 (59.90%).

## Equal-output control

In Wide.agda repeat the final three lines for suffixes 0 through 127,
changing both Use and test. The second proof permits both builds to
infer the same projection. Agda accepted the input with
`--safe --double-check --no-libraries`.

```agda
module Wide where
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
record Pair : Set where
  constructor pair
  field
    fst : Bool
    snd : ⊤
open Pair
module Paste (g : Pair → Bool) (p : ∀ b → g (pair b tt) ≡ b)
             (q : ∀ b u → g (pair b u) ≡ b) where
  image = g
module Use0 = Paste _ (λ b → refl) (λ b u → refl)
test0 : ∀ x → Use0.image x ≡ fst x
test0 x = refl
```

On Apple Silicon with the pinned compiler, pass Wide.agda 32 times to
each fresh process running
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds checked 261 definitions per operand. After one warmup pair,
[eight measured pairs](pairs.csv) alternated order starting with test625.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| test615 | 0.150 | 0.125 | 23,117,824 | 1,562,445,171.5 |
| test625 | 0.155 | 0.125 | 23,560,192 | 1,554,146,426.5 |

Median retired instructions fell 0.53%, peak RSS rose 432 KiB and
wall time rose 0.005 seconds. User time was unchanged. This is a
compatibility improvement.
