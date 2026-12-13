# Suspension of a product

[Planning the missing map before pattern clauses](../../../decisions/1147_map_before_clauses.md)
lets all four evaluators check the unchanged
`Cubical/HITs/Susp/SuspProduct.agda` at Cubical f92da774 with 92
definitions. Run `ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT ROOT/Cubical/HITs/Susp/SuspProduct.agda`
with the checkout as ROOT. Agda 2.8.0 also checked the original with
the upstream library flags.

The [previous 750 modules](../2026_12_14_smash_induction/checked.txt)
and this addition passed again in 71 separate checks, including
import-only entry points. That confirms 751 of 1,257 (59.75%).
Each invocation gets the default budget. In both builds, passing
several large entry points together can exhaust the shared budget.

## Equal-output control

In Wide.agda repeat the final two lines for suffixes 0 through 127.
Writing `m {x}` makes the hidden argument explicit while retaining the
unknown map and the nested pattern lambda. Agda 2.8.0 checked this file
with `--safe --double-check --no-libraries`.

```agda
module Wide where
open import Agda.Builtin.Bool
data Box : Set where
  box : Bool → Box
data P {Y : Set} (z : Y) : Set where
  mark : P z
m : {b : Bool} → P (box b)
m = mark
data Tag {X Y : Set} (f : X → Y) : Set where
  tag : Tag f
combine : ∀ {X Y} (f : X → Y) → X → Y → ((x : X) → P (f x)) → Tag f
combine f x y p = tag
pass : {T : Set} → T → T
pass x = x
test0 : Tag {Box} {Box} (λ x → x)
test0 = combine _ (box true) (box true) (pass λ { (box x) → m {x} })
```

On Apple Silicon with the pinned compiler, pass Wide.agda 20 times to
each fresh process running
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds checked 265 definitions per operand. After one warmup
pair, [eight measured pairs](pairs.csv) alternated build order starting
with test615.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| test609 | 0.15 | 0.12 | 25,108,480 | 1,168,223,567 |
| test615 | 0.14 | 0.11 | 24,330,240 | 1,119,775,750.5 |

Median retired instructions fell 4.15% on this repeated example.
The one-tick differences in user and wall time do not establish a
speedup for whole library checks.
