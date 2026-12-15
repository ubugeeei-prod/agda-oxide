# Common instance index controls

OxCaml 5.4.0+ox, macOS arm64. Dune CLI builds 234386f4 and 19ebc959
checked the same inputs in three ABBA blocks each, one fresh process per
sample with default limits.

```text
/usr/bin/time -lp <build> check --jobs 1 --diagnostics compact --eval-mode reference --include .tools/adj .tools/adj/<module>.agda
```

## Successful direct selection

In `cost_indexed.agda`, repeat only the last two lines with decimal
suffixes 0 through 199. Both builds checked all 205 definitions with
identical output. Agda 2.8.0 also accepted this input with `--double-check`.

```agda
{-# OPTIONS --safe #-}
module cost_indexed where
open import Agda.Builtin.Bool using (Bool; true; false)
Fn : Bool → Set → Set
Fn true X = X → X
Fn false X = X

record C (b : Bool) (F X : Set) : Set where
  field _#_ : F → Fn b X
open C ⦃ ... ⦄ using (_#_)
call0 : {F X : Set} → ⦃ C true F X ⦄ → F → X → X
call0 f x = f # x
```

## Failed selection with conflicting indices

Rename the module to `adjmixedwrong` and replace the numbered definitions
with these two lines. This reaches candidate comparison without finding
a common index. All samples rejected at 12:16 with identical compact
diagnostics. Agda also rejects, reporting no matching candidate.

```agda
test : {F X Y : Set} → ⦃ C true F X ⦄ → ⦃ C false F Y ⦄ → F → F → F
test f x = f # x
```

| Median | Build | Wall s | User s | Maximum RSS, bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| [Success](samples.tsv) | Before | 0.01 | 0.00 | 20,922,368 | 103,574,615.5 |
| Success | After | 0.01 | 0.01 | 20,955,136 | 103,419,920.5 |
| [Rejection](negative.tsv) | Before | 0.00 | 0.00 | 11,059,200 | 46,135,075.5 |
| Rejection | After | 0.00 | 0.00 | 11,091,968 | 46,095,035.5 |

Process RSS rose 32 KiB in both controls. The success user-time median
rose by one timer tick. These very short runs do not support a speed
claim. Successful disambiguation changes acceptance and is tested
separately.
