# Constructor mode replay control

Two Dune builds of the CLI with OxCaml 5.4.0+ox on macOS arm64 checked
an actual imported non-eta mark before and after moving its storage
into the module view. Baseline 4d08f53a and candidate 0339ea43 use
the same production sources outside that change. Each checked all 320
definitions with identical output. Agda 2.8.0 accepted both files with
`--double-check`.

Use the following `owner.agda` and `cost_marks.agda` inputs. Repeat
the final two lines of the second file with suffixes 0 through 159.

```agda
{-# OPTIONS --safe --without-K --exact-split -Werror #-}
module owner where
record R : Set₁ where
  no-eta-equality
  constructor mk
  field value : Set
{-# INLINE mk #-}
```

```agda
{-# OPTIONS --safe --without-K #-}
module cost_marks where
open import owner using (R; mk)
f0 : Set → R
f0 x = mk x
```

Run three ABBA blocks with a fresh process per sample.

```text
/usr/bin/time -lp <build> check --jobs 1 --diagnostics compact --eval-mode reference --include .tools/eq .tools/eq/cost_marks.agda
```

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.01 | 0.01 |
| Maximum RSS, bytes | 14,417,920 | 14,426,112 |
| Retired instructions | 64,720,088 | 64,280,212 |

Median RSS rose by 8 KiB. The shift in retired instructions is smaller
than the run-to-run variation. The [samples](samples.tsv) support no
timing claim.
