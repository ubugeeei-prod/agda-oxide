# Record open selection control

On macOS arm64 with OxCaml 5.4.0+ox compare Dune CLI builds from
f49c83dc (before) and 119d5b5d (after). Under fatal warnings, a top-level
rename exercises the shared name selection check and each record opens a
field with an explicit list. Both builds check 504 definitions with
identical output. The new renaming inside a record changes acceptance and
is checked separately in decision 2165.

Use the first five lines once. Repeat the final three lines with suffixes
0 through 99. Agda 2.8.0 accepted the generated module with `--double-check`.

```agda
{-# OPTIONS --safe -Werror #-}
module cost_selection where
open import Agda.Builtin.Bool using (Bool) renaming (true to yes)
record R : Set where
  field left right : Bool
record S0 : Set where
  field r : R
  open R r public using (left; right)
```

Run three ABBA blocks with a fresh process per sample.

```text
/usr/bin/time -lp <build> check --jobs 1 --diagnostics compact --eval-mode reference --include .tools/bi .tools/bi/cost_selection.agda
```

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.01 | 0.01 |
| Maximum RSS, bytes | 14,434,304 | 14,417,920 |
| Retired instructions | 78,659,144.5 | 78,757,190.5 |

Retired instructions rose by about 0.12% and process RSS fell by 16 KiB.
Both shifts fit within the observed spread. Wall time is at the timer
resolution. See the [raw samples](samples.tsv).
