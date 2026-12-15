# Arrow relevance controls

OxCaml 5.4.0+ox on macOS arm64, CLI built with Dune from e70e455d
(before) and baaeff68 (after). A single input uses the existing dotted
syntax so both builds elaborate the same 300 definitions. Both checked
successfully in all 12 samples with identical output. New syntax changes
the result and is tested separately in decision 2161.

The file `cost_relevance.agda` starts with the first three lines below.
Repeat the last two lines with decimal suffixes 0 through 299.

```agda
{-# OPTIONS --safe #-}
module cost_relevance where
open import Agda.Builtin.Nat using (Nat; zero)
f0 : .Nat → .(x : Nat) → Nat
f0 _ _ = zero
```

Run three ABBA blocks, launching a fresh process each time.

```text
/usr/bin/time -lp <build> check --jobs 1 --diagnostics compact --eval-mode reference --include .tools/ir .tools/ir/cost_relevance.agda
```

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.01 | 0.01 |
| Maximum RSS, bytes | 18,137,088 | 18,202,624 |
| Retired instructions | 78,946,069 | 78,892,888.5 |

The timer cannot distinguish these runs. Median peak RSS increased by
65,536 bytes. Retired instructions varied by more than the median change.
These data support no speed claim. See [raw samples](samples.tsv).
