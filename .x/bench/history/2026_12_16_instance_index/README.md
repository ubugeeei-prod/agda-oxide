# Indexed instance search control

The two OxCaml 5.4.0+ox builds (894833ca and a8e726f0) share an existing
application where an instance directly controls the next binder. The new
case in decision 2163 instead uses an index supplied by an instance and
changes the outcome. The control is identical on both builds.

Use this file, appending the final two lines for suffixes 0 to 299.
Pinned Agda 2.8.0 accepted the generated module with `--double-check`.

```agda
{-# OPTIONS --safe #-}
module cost_index where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
Family : Bool → Set
Family true = Nat → Nat
Family false = Nat

use : ⦃ b : Bool ⦄ → Family b
use ⦃ true ⦄ x = x
use ⦃ false ⦄ = zero

instance
  witness : Bool
  witness = true
call0 : Nat
call0 = use zero
```

Each process on macOS arm64 checked the same 303 definitions with
identical output. The [raw samples](samples.tsv) contain three ABBA blocks.

```text
/usr/bin/time -lp <build> check --jobs 1 --diagnostics compact --eval-mode reference --include .tools/mp .tools/mp/cost_index.agda
```

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.01 | 0.01 |
| Maximum RSS, bytes | 18,366,464 | 18,464,768 |
| Retired instructions | 77,253,579.5 | 77,406,583 |

The control shows about 0.2% more retired instructions and 96 KiB
higher process RSS. The timer has insufficient resolution for a timing
claim.
