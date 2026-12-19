# Normalized context domains

All [137 Agda Prelude modules](replay.tsv) previously passing at
the cumulative checkpoint passed in four release modes after
[the context change](../../../decisions/2695_normalized_context_domains.md).
Each mode used the manifest source root, one worker, compact diagnostics,
default budgets and batches of up to 32 files. The metaprogram,
elaboration and instance suites passed.

[Two ABBA rounds](controls.tsv) ran this small context query in
fresh reference processes. A used `ec936777b` and B included the
context change. All eight checks reported four definitions and
0.01 seconds wall time at timer resolution. Peak RSS moved from
21,446,656 to 21,413,888 bytes. This control cannot resolve small
timing differences. No coverage count changed.

```agda
module CountPrefix where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection
Alias : Set
Alias = Nat
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (withNormalisation true getContext) λ where
    (_ ∷ []) → unify h (lit (nat 1))
    _ → typeError (strErr "wrong head" ∷ [])
sample : Alias → Nat
sample n = inspect
```
