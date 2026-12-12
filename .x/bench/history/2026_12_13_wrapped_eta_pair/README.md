# Inverting a projection in a postponed equation

Compare `6ce70052` with [decision 0912](../../../decisions/0912_wrapped_eta_pair.md)
on macOS arm64 with OxCaml 5.4.0+ox. Use the existing single-field
case to exercise the same postponed family search with equal output.
With safe mode, without K, and the builtin Nat and Equality imports,
repeat the last declaration under 100 distinct names.

```agda
record One : Set where
  constructor one
  field fst : Nat
open One
pick : (Nat → One) → Nat
pick f = fst (f 0)
infer : (F : Nat → One) → ((r : One) → F (fst r) ≡ r) → Nat
infer F law = pick F
test0 : Nat
test0 = infer _ (λ r → refl)
```

Agda 2.8.0 accepts the input with double checking. Each fresh
process runs `agx check --safe --jobs 1` on repeated copies of
its path. Both binaries report 105 definitions per input. Medians
use nine alternating pairs after one warmup pair with `/usr/bin/time -lp`.

| Copies | Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| ---: | --- | ---: | ---: | ---: | ---: |
| 14 | Before | 0.04 | 0.02 | 20643840 | 390019004 |
| 14 | Wrapped pair | 0.04 | 0.03 | 20627456 | 389906447 |
| 70 | Before | 0.18 | 0.12 | 20873216 | 1793891575 |
| 70 | Wrapped pair | 0.18 | 0.12 | 20873216 | 1793952162 |

User time rose by one timer increment on the shorter run.
At 70 copies both timings and peak RSS were unchanged.
