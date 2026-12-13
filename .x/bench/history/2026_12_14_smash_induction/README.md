# Smash product induction

Ag2O checked [750 distinct modules](checked.txt) of 1,257 (59.67%)
at Cubical f92da774. The replay used the default limits and 70 inputs
covering 775 direct checks and imports before deduplication. To check
an individual entry, run
`ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/PATH`
with the checkout as ROOT and a line from the list as PATH.

[Checking path fields in both natural number cases](../../../decisions/1146_induction_path_fields.md)
adds two modules to [the previous 748](../2026_12_14_smash_product/README.md).
`Cubical/HITs/SmashProduct/Induction.agda` contributes 26 definitions.
`Cubical/HITs/SmashProduct.agda` publicly imports Base and Induction.
Both passed individually in reference, cached, native and projection
modes. Agda 2.8.0 also accepted the library entry point with its imports.

## Equal-output control

Use the pinned compiler on Apple Silicon. In Wide.agda repeat the
last five lines below for indices 0 through 127, changing the suffix
on loop and step. Agda accepted the file with `--safe --double-check`.
Pass Wide.agda eight times to each invocation of
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds checked 649 definitions per operand.

```agda
{-# OPTIONS --safe --cubical #-}
module Wide where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
record R : Set where
  field
    fst : Nat
    snd : fst ≡ fst
open R

data Empty : Set where
D : Nat → Set
D zero = Empty
D (suc n) = Nat
record S (n : Nat) : Set where
  field run : D n → Nat
open S

loop0 : (n : Nat) (r : R) → r ≡ r
fst (loop0 n r i) = fst r
snd (loop0 n r i) j = snd r j
step0 : (n : Nat) (s : S n) → s ≡ s
run (step0 (suc n) s i) x = run s x
```

After one warmup pair, alternate build order over [eight pairs](pairs.csv)
starting with test609. The medians show a small increase in instructions
(0.097%). The timing difference is too small to infer a speedup.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| test608 (d2092f9c) | 0.145 | 0.12 | 26,279,936 | 1,014,356,936 |
| test609 (path fields) | 0.135 | 0.12 | 26,370,048 | 1,015,344,794 |
