# Postfix field inference under a module telescope

Compare `0f4954c2` and the change in
[decision 0834](../../../decisions/0834_postfix_record_parameters.md)
on macOS arm64 with OxCaml 5.4.0+ox. Use the safe record from
`heads_test.ml` with the builtin natural numbers and equality.
Repeat the following definition under 96 distinct names.

```agda
read : ∀ r → r .value ≡ zero → R Nat
read r _ = r
```

Agda 2.8.0 accepts this file with double checking. Both builds check
100 definitions per input. Each fresh process runs `agx check --safe
--jobs 1` on 20 copies of the same path. Record medians from
`/usr/bin/time -lp` across nine alternating pairs after one warmup pair.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.09 | 0.07 | 21790720 | 853699196 |
| Shared slots | 0.08 | 0.06 | 21135360 | 742473656 |

The explicit result type lets the baseline recover the module
arguments. Reusing their slots avoids this work. The wall time
difference is one timer tick.

In separate checks of the unchanged Cubical roots under
`Cubical.Categories`, both builds reject `Constructions.Elements`,
`Constructions.Slice`, `Constructions.Slice.Base`,
`Constructions.Slice.Functor`, `Constructions.TwistedArrow` and
`Presheaf.Morphism`. Each moved from Slice.Base 100:36 to 157:54.
