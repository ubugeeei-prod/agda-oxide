# Checking universes of relation paths

Compare `c86edecf` and [decision 0918](../../../decisions/0918_relation_path_levels.md)
on macOS arm64 with OxCaml 5.4.0+ox. With safe Cubical mode and
imports of Agda.Primitive, Agda.Primitive.Cubical and
Agda.Builtin.Cubical.Path, use 64 distinct names for this declaration.
The body supplies enough information for both builds to solve the
hidden level.

```agda
test : {a b : Level} {A : Set a} (R : A → A → Set b) →
       PathP (λ i → A → A → Set _) R R
test R i x y = R x y
```

Agda 2.8.0 accepts the input with double checking. Each fresh process
runs `agx check --safe --jobs 1` with 25 copies of the same path.
Both report 64 definitions per input. Medians use nine alternating
pairs after one warmup pair with `/usr/bin/time -lp`.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.09 | 0.07 | 20971520 | 948695988 |
| Restricted level | 0.09 | 0.06 | 21446656 | 919506605 |

Wall time was unchanged. Median peak RSS grew by 464 KiB and user
time fell by one timer increment. The standalone aliases change
the result and are covered by the source tests.
