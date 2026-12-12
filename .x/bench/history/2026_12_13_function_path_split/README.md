# Splitting an argument of a function path

Compare 705635e7 with the [split change](../../../decisions/0980_function_path_split.md)
using OxCaml 5.4.0+ox development builds on Darwin arm64. Copy Cubical
v0.9 HITs.Interval.Base to `Eta.agda`, name the module `Eta`, add the
library flags as OPTIONS and replace the clauses of `intervalEta`.

```agda
intervalEta f = λ i x → aux x i
  where
  aux : (x : Interval) → elim _ (f zero) (f one) (λ i → f (seg i)) x ≡ f x
  aux zero = refl
  aux one = refl
  aux (seg j) i = f (seg j)
```

Time fresh processes with `/usr/bin/time -lp agx check --include <cubical>
--include <dir> <dir>/Eta.agda`. Both builds returned identical output
for 11 definitions. Discard a warm-up pair and alternate order across
[seven pairs](checks.csv). Agda checks ran concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.02 | 0.02 |
| User seconds | 0.02 | 0.02 |
| Peak RSS bytes | 20,594,688 | 20,627,456 |
| Retired instructions | 215,747,988 | 215,758,414 |

Median peak RSS rose by 32 KiB. Instructions differed by less than
0.01%. The clock resolution limits comparisons of these short checks.
