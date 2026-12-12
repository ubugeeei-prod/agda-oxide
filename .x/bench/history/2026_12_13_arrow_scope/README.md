# Arrow scope on sized colists

Compare dd2f1e00 and the [arrow scope correction](../../../decisions/0972_arrow_scope.md)
on Darwin arm64 with OxCaml 5.4.0+ox development builds. For equal
work, copy standard library v2.4 Codata.Sized.Colist.Properties to
`lifted.agda` and rename the module to `lifted`. Before line 116 add

```agda
delayalg : (A → Maybe (A × B)) → A → Thunk (Colist B) ∞
delayalg alg a .force = unfold alg a
```

Use `b ∷ delayalg alg a′` in the signature of `unfold-just`. Both
versions checked the same 121 definitions with identical output.
The unchanged source stopped on line 124 in the earlier build.

Time fresh processes using `/usr/bin/time -lp agx check --include <src>
--include <dir> <dir>/lifted.agda`. Discard a warm-up pair, then
alternate order over [seven pairs](checks.csv). Other checks ran
concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 1.05 | 1.05 |
| User seconds | 1.00 | 1.00 |
| Peak RSS bytes | 187,432,960 | 186,908,672 |
| Retired instructions | 9,211,950,317 | 9,207,226,576 |

Median instructions fell 0.051% and peak RSS fell 512 KiB. Wall
time was unchanged at this resolution.
