# Arguments between generated projections

Use Cubical f92da774 lines 1–270 of `Cubical/Reflection/RecordEquiv.agda`,
rename the module to `ObserveProjection` and append this field clause
inside Example. Agda 2.8.0 accepted it with the library flags.

```agda
    record Projected : Type where
      field result : ℕ
    witness : Projected
    unquoteDef witness = R.defineFun witness
      (R.clause [] (varg (R.proj (quote Projected.result)) ∷ [])
        (R.con (quote zero) []) ∷ [])
    test-result : Projected.result witness ≡ 0
    test-result = refl
```

Compare c86edecf with [the generated pattern change](../../../decisions/0915_projected_arguments.md)
using the development profile on Darwin arm64. Every new process ran
`agx check --include <root> <root>/ObserveProjection.agda` and checked
the same 51 definitions. Use one warm-up pair and nine alternating
[pairs](checks.csv) with `/usr/bin/time -lp`.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.51 | 0.51 |
| User seconds | 0.49 | 0.48 |
| Peak RSS bytes | 82,214,912 | 82,362,368 |
| Retired instructions | 4,555,283,758 | 4,556,776,246 |

Instructions rose by 0.03% and peak RSS by 144 KiB. User time moved
by one timer tick. The original module changed verdict, so this
comparison exercises the shared projection-only case.
