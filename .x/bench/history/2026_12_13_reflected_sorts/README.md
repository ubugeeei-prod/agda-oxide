# Reflected type control

Compare `815ec7a6` with [reflected sorts](../../../decisions/0913_reflected_sorts.md)
on macOS arm64. Use lines 1–270 of Cubical f92da774
`Cubical/Reflection/RecordEquiv.agda`, rename the module to
`ObserveReflection` and append the following inside Example.

```agda
    probe : ℕ
    probe = unquote λ h → R.bindTC (R.inferType (R.def (quote ΣFormat) [])) λ t →
      R.bindTC (R.normalise t) λ _ → R.unify h (R.con (quote zero) [])
```

Each fresh `agx check --include <root> <root>/ObserveReflection.agda`
checked exactly 46 definitions. Agda 2.8.0 accepted this control.
After one warm-up pair, alternate launch order in nine [pairs](checks.csv).
Median wall time stayed at 0.50 s, CPU user time at 0.49 s and maximum
resident size at 82,296,832 bytes. Median retired instructions moved
from 4,579,040,269 to 4,578,988,077. This measures the whole import
path with a shared successful reflection. The original Example0
declaration has different outcomes and is excluded from timing.
