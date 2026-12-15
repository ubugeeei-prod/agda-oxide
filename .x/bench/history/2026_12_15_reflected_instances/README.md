# Ordinary reflected declarations

[Decision 1903](../../../decisions/1903_reflected_instances.md)

Compare the dev build of 64dd4cdd9 (fixed) with instance registration
(rfinal) on an unchanged visible declaration path. Generate 180 declarations
with distinct names in Control.agda. Import Nat, List and Reflection, define
`iArg = arg (arg-info visible (modality relevant quantity-ω))` with type
`{A : Set} → A → Arg A`, then repeat this line with N from 1 through 180.

```agda
unquoteDecl genN = bindTC (quoteTC Nat) λ t → bindTC (declareDef (iArg genN) t) λ _ → defineFun genN (clause [] [] (lit (nat 7)) ∷ [])
```

[Eight alternating pairs](samples.csv) of `ag2o check --jobs 1
--diagnostics compact Control.agda` all checked 181 definitions with
identical output. Shared Darwin arm64 host, /usr/bin/time -lp.
Mean wall time was 32.5 → 58.75 ms, including the first candidate launch
at 180 ms. Five candidate launches were slower. Median user time was
20 ms on both, mean RSS rose 0.07% and retired instructions fell 0.33%.
These short processes do not resolve a throughput difference.
