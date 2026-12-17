# Check the inferred path carrier before entering the motive

In Cubical.HITs.Bouquet.FundamentalGroupProof the path argument of
`subst (λ z → code z → base ≡ z) (loop a) looping` fixes the parameter
of the bouquet through `a : A`. Its inferred universe still has a pending
type check. Entering the lambda too early lets that universe depend on a
fresh level applied to the constructor `base`. This leaves the level
unsolved even though the type of A determines it.

In the existing independent path argument branch, settle type obligations
after checking the path when the motive returns a type. This lets ordinary
type checking propagate the universe before introducing z. Keep application
in source order and leave declaration finalization to its existing callers.
No extra default levels or rules about the names of primitives are needed.

Agda 2.8.0 and all four evaluation modes agree on 25 reductions and reject
the changed carrier `base {A = A → A}`. A version importing Cubical's
`subst-filler` also checks in reference mode. These are executable
regressions. The full imported proof has further declarations to verify.
See the [budget boundary and process samples](../bench/history/2026_12_17_path_carriers/README.md).
