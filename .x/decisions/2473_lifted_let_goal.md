# Reflecting captured let annotations

A local definition without written parameters still receives the
surrounding context when lifted. Skip exactly those binders to recover
the fixed head of its annotation. Limit this to the direct clause body
with matching context and a matching hole. A convertible target is only
enough for the original hole in the same run.

The projection test agrees with Agda 2.8.0 about the annotated head
and rejects the reduced equality name. A request for its arguments
remains unsupported. Numeric.Nat.DivMod now checks all 29 definitions,
including the local inequality in divmodAux.

See the [control measurements](../bench/history/2026_12_18_lifted_let_goal/README.md).
