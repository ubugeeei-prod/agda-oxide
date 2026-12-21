# Wait for erased parameters of a reconstructed pair

A hidden map such as `λ (x , y) → x , y` may reconstruct a
dependent pair whose parameters are erased locals. With a flexible
codomain the checker creates fresh constructor arguments at runtime.
The expected result of the outer application already determines those
parameters, so the extra runtime obligations can reject a valid map.

Wait on a flexible codomain when checking an application under an
untyped record pattern at runtime in an erasure context. Only do so
when an erased binder is in scope. Charge each binder visited. The
normal constructor checker still checks written arguments at their
declared quantities.

Agda 2.8 and the regression agree on the inferred pair, an invalid
explicit erased type parameter and an unsolved field. The previous
checker rejected the inferred pair. Equality's `Equivalence/Erased`
moves from 287:17 to another unsolved argument at 343:3.

See the [control measurements](../bench/history/2026_12_21_erased_pair_result/README.md).
