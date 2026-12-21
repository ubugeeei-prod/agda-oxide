# Infer dependent functions before applying them to erased inputs

An inverse map can take the form `λ f (@0 y p) → f [ y ] [ p ]`.
The second record's type depends on the field of the first. Inferring
a function telescope from those constructed arguments before the
surrounding application supplies its type leaves equations blocked
on the two record projections.

For a lambda with a plain input followed by an erased binder, wait
when its body applies that input and the expected input type is still
flexible. Reuse normal replay to check the arguments, quantities and
dependent result. No equation or unresolved goal is discarded.

The reduced inverse passes Agda 2.8 for both an explicit and an
inferred equality proof. Both checkers reject the endpoint used as a
proof and a missing body. The pinned `Erased/Level-1` previously failed
at 3042:104 and now checks 2,118 definitions in reference mode.

See the [control measurements](../bench/history/2026_12_21_erased_dependent_function_input/README.md).
