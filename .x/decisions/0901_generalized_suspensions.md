# Capture generalized arguments in suspension helpers

At `5cc2da89`, `Effect.Monad.Partiality` line 649 compared a frozen
metavariable for `A` with the signature's actual type parameter. The
helper implementing `♯` was lifted before generalization. Its reference
only mentioned the existing context. Abstracting the signature left
the original metavariable inside the helper.

Share the signature's telescope construction with the lifted helper.
When checking a suspension in a generalizing signature, settle aliases
and put open generalized variables between the section parameters and
the local binders. Abstract both helper types and the forced body over
those variables. The new arguments at the call site can still be solved
or abstracted by the surrounding signature. The helpers remain fresh
copatterns in the same mutual block. Guardedness checks are unchanged.

Agda 2.8.0 in safe mode and agx agree on a universe-polymorphic example
and a nested module with two local arguments. They reject swapping the
arguments, identifying a fresh suspension with the original and
equating an abstract function's result with its input.

The pinned standard library now checks `Effect.Monad.Partiality` (466
definitions) and `Effect.Monad.Partiality.Instances` (one definition).
`Effect.Monad.Partiality.All` reaches a without-K index sort check at
line 129. The [stress workload](../bench/history/2026_12_13_generalized_suspensions/README.md)
records the extra cost of closing generalized suspensions.
