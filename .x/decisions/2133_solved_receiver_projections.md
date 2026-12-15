# 2148. Read a projected field together with its solved receiver

Rechecking the generalized type of `InjectivityDep` in Agda Core's
`Rules.Unification` exposed a projection on an instance constructor.
Replacing the solved receiver alone left a constructor whose erased
parameters could no longer be inferred in isolation. The kernel still
needs to check the sort of the whole result.

When replacing solved metavariables during generalization, evaluate and
quote the whole projection if its receiver is a solved metavariable
applied to zero or more arguments. Use the caller's quotation policy.
Charge one step for each application in the tail-recursive receiver
scan and one for projected readback. Evaluation and quotation keep
their own budgets. Unsolved receivers keep their ordinary projection
and the kernel still checks the result.

A negative control also exposed an independent error. Given a written
generalizable variable `n` and an operand `x : T n`, checking a telescope
let `y : T z` with value `x` could silently specialize `n` to the data
constructor `z`. Reject such solutions for written variables in both
function and constructor signatures. Preserve record eta expansion and
the existing distinction between constructor fields and parameters.

Agda 2.8.0 with `--no-libraries --double-check` and Ag2O accept a
projected instance method in a telescope let, a use of the resulting
constructor and a nested method call. Both reject a missing instance,
two disagreeing instances, a wrong operand, an unknown hidden argument,
a specialized result index and the invalid typed let. A separate
higher-order class parameter still has a known discrepancy. Ag2O
infers `λ i → T i n` from an operand where Agda needs an explicit
family. This predates the change.

[Original roots and equivalent control](../bench/history/2026_12_16_solved_receiver_projections/README.md)
