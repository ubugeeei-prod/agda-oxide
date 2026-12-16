# Check partial maps after the proof that determines their input

In `cong (λ f → f _ _) $ p`, the function supplied by `p` can take a
hidden argument before the two written arguments. Guessing two explicit
binders first changes the application and fails at `Equality.agda:1047`.
The same issue occurs with concrete operands at lines 1224 and 1464.

Recognize a named map applied to one lambda whose untyped binder heads an
application. For dependent application, check the producer first only when
its type and the consumer's explicit input are convertible occurrences of
the same unsolved metavariable. For ordinary application, wait while the
consumer's input remains unknown. A partial map checked against a function
result can then use the existing constrained operand mechanism for the
lambda. Its result type constrains the input before the body is checked.
Direct applications retain the existing test for a written hidden argument.
Peeling parentheses charges the existing evaluator budget.

The local proof checks reduction on reflexivity. Two executable controls
vary whether application is dependent. Each accepts inferred indices and
rejects an explicit successor that changes the endpoint. These exercise
checking order and leave the usual argument and conversion checks in place.

The full equality module next reports an unsolved argument in `cong-refl`
at line 1628. The checked prefix does not count towards package coverage.

[Verification and costs](../bench/history/2026_12_16_partial_map_inputs/README.md)
