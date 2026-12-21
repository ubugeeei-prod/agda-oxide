# Wait for the function applied to an erased implicit argument

In `cong (λ f {x} → f x) p`, an expected hidden binder can
already specify that x is erased while the type of f is unknown.
Elaborating the application immediately assumes an unrestricted
argument. It rejects a valid use before p can determine the
function type.

Extend the [second binder check](3327_second_record_pattern.md)
to wait when a flexible first domain precedes an erased implicit
binder. Initial checking and replay use the same predicate.
A forced retry still checks the application against its actual
type. With an unrestricted function the erased variable remains
unusable.

Equality's Erased.Level-1 now gets past line 530. It still
exhausts the checking budget, so this adds no package success.

See the [control measurements](../bench/history/2026_12_21_erased_implicit_operand/README.md).
