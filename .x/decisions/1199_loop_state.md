# Reuse the test at a natural loop header

When the result is a single split, its zero arm returns an operand
without instructions and its successor returns a repeat, the test
already determines whether the loop continues. Share that bit with
the fuel guard. Only a selected successor can add a failure, while
an invalid input or setup error survives either arm. Mask the result
with the negated repeat bit so the existing exit still returns −2
on exhaustion and −1 on failure. Keep general selection for nested
splits and computed zero arms. Keep the four-block Cranelift contract.

The portable evaluator stores the next tuple in disjoint slots.
Copy up to three fields directly for the unary, accumulator and
primitive loops. Larger tuples still use the general array copy.
A four-field rotation test checks simultaneous updates and an
overflow in an unselected step on both evaluators.

[The Agda law](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) `single-split-preserves`
shows equality of the two abstract loop observations for every
budget, including a failed final step. The correspondence to the
machine masks remains a separate obligation.
[Measurements](../bench/history/2026_12_14_loop_state/README.md)
cover both recursive source forms and the linked primitive loop.
Whether wider tuples benefit from direct copying is open.
