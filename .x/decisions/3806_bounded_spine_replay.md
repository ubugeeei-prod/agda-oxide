# Keep a single allowance across an optional comparison

When comparing two calls to a record builder, the cost of comparing
their inputs can exceed the cost of comparing the results. In a
diagnostic run of Diagram.End.Parameterized, repeated inspections
of pairs reached the local stop during conversion. A shorter
inspection must not turn an unfinished read into an answer.

Extend the [walk model](../../agda-oxide/semantics/core/unify/unify_spines.agda)
with an allowance that passes from a condition to the selected
branch. A mode query or an exhausted allowance requires retry.
A finished observation agrees with the original inspection. By
the existing independence lemma, a positive observation also
agrees with solving and preserves the state. A negative observation
cannot refute equality of the results of a non-injective function.

Agda 2.8.0-3d04bac checked the model with `--safe --double-check`.
Ag2O at `9c9221510` checked 142 definitions in reference mode.
The model charges a unit per node. It proves no bound on the runtime
cost of forcing one operand. Which call shapes benefit from a
shorter inspection?
