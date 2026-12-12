# Infer a binary family from the function producing its values

At `f81a0c6a`, the standard library failed in
`Data.Rational.Properties:965` when checking `f ∘₂ g`.
Comparing the [polymorphic operand](0130_rigid_hidden_relation_arguments.md)
first fixed the shared family `B x y` to `x ≡ y`. The supplied proof
actually relates expressions computed from both inputs.

When a named consumer takes `{x} → {y} → B x y → …` and the final
named producer returns `B x y` after two explicit inputs, check the
producer first. Require the same unsolved family applied to both fresh
variables in order. Both operands still go through normal checking.
Build the application in source order and check its dependent result.

Agda 2.8.0 with `--double-check` and agx accept the reduced composition
and its computation by reflexivity. Both reject a producer returning
a natural number in place of equality and an incorrect result index.
The [timing control](../bench/history/2026_12_12_binary_composition/README.md)
records the cost on a previously accepted module.

With the default budget agx now checks `Data.Rational.Properties`
(2,230 definitions), `Data.Rational`, `Data.Rational.Instances` and
`Data.Rational.Tactic.RingSolver`. The check of `Data.Rational.Solver`
still exhausts its 100 million steps.
