# Exclude function parameters from instance field lookup

In Cubical Mini's bind law, the equation for the parameter of
`λ f → mx >>= pure ∘ f` already requires a function type. Assignment
waits on its codomain. Searching for Bind inside the lambda was
waiting for the parameter in turn, in case it supplied instance
fields. Annotating the parameter with an arrow removed the cycle.

For an ordinary variable, skip the field walk when a pending equality
in this context requires a Pi on the other side of the same flexible
application. Match the exact spine of bare variables in order. Exclude
guarded equations, rewriting, operand capture and nested fields.
The equation remains pending and must still be discharged. This
does not assign the parameter or prefer a candidate.

The regression checks both equation orders, including negative cases
for a different scope, head, argument, guard and rigid result.
Agda 2.8.0 and all four checker modes accept the original law.
[Package checks](../bench/history/2026_12_19_function_parameters/README.md)
also cover the dependent Alt and Foldable modules. The imported
display forms in Meta.Effect still need a separate check.
