# Infer endpoints before checking a record witness

In [CategorySolver.Solver](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Tactics/CategorySolver/Solver.agda#L43),
`FreeCatFunctor≡ _ _ _` receives a record of pointwise proofs.
Both maps agree on the observations in the first field. Inferring the
missing maps from that field can assign the same map to both holes
before the expected path supplies two different endpoints.

Reuse [the application planner](../../agda-oxide/semantics/elab/expressions/heads.ml)
that checks a missing map before a clause lambda. When an application
starts with an explicit hole, inspect its final operand on the same
bounded pass. In Cubical mode a final explicit record whose first
field is a lambda over a single untyped explicit variable can use the
expected path. Force the expected type with `Session.path_type` so
the equality abbreviation can expose the builtin PathP. Charge for
each parenthesis traversed. Earlier explicit operands can be written
or inferred.

Only the checking order changes. The first field, remaining fields and
result all pass through the existing checks. A missing proof, an
incompatible observation or a reversed path still fails. Keep the
ordinary order for scalar fields. The rule does not cover arbitrary
record arguments or provide restricted reflection reduction.

[Regression cases](../../agda-oxide/semantics/elab/expressions/heads_test.ml) · [Cubical results and measurements](../bench/history/2026_12_14_path_witness/README.md)
