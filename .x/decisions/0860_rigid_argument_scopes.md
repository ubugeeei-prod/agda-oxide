# Restrict argument scopes under a rigid variable

In `Algebra.Module.Structures.Biased` at standard library revision
`2a5a0dec0`, line 54 applies a congruence theorem before the associativity
proof that determines its hidden argument. In a reduced equation
`?g f x = f x (?z f x y)`, the right side cannot keep `y`. The local
function variable `f` is neutral, so its argument survives reduction.

Extend the existing rigid scope restriction to applications of variables
that are in scope on the left. Stop at projections and heads outside
the allowed scope. The nested metavariable still needs a linear variable
spine. Reuse narrowing, scope preservation, assignment and the ordinary
retry of the original equation. A later argument must still fix the result.

Agda 2.8.0 and agx check `RigidOperation` in `unify.agda` by reflexivity.
The baseline at `938314be` left the hidden argument open. Both checkers
reject the reduced example when the associativity premise and its proof
are omitted. Core tests exercise scope escape and projection boundaries.
Agda checked the full safe proof file with `--double-check`, and agx
checked 840 definitions. Agx now accepts the pinned Biased file and
its importer `Algebra.Module`, with 329 and zero definitions respectively.

[Paired scope checks](../bench/history/2026_12_12_rigid_argument_scopes/README.md)
