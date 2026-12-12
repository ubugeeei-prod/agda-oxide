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

## Intersect repeated occurrences of one unknown

After the first change, `Algebra.Properties.Lattice` still needed to
solve equations of the form `?f x y = ?f x z`. Once ordinary retries
have stalled, intersect the two equal-length argument lists, retaining
positions with the same variable. Require both lists to consist of
distinct bare variables. Exclude kept and frozen metavariables and reuse
the existing scope preservation guard and retry path. Intersection leaves
a fresh unknown. A separate constraint must still determine it.

In the new `unify.agda` case the diagonal equation determines the
remaining function, and its result agrees by reflexivity with an explicit
first projection. Agda and agx both reject the underconstrained case
and an attempt to use a discarded variable. Agda also solves a variant
with a repeated variable on one side that agx conservatively postpones.
The model and tests cover only the linear intersection rule.

Agda 2.8.0 checked the proof file with `--safe --double-check` and agx
checked 842 definitions. The pinned Lattice root now passes with 87
definitions. Its importer DistributiveLattice next reports a fixity
conflict at 40:37.
