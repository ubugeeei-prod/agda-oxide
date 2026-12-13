# Preserve dependencies during pattern refinement

The TypeTopology, agda-prelude and agda-unimath fixtures reach different
parts of elaboration. Keep the original library options and source files.
The following choices came from reducing their failures and comparing
accepted and rejected examples with Agda 2.8.0.

## Module parameters and delayed operands

Use the identity of a generalizable declaration to retain its local name
in a module telescope. A level introduced by the type of a variable is
fresh even if the telescope already mentions a level of that name. Agda
rejects the old test that supplied one fewer level argument.

Let later arguments constrain a lambda that applies its unknown input
to a hidden argument. Postpone a written overloaded pattern synonym
before expansion so that no callback has to survive the current check.
A split on a projection from a postponed instance can ask for the
receiver in its original scope. The pattern does not select an instance.
Test absent and ambiguous receivers independently.

## Local declarations

When a nested constructor needs a still unknown family of a record,
use the existing retry in the original clause scope. Check coverage,
termination, residual holes and the restriction on K on the resulting
clauses. Infer a nullary definition with its local where block in scope.
Recheck the inferred name for collisions inside that block. Neither
named nor anonymous where blocks belong on let bindings.

## Equality of fibers

A field equation can be oriented towards a projection of a relevant
eta record when the other side is already determined. Compare the field
type after earlier substitutions and check saturation, erasure and
occurrence through the types of free variables. A second field may
depend on the first. A direct or indirect cycle through the second
field is still rejected. A fresh meta can take the residual first
projection of a partially refined pair instead of a computed pair.

## Cubical squares

A line constructor used in a square family must be saturated with
rigid fields of the square and the fresh coordinate or its complement.
Require a common datatype and an inner carrier independent of that
coordinate. Check the four boundaries and termination of direct
eliminators. Tests change each face separately. A groupoid quotient
whose implicit parameter is still unknown inside the family remains
unsupported.

The [controlled comparison](../bench/history/2026_12_13_dependent_fibers/README.md)
records cost and remaining failures. These tests exercise the checker.
They do not prove soundness of the implementation.
