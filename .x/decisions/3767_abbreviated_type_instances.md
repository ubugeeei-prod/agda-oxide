# Resolve pending instances before comparing abbreviated types

`GradedRing.DirectSumFun` of Cubical f92da774 compares two applications of
`RingEquiv` while the instance of a literal `0` in one of them is pending.
The arguments cannot agree, so the comparison opened both rings and used
the whole budget of 100 million steps. A tally of the declined lambdas
inside it named the unsolved instance 586,322 times.

[Decision 2355](2355_endpoint_instances.md) already tries the pending
instances before two path endpoints with the same function head are opened.
Do the same when the inferred and the expected type are calls of the same
function. Look at the inferred type before it is reduced: the caller has
already turned `RingEquiv` into a Σ type.

Restrict this to functions with one clause and no match. Applying it to
every function broke `Homotopy.EilenbergMacLane.GroupStructure`: resolving
the numeral in `isOfHLevel (4 + n)` lets that type compute, and an argument
at 306:36 could then no longer be inferred. An abbreviation unfolds the same
way before and after.

DirectSumFun now takes about 25 seconds with 13 other checks running. PolynomialsFun, UnivariatePolyFun and
UnivariateFun.Base pass as well. `CommAlgebra.Univalence` no longer fails to
type 42:25 when checked as the root and exhausts its budget at 45:56. Files
that import it still report the old errors.

The small test needs more than 12,000 steps without this change. All 1,066
recorded Cubical files still pass. Five of them timed out while two copies
of the run shared one machine; alone they pass in the same time as before.

## Endpoints of an equality datatype

The rule for path endpoints had no counterpart for an inductive equality.
`DedekindReals/Extension` of TypeTopology compares two equations at 789:7. Their
endpoints contain `ι q`, and its instance was still pending on one side. The two sides
only differed in that instance and two levels, but the difference sat inside the proof
that a real is located. One billion steps were not enough.

Try the pending instances first when both types are the same equality datatype and one
pair of endpoints is either two calls of the same function or a call against a record
that is already built. An equality datatype has one constructor and one or two indices.
The rule reads the outer spines only and needs lossy inference, like the others.

`DedekindReals/Extension` then checks in 20 seconds, and `DedekindReals/Functions`
with it. In the small test the rule lowers the cost from more than 48,000 steps to
less than 12,000.
