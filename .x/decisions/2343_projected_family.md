# Recover a blocked index exposed by projection

At line 50 of Cubical.Algebra.GradedRing.Instances.TrivialGradedRing,
projecting a field exposes a rigid application of a family G. The
expected type retains the call G ?k around an image blocked on ?k.
Clause inversion alone fails because the zero clause projects from a
module parameter. Agda 2.8.0 accepts both orientations of the reduced
example with lossy unification.

Allow the existing trial to match these two representations of a call
in either order. Require the same checked function with a clause tree,
an application on the rigid side and a blocked application of that same
function on the other. Exclude projection-like functions, rewriting,
operand capture and ordinary inference. Compare the spines and retain
the existing read-only image check after assignments. Failed and
postponed trials must roll back.

The [controls and comparison](../bench/history/2026_12_17_projected_family/README.md)
include the wrong index and an explicit argument. The unchanged root
now reaches a separate unsolved argument at 64:76 in the associativity
proof. It remains outside the coverage count.
