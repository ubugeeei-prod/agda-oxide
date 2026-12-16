# 2208. Retry partial pairs at their face

A failed comparison of two functions can leave a postponed equation
for a pair field at an arbitrary proof. When the proof witnesses a
Cubical face, the equation is only justified on that face. In Mini's
unglue-is-equiv this happened before the delayed path lambda was checked.

For Cubical Pi comparisons, roll back the failed attempt, including its
assignments and queue. Keep the work charged. The typed retry compares
the binders and recovers parameters before the last argument of a
postulated type family. An unsuccessful parameter comparison rolls back
before the ordinary typed spine check. On a partial element, retain
an unresolved record field equation only after substituting the face.
The declaration must still solve every delayed equation.

For homogeneous composition over a local carrier, add the join of two
interval variables in either order. Require the same variables and
carrier. The prefix and base comparisons remain mandatory. This case
has at most two maps. Arbitrary joins still use the general fallback.

[Measurements and counterexamples](../bench/history/2026_12_16_mini_univalence/README.md)
cover the unmodified package and the reduced inputs. Equiv/Properties
still needs an inferred function type for an inverse operator section.
