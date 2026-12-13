# Discard Pi metadata when applying modules under lambdas

The 514-file Cubical replay at b723d40f exposed an out-of-bounds access
in `closed_member_type` when checking Data.Nat.Triangular. A reclosed
lambda can retain transport levels from the original Pi. These terms
still refer to the original telescope. Substituting module arguments
into them used a de Bruijn index outside the module parameter array.

Use the existing context binder for the lambda. The omitted-argument
tactic and transport levels belong to the original Pi. Keep substituting
the body at increased depth, including free module parameters. Actual Pi
binders still have their own metadata substituted at the original depth.

The direct regression exercises a bound variable, a module parameter and
out-of-scope inherited levels. The applied-module suite passed. Reference,
native, cached and projection checked the 44 definitions in Triangular,
the 270 in HITs.Wedge.Properties and the public Wedge module with
byte-identical output on Cubical f92da774 in the combined development build.
