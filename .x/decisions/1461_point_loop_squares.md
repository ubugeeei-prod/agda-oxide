# A point carrying a loop in a square

The path constructor of PostTotalHopf carries a loop at the same input
under a point constructor. Inspect the typed application in the moving
edge only after the ordinary square tests fail. Restrict the additional
case to one field, no parameters or indices, a saturated unary point
and a previously checked function stuck on that rigid field in a
closed datatype. Check both endpoints and require the fresh interval
or its complement. At both outer boundaries, open the edge at a fresh
point and check that it computes to the fixed point on the original
field. Keep coverage, positivity, termination and the normal endpoint
checks. Disable the recognition during rewriting and operand capture.

At 2854a194 (isolated a4eba05b), the first diagnostic in Cubical
f92da774 BrunerieExperiments moves from line 81 to 328. Agda 2.8.0
accepts the original. All four evaluator modes check the 63 definitions
in a separately named prefix through line 326. The final reflexivity
proof still needs a transport computation. The prefix adds no coverage.
The reduced controls cover wrong endpoints, wrong orientation, a bad
corner, an omitted clause and nondecreasing recursion. Arbitrary loops,
nonconstant outer edges and joined coordinates remain outside this rule.

[Cost and controls](../bench/history/2026_12_15_point_loops/README.md)

## Transport the wall as well as the base

Follow Agda's [compData](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Primitive/Cubical.hs#L653-L670)
for the case of a box in a higher inductive family with a single type
parameter, optionally preceded by a universe level. Map the same transport
over both the wall and base. Keep the original extent and compose at
the target level and carrier. Require a single coordinate or complement,
a zero transport face, the registered primitives, and a checked point and
path constructor. Exclude sealed operations, capture and rewriting.

A more general extent needs comparison of mapped systems on their faces.
Whether this extends to the multi-wall transport needed by the final
Brunerie computation remains open.
