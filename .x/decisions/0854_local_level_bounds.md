# Meet reciprocal level bounds under local binders

At `dd2d1c5d`, `Cubical.Foundations.Cubes.Base` stopped at 151:26.
The implicit level of `invEq cubeEquiv cube` appeared as a meta
applied to the local context. Its maximum with the local level was
equated separately to each of them. The old reciprocal bound check
only recognized two bare metas.

Use antisymmetry when a bare local variable and an applied meta meet
at their maximum. Require the variable among the meta's distinct
arguments in context order. Match the identical argument list in
both equations. This permits extra surrounding binders while keeping
the variable's position in the solution fixed. Compare the raw forms
of up to 32 pending equations, skipping guarded ones. The ordinary
assignment checks still apply. A single bound leaves the meta open.

The existing `ReciprocalLevels.antisymmetry` states the mathematical
rule. The new `inferred` example requires the checker to solve the
local level, and `computes` verifies the resulting function. The
baseline stops at that example. Agda 2.8.0 with double checking and
agx now accept the specification. Native tests cover different,
repeated and missing arguments, guarded constraints and an extra
binder. Both checkers reject isolated upper and lower bounds and an
incorrect successor result.

Agda and all four agx evaluators check the unchanged Cubes.Base
and Cubes.Dependent roots with 33 and 18 definitions in agx.
Cubes, Cubes.HLevels and Cubes.Subtypes advance to an operator
parse failure at Subtypes 49:48. See the
[paired measurements](../bench/history/2026_12_12_local_level_bounds/README.md).
