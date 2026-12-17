# Inline an INLINE path at its interval point during termination checking

Cubical.HITs.FreeGroup.Properties failed termination checking at 95:3.
The `trunc` clause of `elimProp` passes
`cong induction (refl {x = g1})` to `isProp→SquareP`. Termination
checking looks through INLINE functions, so `cong` becomes
`λ i → induction (refl {x = g1} i)`. Upstream represents the interval
application as an `IApply` elimination of `refl` itself. That makes
`refl` fully applied, and inlining it gives `induction g1`, which
descends from the `trunc` pattern.

In agx the point is an argument of the path-application primitive, so
`refl {x = g1}` lacked one argument. Inlining it produced a lambda,
whose shape is opaque, and the call showed no relation to any parameter.

When the path of a path application is a call of an INLINE function, the
shape of the argument now inlines that call applied to the point. Any other
path keeps the existing line and path-field rules. A call to the
same argument through `refl` still gives no decrease, and
`termination_shape_test.ml` checks that it is rejected, as Agda 2.8.0
rejects it.

The module now checks 64 definitions. The sweep of 2026-12-17 found
42 failing modules whose first error was this one.
