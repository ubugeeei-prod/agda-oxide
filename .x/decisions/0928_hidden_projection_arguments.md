# Count hidden arguments before a projection

At line 669 of Cubical `HITs.SetQuotients.Properties`, the pattern
`ER@{equivRel reflexive symmetric transitive}` binds an implicit
argument. The projection planner counted this as a second explicit
argument alongside `AB`, although the clause elaborator would have
moved the as-pattern inside the braces.

Share the outer modifier and argument form between the two steps.
Inspect exactly one as-pattern or dot before single or double braces.
Preserve the original tree for explicit patterns. The clause elaborator
still checks argument names, matches and forced values. The same
visibility test also protects the boundary after a projection when the
last parameter of the function is hidden.

The safe example in `copatterns.agda` proves the field computation for
every hidden index and explicit input. Agda 2.8.0 with double checking
and all four agx evaluators agree on the proof and reduced examples
with implicit, instance, named, dotted and explicit arguments. Both
reject missing or extra explicit arguments and a wrong forced index.

Together with [field modules](0924_named_field_modules.md) and
[overloaded constructors](0927_overloaded_path_constructors.md), all
four evaluators check all 312 definitions of the unchanged module at
Cubical `f92da774`. Agda also accepts the module. The reference checker
reaches `Displayed.Auto` at 360:24 from `Algebra.Ring.Quotient`, where
`freshName` remains unsupported outside declaration macros.

[Paired checks](../bench/history/2026_12_13_hidden_projection_arguments/README.md)
