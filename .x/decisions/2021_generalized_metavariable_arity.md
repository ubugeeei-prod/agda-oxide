# Keep the actual arity of generalized metavariables

`Scope.In.decIn` declares a local helper whose untyped hidden binders take
their type from a generalizable carrier. After a pattern split, the
context still has slots for the refined operands. A fresh metavariable
receives only the accessible arguments. Reading the carrier's type used
the context level as the length of that argument prefix, leaving the
hidden binders' universe levels unresolved.

Record both the context level and the actual application arity when
keeping a generalized metavariable. The level still identifies its scope.
Type inference consumes the actual arguments before interpreting any
additional eliminations. An occurrence with just its captured arguments
returns the recorded type directly. The opaque signature check still
requires its local metavariables to be solved.

Pinned Agda 2.8.0 with `--double-check` accepts the isolated helper at
`Set` and `Set₁` and rejects a helper whose hidden binder has no inferred
type. The Ag2O results agree in the reference, cached, native, and
projection evaluators. Fresh Agda 2.8.0 checks the original Scope umbrella
module with the pinned package dependencies. All 14 original Scope
paths check in all four Ag2O modes with their original library settings.

The unchanged Scope.Split receipt and paired process timings are in the
[benchmark history](../bench/history/2026_12_15_generalized_metavariable_arity/README.md).
