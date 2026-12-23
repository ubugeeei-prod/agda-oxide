# Register the inferred type regression beside the module

After [inferred types](3711_inferred_family_calls.md) moved out
of Binders, the module audit stopped at inferred_types.ml.
The source cases already existed in expression_conversion_test.ml.
Move them to inferred_types_test.ml and register them in the same
position in the expression suite. Name the imported pair and path
operations explicitly.

The combined workspace passed the module audit. The regression
checks the direct definition, implicit argument and local binding,
and rejects the conflicting algebra.

These are Ag2O inference tests. In standalone replays with
Agda 2.8.0 and the same options, all three positive examples left
the second algebra needed by source-point unsolved. This also
happened with the original unrestricted imports. Supplying
`(σ x)` instead of the underscore passed `--double-check` in all
three. Agda rejected the explicit `(σ z)` too. Do other inferred
arguments show this difference? None of these examples counts
toward pinned coverage.
