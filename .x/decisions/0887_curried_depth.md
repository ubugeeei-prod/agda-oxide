# Keep one depth slot across consecutive lambda binders

The evaluator already [skips intermediate closures](../bench/history/2026_12_11_curried_application/README.md)
when more arguments follow a lambda. Each skipped closure still caused
a depth check, increment and immediate decrement. At 07bd2078 macOS
`sample` at 1 ms intervals found 371 of 4153 main thread samples at
the top of Eval.apply_body for Data.Rational.Solver, and 63 of 700
for Cubical.Foundations.Cubes.Subtypes. Term.enter accounted for
another 128 and 25 samples across all callers.

Use the same loop for applying a lambda value, instantiating a closure
and consuming a curried application. Enter the binder before extending
the environment. Only take another argument when the body is itself a
lambda. No evaluation, depth modification or callback takes place
between those consecutive binders, so the old depth check would always
see the same depth. Preserve the environment order and variable lookup
shortcuts. Evaluate the final body at that depth, then release the slot
before applying any surplus arguments. A partial application still
returns a closure. No work budget or stored representation changes.

Tests cover every variable position including a captured variable for
one to eight binders. A nested application under 128 binders exhausts
depth one and returns at depth two. A surplus argument applied to a
returned identity succeeds at depth one. The [package and application checks](../bench/history/2026_12_13_curried_depth/README.md)
include an incorrect equality, Agda 2.8.0 comparisons and exact step
boundaries. The application probe allocated the same bytes per call.
Whether a different environment representation could also avoid the
list cells for a chain ending in a variable remains open.
