# Keep the public label of an inferred lambda argument

In the natural-number proof of Graded Type Theory a case operand
starts with `λ {v = v} {v′ = v′} …`. Its expected type is still a
metavariable. Rejecting the named binder at that point prevented the
continuation from fixing the argument types.

When refining the flexible expectation to a function, use the supplied
label in the new Pi. The ordinary binder check still puts only the
local spelling in scope. Keep the existing matching and insertion
rules for a known function type.

Upstream Agda under `--safe --double-check` accepts the regression
with `{v = x}`, a body using `x` and a caller supplying `v`. The old
release failed at the binder. All four modes now agree with Agda on
that example, the wrong caller label and the out-of-scope body name.
All 264 expression cases passed.

See the [control measurements](../bench/history/2026_12_24_inferred_lambda_label/README.md).
