# 2788. Recognize projections past all inferred parameters

[Projection path actions](2645_projection_path_actions.md) require the
checker to distinguish the function acting on a path from an ordinary
application to a point. The twelve-argument lookahead stopped before
the head of `Total-hom.hom`, which takes sixteen parameters.

Follow the function spine in tail position, charging every application
to the existing step budget. Only the original constructor and projection
heads trigger the common-index preference. Keep the ordinary overlap
check and final endpoint comparison.

The projection regression now exercises both a parameterless record
and a record with thirteen parameters. Agda 2.8.0 and Ag2O accept the
forward path and reject reversed endpoints. The previous release build
tried to use the path as a record value. The existing constructor and
ambiguity cases travel with this test in `expression_context_test.ml`.

See the [package checks and control](../bench/history/2026_12_19_cubical_mini_total_categories/README.md).
