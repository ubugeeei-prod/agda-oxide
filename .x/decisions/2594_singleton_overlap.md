# Resolve declared overlap at a fixed singleton type

Cubical Mini requests an H-Level instance for a dependent pair with
a path out of a fixed point. The singleton instance is more specific
than the general pair instance. Both are allowed to overlap. Private
candidate equations could still prevent the specificity comparison.

Extend the [fixed goal check](2588_fixed_instance_goals.md) to candidates marked
overlapping or overlappable. Both directions matter. Agda 2.8.0 selects
the singleton when either declaration alone permits overlap. It reports
ambiguity when neither does. The new regression checks the selected
value by a path and fails if the opposite endpoint is claimed.

Only the permission to compare changes. Specificity and commitment
still use the original checks. Goals with open metavariables continue
to wait when a trial is blocked.

[Verification](../bench/history/2026_12_19_singleton_overlap/README.md)
