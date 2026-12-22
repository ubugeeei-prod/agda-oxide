# Classify all ten x86-agda files against Agda 2.8.0

The pinned [inventory](../bench/history/2026_12_22_cast_deterministic/README.md)
still records five successes in ten files. All five pass with Agda
and all four release evaluators. Agda rejects the other five under
both project descriptors and the explicit roots, so the
[accepted-file goal](3579_agda_accepted_coverage.md) is met for
this project.

Keep the two earlier parser failures visible. Can the checker report
the invalid use of an irrelevant variable in Container.Path after
parsing the double-dot binders?

See the [measurements](../bench/history/2026_12_22_x86_agda_acceptance/README.md).
