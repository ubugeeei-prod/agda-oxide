# Check the irrelevance variant of Squash in Equality

With [Empty-modal](3655_empty_modal.md) available,
`Squash/Irrelevance.agda` checks under the default budgets.
All four modes reported 1,486 definitions. Agda 2.8.0 accepted
the same source.

Keep `Squash.agda` separate. Its embedding proof still fails
at 329:9. Can conversion compare the function types within the
dependent pair when their domains contain singleton indices?

See the [replay and cumulative inventory](../bench/history/2026_12_23_squash_irrelevance/README.md).
