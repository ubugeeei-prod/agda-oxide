# Resolve an instance indexing a paired proof

When a method supplies the last argument of a pair builder, an
unresolved instance can duplicate one pending comparison throughout
the proof. Before subtyping, check whether the two relation targets
expose the same pair constructor and method. Retry the projected
instance on the inferred side using ordinary candidate resolution.
The full target comparison still runs.

Agda 2.8.0 accepts the tree example and rejects both the wrong
point and ambiguous candidates. At depth nine the original checker
exhausted 18,000 steps. At depth fifteen it also exhausted 90,000.
Both now pass at 18,000 in reference mode. The depth nine regression
covers all four modes. Ordinals.Limit now reaches the unresolved
natural order at line 208 under the default budget.

See the [control measurements](../bench/history/2026_12_22_projected_pair_indices/README.md).
