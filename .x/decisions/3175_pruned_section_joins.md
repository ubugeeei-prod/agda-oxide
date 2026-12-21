# Recheck small level joins after section pruning

A local level abbreviation can retain its entire section even though
its image is a join of just two or three level variables. In the existing
bounded retry for a pruned family, allow such joins with zero constant
and no offsets. Recheck every atom against the original inverse. Leave
the existing gates on capture, rewriting, faces and inference in place.

The new case exercises reordered parameters and rejects missing,
flexible, shifted and wider joins. All 53 renaming cases and 384
unification cases passed alongside the targeted elaboration suites.
In Agda Unimath, `proper-closed-intervals-real-numbers` went from an
unsolved implicit at 599:24 to 162 checked definitions in all four
modes. Can the density proof use these intervals without further
changes?

See the [control measurements](../bench/history/2026_12_21_pruned_section_joins/README.md).
