# Recheck cart-cube after higher-order rewriting

[Decision 2559](2559_pinned_source_acceptance.md) identified the
missing cofibration instance in Kan. After support for [patterns under
lambdas](3569_higher_order_rewrite_patterns.md), check each remaining
file as a root to separate rewriting gaps from upstream rejections.

Agda 2.8.0 rejects all 59 remaining roots of the pinned revision.
For 56 the first error is the missing instance for `Cofib (α ∨ α')`
at Kan.agda line 149. Parsing stops earlier in directed/UCov.agda
and universe/universe.agda. The independent universe/LibFlat.agda
uses a hidden argument outside an application. All four ag2o
evaluators report the same first file and line as Agda for each
root. Columns and diagnostic text can differ.

Keep 4 of 63 successes. Preserve the original files and flags.
See the [individual results and inventory bound](../bench/history/2026_12_22_cart_cube_remaining/README.md).
Whether a different upstream revision corrects these sources remains
open.
