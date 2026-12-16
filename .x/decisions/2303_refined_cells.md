# 2303. Follow a natural split to the field's own case tree

At [Group.Base line 434](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/Group/Base.agda#L434)
the natural determines whether a pointed function has a circle or a
suspension as its domain. The endpoint comparison specialized the
natural but still applied the function to a neutral point. Both sides
could then be stuck at different heads.

After the existing natural refinement, inspect that constructor's
subtree. Match the exact slot, constructor family and field count.
Track the original argument count independently of slots added for
fields and reconstructed values. Replay the field's cases only at a
direct split on its argument. Keep the ordinary comparison for a
generic function, and retain the empty-domain check.

Use the same constructor comparison as a direct split. Check every
point and open cell with its fresh variables, including the remaining
interval. A missing or incompatible branch fails. Indexed cells and
arbitrary nested splits stay outside this rule.

The reduced test switches between suspensions of Bool and Nat.
The earlier checker failed at i0. Agda 2.8.0 and all four evaluator
modes accept the identity and a generic successor arm. They reject a
missing cell and a changed label in either natural branch, even when
both endpoints still agree. The original Group.Base checks 225
definitions with the default limits in all four modes and also passes
Agda 2.8.0. The [controls](../bench/history/2026_12_16_refined_cells/README.md)
record the increased cost on unchanged inputs.
