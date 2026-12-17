# Align several named parameters before a nested projection

In [EilenbergMacLane.Properties](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/EilenbergMacLane/Properties.agda#L544),
the first projection of a path specifies both G and H. The second
omits both. Aligning [one implicit](2296_implicit_fields.md) left two
separate branches, each missing the other projection.

Skip identical leading named variables together. If one side
continues with more of them, keep its original telescope only when
the remaining patterns agree and none of the extra names occurs in
any receiving clause. Local declarations still prevent this merge.
Conflicting names remain a barrier. The disjointness check compares
constructors after the same leading variables.

The [specification](../../agda-oxide/semantics/elab/clauses/copatterns_mixed_heads.agda)
checks both projections by reflexivity. The reduced inputs cover
both clause orders, a common prefix, three parameters, missing fields
and capture of either name. See the [measurements](../bench/history/2026_12_17_nested_projections/README.md).
