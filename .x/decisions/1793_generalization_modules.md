# Separate dependency discovery from generalization

Move the dependency walk, scope adjustment, heap ordering and inherited
meta discovery into Generalized_dependencies. Keep the signature and
constructor constraints in Generalization. The longest source now has 642
lines. The original inferred signature accepts the split module.

Avoid partitioning the variable list when no constraint mentions a meta.
Keep the list when no variables were held back. A signature with no
created variables has nothing to inherit, but still needs constructor
constraints. Check for created variables again after those constraints
and skip the empty instance list. This preserves retries and the order of
freezing. The [comparison](../bench/history/2026_12_15_generalization_modules/README.md) records the effect.

Keep the generator in the original executable. Its 1,500 pinned declarations
and 38 source cases passed in their original order. Both specifications
passed upstream safe double checking and all four ag2o modes.
