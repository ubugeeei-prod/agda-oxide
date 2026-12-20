# 2924. Check the packaged map before a family using its projection

Applying a projection in the family can specialize the missing carrier
before the type of the packaged map supplies its implicit binders.
In ordinary mode, check an independent two-field eta record first when
the field function's codomain and the family domain share the same
unsolved head. Check for a semantic dependency when the written type
mentions the preceding binder. Preserve the original application order.

The focused suites passed 890 cases. The regression rejects a different
carrier and an incorrect image. How can this ordering extend to records
whose map is reached by more than one projection? See the
[measurements](../bench/history/2026_12_21_projected_map_family/README.md).
