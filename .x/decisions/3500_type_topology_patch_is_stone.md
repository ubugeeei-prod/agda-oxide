# 3500. Verify the Stone property of the patch locale

The [projection change](3499_projected_record_products.md)
avoids comparing discarded proof trees in the two complement
lemmas. At `7c4744076`, check the same pinned module with all
four evaluators and Agda 2.8.0.

Count just `Locales.PatchIsStone`. Its dependency
`Locales.PatchProperties` already has an entry. The universal
property is a separate obligation. Can the comparison of its
least upper bounds fit in the standard budget? See the
[measurements](../bench/history/2026_12_22_type_topology_patch_is_stone/README.md).
