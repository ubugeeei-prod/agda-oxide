# 3498. Verify the properties of the patch locale

The [projected relation change](3496_projected_binary_relations.md)
lets the proof in `Locales.PatchProperties` recover the
arguments to the meet and join operations. The proof checks
with all four evaluators at `c94ec337d` and with Agda 2.8.0
on the same pinned source.

Count just this module. The imports of the patch construction
need their own checks. Which complete at the same limits? See the
[measurements](../bench/history/2026_12_22_type_topology_patch_properties/README.md).
