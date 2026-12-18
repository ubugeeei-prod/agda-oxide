# Keep erased parameters in inferred domains

Cubical Mini's Foundations.Erased applies the Equiv module to
erased-path with implicit arguments ℓ, A, x and y. The alias
leaves their types unwritten. The [alias application](0291_check_alias_parameters_after_module_application.md)
determines x and y have type A, but the fresh metavariables
for their domains had already excluded A as an erased variable.

Create these type holes in the full context, including the shared
level-universe placeholder. Keep term inference and checking the
module arguments in their original positions. Written annotations
already permit the same dependency.

Agda 2.8.0 and the release checker accept the inferred and annotated
forms. Both reject A supplied as its own element and a runtime use
of the erased parameter. All twelve telescope cases passed.
The [nested split](2590_erased_record_split.md) is also needed to
reach this alias in the original module.

[Package checks and controls](../bench/history/2026_12_19_erased_parameter_types/README.md)
