# Export named where modules from projected clauses

The [field probes](../bench/history/2026_12_13_package_coverage_066084a8/README.md)
show two errors when a generated field helper publishes its own modules.
Its clauses can straddle another field, so the helper can publish a later
name too early. Its private status can also hide a public module.

Share the [pending clause modules](0267_export_named_modules_from_matched_clauses.md)
across helpers of a projected definition containing a named block.
Check helpers in that scope without postponing them beyond the group.
Only already checked modules with earlier source tokens enter a clause's
scope. After all fields and boundaries check, publish the modules in
source order with the visibility of the original definition. Anonymous
modules still export their public contents directly. Keep the existing
restrictions on with, rewrite, using and generated auxiliary clauses.

Agda 2.8.0 with double checking and all four agx evaluators agree on
the two probes, nested projections, nested and recursive helpers, private
and anonymous exports, duplicates, self-reference by module name and
cycles through the parent. The safe example in `definitions.agda` proves
that applying the exported function to the two captured variables
computes the same result as the projection.

On Cubical `f92da774`, Agda accepts `HITs.SetQuotients.Properties`.
Renaming its first 349 lines to a separate module gives 148 definitions
checked by agx. The full file advances from 82:41 to an ambiguous
constructor at 361:71. The previous sibling restriction remains. If
clauses of one field surround the only clause of another, the first
helper cannot yet refer to a module from the middle clause.

[Paired checks](../bench/history/2026_12_13_named_field_modules/README.md)
