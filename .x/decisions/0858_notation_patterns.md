# Bind parenthesized patterns in syntax declarations

In the [separate Cubical check](../bench/history/2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction),
484 roots first stopped at Functions.Embedding:366. The notation
for a dependent pair binds both fields of its first component.
The syntax hole previously admitted a name or an underscore only.

Pass the parenthesized expression to the lambda pattern checker
with an anonymous binder. It projects the fields of an eta record
within the designated body. Refutable patterns, repeated names,
irrelevance restrictions and path boundaries retain the ordinary
lambda checks. Other notation arguments cannot see the fields.

The reduced pair and parenthesized name pass in Agda 2.8.0 with
double checking and in agx. Both reject changing one index, repeating
a variable, matching a successor and using a field in the domain.
The safe [PairBinder example](../../agda-oxide/semantics/elab/notations/notations.agda)
recovers the equality of the fields and checks computation on the
diagonal. See the [named binder control](../bench/history/2026_12_12_notation_patterns/README.md).

At Cubical `f92da774`, Functions.Embedding now reaches line 376.
The reflected pattern lambda there is still unsupported. A later
diagnostic alone earns no additional coverage.
