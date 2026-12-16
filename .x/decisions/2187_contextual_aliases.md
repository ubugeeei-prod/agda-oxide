# Recognize ordinary uses of as under fatal warnings

Agda 2.8.0 examines the final pair of import arguments for an alias
in `Syntax/Parser/Parser.y`. In `Syntax/Translation/ConcreteToAbstract.hs`
the `NiceImport` branch raises `IllformedAsClause` for a malformed
target. A binder named `as` in a pattern cannot raise that warning.

The [contextual parser](1231_contextual_as.md) already rejects alias
targets other than a simple name or underscore. No successful parse
can raise this warning. Remove the general token trigger and the
redundant marks for named aliases. The parser still rejects a malformed
target even without fatal warnings, whereas Agda can issue a warning
and continue.

An unapplied `import M as _` must not bind the qualified name `M`.
The same holds when opening the import. Retain the directive checks
and the selected unqualified names. In the unapplied case the parser
puts the import range at the module name exactly for an alias clause.
An absent alias name in that case identifies the underscore. Applied
imports continue to use their separate argument checks.

[Verification and costs](../bench/history/2026_12_16_contextual_aliases/README.md)
