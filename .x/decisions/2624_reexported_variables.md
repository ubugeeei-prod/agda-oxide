# Specialize reexported variables declared at a field type

Calf.Step declares costs at a field of the supplied cost monoid. Calf
passes its own parameter to that module and exports the variables.
After the second application the old parameter telescope is unavailable.

Record the section owning a variable. For a complete application of
that section with no outer prefix, copy a directly named field reference
with the same checked arguments as an ordinary member. Bind the private
copy only in the declaration's saved scope and record the new telescope
and section. The copy is internal and contributes no user definition.
Leave unrelated variables on the existing shared-telescope path.

The [specification example](../../agda-oxide/semantics/elab/declarations/applied_modules.agda)
passes Agda 2.8.0 with --double-check and the release checker. A native
regression shadows the field name at the use site. Both implementations
accept zero and reject true at the specialized Nat type. Extending this
to types with additional generalizable dependencies remains open.

See the [Calf controls](../bench/history/2026_12_19_reexported_variables/README.md).
