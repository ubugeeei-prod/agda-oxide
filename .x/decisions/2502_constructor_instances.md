# Resolve instance parameters on copied constructors

The module that exports a constructor can have an instance binder
even when its datatype does not retain the argument. Previously the
constructor copy created an ordinary metavariable for the missing
instance and left written instance arguments for the fields.

Use the binder's visibility when checking a supplied argument and
run instance search for an omitted instance. Keep ordinary module
parameters hidden. Match named arguments before consuming them.

Agda 2.8.0 with double checking and the updated checker accept both
forms of the constructor application and reject the example without
a candidate. MapPreserve still needs the record module opening to
pass its changed receiver visibility to the constructor.

See the [control measurements](../bench/history/2026_12_18_constructor_instances/README.md).
