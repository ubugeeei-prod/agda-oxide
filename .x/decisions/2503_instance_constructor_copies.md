# Preserve record receivers on reexported constructors

An instance opening copies the module members with an instance
binder for the receiver. A reexported constructor still pointed at
the earlier copy of its datatype. The resulting ordinary implicit
receiver was unconstrained in Abstract Binding Trees' MapPreserve.

Specialise that datatype using the same opening when its module
prefix agrees and the section fits. Keep the constructor identity
and number of inserted parameters. As for an ordinary module
application, do not report the internal datatype copy as a new
source definition.

Agda 2.8.0 with double checking and the updated checker accept the
constructor in a scope with an instance and report the missing
instance without it. The unmodified MapPreserve module now checks.

See the [control measurements](../bench/history/2026_12_18_instance_constructor_copies/README.md).
