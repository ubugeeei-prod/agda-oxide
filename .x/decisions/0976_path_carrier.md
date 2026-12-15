# Infer the carrier before resolving overloaded path endpoints

In Cubical.HITs.UnorderedPair.Base, both the imported pair constructor
and an earlier point are named `_,_`. The endpoints of `swap` need an
expected type to choose between them. Waiting for the endpoints to fix
that type leaves both choices blocked.

Follow the constructor target check in Agda 2.8.0
(`Agda/TypeChecking/Rules/Data.hs`, `constructs` and `constrT`).
When a constructor signature adds pending constructor checks, open its
function binders and examine the path family at a fresh interval point.
In full Cubical mode, for a datatype without indices, try to equate a
fresh unresolved carrier with the datatype applied to its parameters.
Leave the ordinary endpoint, parameter and positivity checks in place.

A first attempt also solved a generalized variable explicitly supplied
as the carrier. Agda rejected this signature. Share the existing
written-variable check with constructor parameter inference to preserve
that distinction. The [regression cases](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
also check wrong fields, mismatched parameters and ambiguity outside
the constructor.

Agda 2.8.0 and the four agx modes accepted all three UnorderedPair
modules. On nine small examples both accepted the three valid signatures
and rejected six invalid ones. Their diagnostics differ. In particular,
agx still reports unsupported higher inductive types for some invalid
targets. Indexed families remain outside this inference rule.

[Paired measurements](../bench/history/2026_12_13_path_carrier/README.md)
compare an explicit carrier on both builds.
