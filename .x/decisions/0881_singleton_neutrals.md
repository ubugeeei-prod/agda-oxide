# Compare neutral calls with variables at a known singleton type

Cubical.Data.Maybe.Properties at f92da774 compares a neutral transport
with a variable at Lift ℓ Unit in the nothing branch of encodeDecode.
[Typed comparison](0586_compare_neutral_spines_at_their_types.md) already
identified two variables at such a type. The same eta argument applies to
a definition or a call finally stuck on a variable.

Require an in-scope variable, a known singleton type and a global
definition or a rigidly blocked call on the other side. Keep the erased
sentinel and pending metavariables out of the rule. Preserve the untyped
comparison. In particular the syntax of a transport alone gives no
reason to identify two endpoints.

Agda 2.8.0 with double checking and agx agree on the SingletonCall
example in unify.agda and reject the natural-valued variant with a
different false branch. Native tests exercise both orientations, absent
type evidence and a disabled eta rule. All 135 unification tests pass.
The unchanged Maybe.Properties file checks 42 definitions. Its importer
Data.List.Properties next reaches Data.FinData.Properties at line 37.

[Paired measurements](../bench/history/2026_12_13_singleton_neutrals/README.md)
