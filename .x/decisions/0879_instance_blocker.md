# Search for the instance that determines the next argument

Cubical.Data.Nat.Order.Inductive at f92da774 reaches an application of
isOfHLevel→isOfHLevelDep at line 318. Its first argument is an overloaded
numeral. Reduction at the next argument needs the numeral's conversion
instance before the enclosing application ends.

When forcing the result produces a blocked call, look for the relevant
instance obligation with that exact metavariable. Use ordinary nonfinal
search in the saved environment. Remove the obligation only on success,
then retry with the same arguments. Leave all other instances postponed.
Unresolved goals and non-function results still fail.

Agda 2.8.0 with double checking and agx agree on the indexed application
in [instances.agda](../../agda-oxide/semantics/elab/constraints/instances.agda)
and reject both a zero index with a natural result and a missing Number
instance. All 75 instance tests pass. The original Inductive module now
checks all 84 definitions. Its importer Data.List.Properties next
reaches a singleton comparison in Data.Maybe.Properties.

[Control measurements](../bench/history/2026_12_13_instance_blocker/README.md)
