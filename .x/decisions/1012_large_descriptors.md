# Infer the sort of a reflected definition

Cubical.Structures.Auto calls `checkType unknown` with a reflected
application of `Desc`. Its result lives in Setω. Choosing a finite
level before checking the application rejected the descriptor used
by both AutoEquivStr and autoUnivalentStr.

Check a reflected definition against a fresh type. Inspect that type
after ordinary argument checking and implicit insertion, as for a
written type in `Expression.arrow_tail`. Accept a sort, constrain a
flexible result to an open universe and refuse a blocked sort without
letting catchTC treat it as a type error. Reject other results.
Reflected products still combine their two checked sorts. This change
does not infer the sort of an unresolved tactic hole.

In safe mode with double checking, Agda 2.8.0 accepts the indexed
Setω example in metaprograms_test.ml. It rejects the changed index
and the use of a natural number as a type. agx agrees on all three.

[Upstream checks and matched samples](../bench/history/2026_12_13_large_descriptors/README.md)
cover the consumers.
