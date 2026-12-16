# 2296. Align named implicit arguments at a mixed projection split

In [Group.Base](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/Group/Base.agda#L244)
one clause binds A explicitly. The check against the later successor
clause compared that binder with a constructor. This kept the trailing
variables on only one clause, so the false and true clauses became
separate functions with incomplete coverage.

For this disjointness test, align one leading named implicit variable
using the same recognizer as the field merge. Keep the original patterns
for the telescope and capture checks. An unknown or overlapping head
still prevents moving the trailing arguments.

Agda 2.8.0 and all four evaluators accept the reduced example in both
orders and reject a missing arm and a captured name. Both orders failed
before the change. The full module advances to an endpoint mismatch on
the same line. A separate experiment replacing the successor clause
with a whole-value catch-all was accepted before and after, while Agda
reports CosplitCatchall. That discrepancy remains open.

[Controls](../bench/history/2026_12_16_implicit_fields/README.md)
compare explicit and omitted arguments.
