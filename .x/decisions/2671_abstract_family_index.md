# Distinguish constant and dependent products in instance search

A product instance should specialise an overlapping dependent pair
instance. The reverse trial used to survive with a postponed equation
between an outer type metavariable and `B x`, where x is introduced
only while comparing the two families.

Reject this equation when every argument of the trial metavariable
is an outer variable and B is a rigid family over an abstract type.
Require a relevant, non-erased argument and a universe codomain.
A fresh index may occur under further binders such as an interval.
Keep the existing restrictions on guarded equations, rewriting and
operand capture. Record eta, reducible families and metas applied to
the index still need the ordinary comparison.

Agda 2.8.0 and the revised release checker agree on the nested test.
A constant product selects tag one, a dependent pair selects zero and
both inverted proofs fail. The instance, head instance, declaration
and elaboration suites passed. The [package control](../bench/history/2026_12_19_instance_index_escape/README.md)
also records the next failure. More general family spines remain open.
