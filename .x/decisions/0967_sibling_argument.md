# Separate a projected argument from a sibling under a rigid function

Standard library v2.4 Data.Nat.InfinitelyOften needs a second witness
whose property depends on the first witness. An inferred family
received the whole first pair and its second field. Its result was
a predicate applied to a sum mentioning the first field. The ordinary
pattern inverse cannot choose between the pair and its projection.

Extend [applied field pruning](0813_applied_eta_fields.md) for
`?m p F (snd p) = F (fst p)`. When the last argument is a single
projection and the result is a rigid unary application, take the record
variable from that argument. Require the whole record to be among the
other bare variables. Check the registered projection, defined eta
record, relevant fields and absence of the selected field from the
entire quoted result. Narrow the family and retry the original equation.
Multiple projected arguments remain open.

Agda 2.8.0 double-checked the original module and the
[specification](../../agda-oxide/semantics/core/unify/unify.agda) with
`AppliedFields.under-function`. All four agx modes checked both (36 and
930 definitions). On reduced examples both checkers reject using the
same field, passing the whole record to the predicate, disabling eta
and changing the second endpoint. Core tests also cover both equation
orders, an irrelevant field, a missing record and a frozen goal.

[Paired measurements](../bench/history/2026_12_13_sibling_argument/README.md)
use an explicit witness to compare equal completed work.
