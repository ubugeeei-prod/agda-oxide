# 2386. Let the enclosing use fix a where copattern record

Cubical.Data.Rationals.Order defines `_≤'_ = Rec2SymHProp.go onFrac
module ≤ where`, with `onFrac : Rec2SymHProp ℓ-zero` given by copatterns
such as `onFrac .Rec2SymHProp.rel (a , b) (c , d) = …`. The signature
leaves the record's implicit parameters open. Only the enclosing use
`Rec2SymHProp.go onFrac : ℚ → ℚ → hProp` fixes them. ag2o split
`(a , b)` against the open carrier and reported "cannot match on a value
of type _143591: it is not a defined datatype" at 37:34.

Agda 2.8.0 catches the split blocked on a metavariable, rolls back and
postpones the whole definition as a `CheckFunDef` constraint. The
enclosing right-hand side solves the parameters and the constraint is
retried. If they stay open, Agda reports "Check definition of r : Rel
stuck because … Cannot split on argument of unresolved type".

An anonymous `where` already approximated this. A local block passes a
callback that checks the enclosing right-hand side once. A projected
definition followed by more declarations waits in the local projection
queue of [decision 1908](1908_local_copatterns.md) and is replayed after
that use. In Cubical mode, a final projected definition with an open
signature checks the use first. A named `module M where` block had no
such callback. Its final retry ran before the right-hand side was
checked, and every queue that needs the use was disabled there.

Give the named where block the same callback. `enclosed` passes an
optional `before_retry` to the declaration loop. `named_where` checks
the right-hand side once in its enclosing state and reuses that result.
This also enables, inside named where modules, the postponed helpers of
[`definition_body`](../../agda-oxide/semantics/elab/clauses/definition_body.ml)
that wait for the enclosing use. Upstream treats a named where module and
an anonymous one alike.

Let a final projected definition with an open signature see the use
first outside Cubical too. The face-system case keeps its Cubical gate.
The ordinary checker still splits, checks coverage and each body. A
record left undetermined by the use still fails with the original split
error.

Putting a final definition in the projection queue as well was tried
and rejected. The queue replays its entries once and in order. In the
regression of decision 1908, `early` then checked before `later`
linked its carrier to the use, and the replay stopped at the split.

Postponing by catching the stuck split, as upstream does, would need a
rollback of the field helpers `Copatterns.plan` allocates. The
signature has no such rollback. The use is checked before a definition
that might have succeeded alone. A use whose type only checks by
unfolding that definition would be rejected where Agda accepts. No such
case is known in the checked corpus.

The declarations test accepts the anonymous and named forms, also with
a later declaration. Both compute through the projection. It rejects a
record never fixed by the use, in both forms, and a field of the wrong
type. Agda 2.8.0 agrees on all six programs. The nine Cubical modules
that import Rationals.Order now check: Data.Rationals.Order, the
Proset, Poset, Quoset, StrictOrder, Loset, Toset and Pseudolattice
instances, and Algebra.OrderedCommRing.Instances.Rationals.
