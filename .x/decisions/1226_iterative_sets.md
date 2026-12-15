# 1226. Split an input before projecting a computed record

In Cubical f92da774, `isIterativeSet-lift-V∞` returns
`isIterativeSet (lift-V∞ ℓ' x)`. The record planner in
[Copatterns](../../agda-oxide/semantics/elab/clauses/copatterns.ml)
normally opens the argument telescope at fresh variables and
determines each field's type there. This family cannot reduce at
a variable. Matching `sup-∞ A α` first reduces the lift and then
exposes the dependent pair. The input proof becomes a pair too.

When the result is a visible function application blocked on a
rigid argument, [Definitions](../../agda-oxide/semantics/elab/clauses/definitions.ml)
can use the existing mixed clause elaboration even if every clause
projects a field. Require the first direct projection to have a
parenthesized pattern naming a single constructor outside an eta
record. This puts a real constructor split in the outer function.
A pending metavariable, a missing definition or an opaque family
does not justify this dispatch. Preserve the ordinary field plan
when the result already reduces to a record.

The proof pattern is `(isEmbα , itsα)` in the first field and
`(_ , itsα)` in the second. Keep these trailing patterns in the
respective clauses of a copattern lambda, alongside the argument
after `.snd`. For this additional case, require projection clauses
throughout and a unique eta record constructor applied to variables
or wildcards. The outer function still has to cover the datatype.
Each lambda must define all required fields with the refined types.
The existing shadowing, recursion and unresolved goal checks still
apply.

[ComputedFamily](../../agda-oxide/semantics/elab/clauses/copatterns.agda)
proves the field equations for a recursive family over a tree. It
does not model the general transformation. The
[executable tests](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
also cover incomplete splits, invalid field bodies and recursion on
the original tree. Unparenthesized constructor names alone do not
enable this additional dispatch.

[Upstream checks and costs](../bench/history/2026_12_14_iterative_sets/README.md)
