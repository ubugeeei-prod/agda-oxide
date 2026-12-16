# Check generalized function results and partially applied relations

Cubical Mini's `Foundations.Equiv.Base` has a variable `f : A → B`
where both carriers and their levels are generalizable. A result
variable can still have a fixed sort after intervening binders. Count
the binders when checking the telescope. At a result variable, convert
its de Bruijn index to the position of its binder. Require that binder
to have the checked type `Set ℓ` for an explicit level variable. This
second walk is tail recursive, charged per skipped binder and bounded
by the same telescope. Leave the guard on written syntax and the
checks for unsolved metas in place.

Later in the same module, the adjunction uses a partially applied
builtin path as a relation. The transitivity candidate uses a named
function that returns that path once applied to both endpoints.
Comparing these as untyped values lost a candidate that committing
the same evidence explicitly already accepted.

Use the checked type comparison from ordinary commitment in the
rollback trial. It first attempts ordinary conversion. A common
class head can then supply the relation's domain so the existing
typed comparison applies both functions to fresh variables.
A reversal of the endpoints remains a mismatch.

Two surviving witnesses also exposed an older failure when checking
whether any class argument remained flexible. Spines keep the newest
application first. A dependent telescope needs its arguments in the
opposite order. Reverse the eliminations once before instantiating
the telescope, charging each visit and reusing empty and singleton
lists. This also corrects the same inspection under backtracking
before any candidate has been tested.

[Verification and costs](../bench/history/2026_12_16_generalized_relation_arguments/README.md)
