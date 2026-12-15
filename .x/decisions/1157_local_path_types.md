# Wait for a local path carrier and retain family calls across splits

In the Eilenberg–Mac Lane wedge construction, a local helper proves an
equality between two untyped lambdas. A later use of the helper fixes
whether its second pattern binds an ordinary argument or another
interval. Inferring a function from the number of patterns would also
accept some signatures that Agda 2.8.0 rejects as underconstrained.

Use the existing postponed-definition queue for a local path with two
explicit patterns when applying its family to a fresh interval still
gives a flexible head. Check the entire clause in its original scope
on retry. The final pass still checks both boundaries and rejects a
carrier left open. The [path tests](../../agda-oxide/semantics/elab/clauses/definitions_test.ml)
exercise both choices of binder, a missing use, a hole and a mismatch
at each endpoint.

A separate problem appears after a constructor split. If the next
argument has type `F p (suc zero) → Set`, quoting that type as
`Nat → Set` loses the call that determines the parameters of
`pt : {n : Nat} {p : P} → F p n`. The same loss occurs if the
argument was bound before the split, or if the clause exports it as
a parameter of a named where module.

Use signature quotation for the remaining target and the type of
each refined slot. Request it for the selected binders of the exported
telescope too. Slot values and the other context binders keep ordinary
quotation. [The existing comparison](1151_blocked_calls.md) still owns
inference and rollback. The [split controls](../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
check both argument orders and the exported helper, including rejection
with lossy inference disabled, a wrong index and an unsolved hole.

A private generalizable variable can also appear in an inferred domain.
When rescoping such a signature, read solved metavariables back with
the same signature quotation. Leave the other uses of normalization,
including dependency discovery, alone.

A final issue concerns [clause module exports](0267_export_named_modules_from_matched_clauses.md).
An earlier clause can make the case tree split `n` and `x` before `k`.
In `pick (suc k) (suc n) p (suc x)`, the type of `p` can depend on
`k` before the checker reaches its slot. Visit the fields of refined
constructor values in pattern order and abstract each live slot once.
Use the same substitution to rename all slot types and reconstruct
the application. Keep rejecting a type that cannot be renamed under
the selected variables. The [module tests](../../agda-oxide/semantics/elab/declarations/declarations_test.ml)
also swap the indices, exchange proof and number, and give the helper
an invalid body. A general permutation for arbitrary substitutions
outside constructor patterns remains open.

[Measurements](../bench/history/2026_12_14_local_path_types/README.md)
include the original upstream module and four equal-output controls.
