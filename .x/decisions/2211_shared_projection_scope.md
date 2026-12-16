# Restrict a projected operation to a shared outer scope

In `Equality.agda:1628` the computation rule for congruence leaves
`?F Γ (?x Γ) = (r i).subst … (?G Γ z) …` under a fresh binder `z`.
The left side is outside the higher-order pattern fragment. Its free
variables are still exactly Γ. Agda's `TypeChecking/MetaVars.hs` at
`3d04bacca842729f9c0869b9287256321b5f450f` performs the occurs check
before requiring an invertible argument list. This permits an unused
variable to be removed from a metavariable in a rigid argument.

During a stuck family retry, recognize an application to another
metavariable with the same full outer context. Require a rigid receiver
applied to distinct variables, a known relevant projection, and a complete
telescope of relevant, unerased arguments. Check the projection identity
and reject sealed definitions or active rewriting. The telescope may end
in a universe or a local family applied to a local variable. Follow only
the arguments applied after the projection. The projected operation may
ignore arguments used to produce its receiver.

Pass the shared scope to the existing restriction traversal. Keep the
original equation intact for assignment, retry and conversion. The
receiver scan and traversal use the existing reduction budget. An input
that can mention the fresh variable still blocks this restriction.

The native tests cover both equation directions, an escaping variable,
the receiver boundary, incorrect projection metadata, partial application,
irrelevance and sealing. The adjacent Agda proof checks replay and
computation for a constant argument. It establishes a property of the
specification. The implementation still needs ordinary equation checking.
The next open issue in the original module is comparison at unit type.

[Verification and costs](../bench/history/2026_12_16_shared_projection_scope/README.md)
