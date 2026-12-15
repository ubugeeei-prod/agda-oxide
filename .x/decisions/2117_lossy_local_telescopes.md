# Preserve family calls in local telescopes under lossy unification

When the checker adds a local declaration, it closes that declaration's
type over the enclosing variables. Each omitted domain is read back from
its evaluated type. In Cubical's `Data.IterativeSets.W`, the type of
`p` in `graphV⁰-inj` contains a path between two graphs. Reading the
graphs back unfolds embedding proofs and dependent transports, even for
a local declaration that uses only the variable `b`.

Use the [existing signature reader](1344_lossy_copattern_signatures.md)
as the default for [variable slots](../../agda-oxide/semantics/elab/scope/context.ml).
Under lossy unification it preserves the checked call with its arguments.
An argument outside the telescope restarts ordinary quotation at the
original depth. The reader also uses ordinary quotation during operand
capture, rewriting and other inference modes. Explicitly supplied syntax
and custom readers still take precedence. Definition slots keep their
previous readback.

The [native test](../../agda-oxide/semantics/elab/scope/context_test.ml)
applies a constant family to a variable and closes its result both
inside and outside the argument's scope. The
[reduced Cubical example](../bench/history/2026_12_16_lossy_local_telescopes/README.md)
now checks within the default limits in all four modes. A changed witness
is rejected at the same position as in Agda 2.8.0.

The complete upstream module still exhausts its step budget. Sampling a
diagnostic build showed a later scan for pending metavariables while
settling `mem`. Retaining extra obligations in a private trial moved the
failure to the type of `pair≡`. Keep obligation processing unchanged.
Can the pending-meta query establish its result without opening every
transported field of the graph?
