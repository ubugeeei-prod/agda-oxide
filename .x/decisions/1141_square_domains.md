# Delay a square until its domain is known

In James.Inductive.Coherence an unannotated parameter is applied
to two interval variables before its square type is known.
Interpreting it immediately as an ordinary function prevents
endpoint reduction when a later argument supplies the type.

Use the existing delayed lambda check for two distinct explicit
binders of a path or an interval function. Require a local head
with an unresolved type, applied to both variables in either
order, directly or in parentheses. An unrelated application
such as `g h i j` gives no reason to wait for `h`. A delayed
argument must still pass the full check.

Agda 2.8.0 and Ag2O agree on [seven examples](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
including ordinary functions, transposition, and incompatible
corners and codomains. This handles the direct forms seen here.
More deeply nested uses remain open.
