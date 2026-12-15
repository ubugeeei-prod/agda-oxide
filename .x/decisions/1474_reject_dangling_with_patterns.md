# 1474. Reject a with-pattern without a parent with-clause

Agda 2.8.0 rejects `f | Set = Set` when `f : Set₁` has no preceding
with-clause. The old Ag2O checker built a top-level clause node with the
extra pattern, then checked the right-hand side without consuming that
pattern. This accepted a declaration containing unchecked syntax.

Reject at node construction when a clause has written with-patterns and
no with-clause parent. The tree builder already passes a parent to each
clause that belongs to an abstraction. The existing checks for the
number, visibility, and type of those child patterns still run.

The [upstream rejection list](../fixtures/upstream_rejected.tsv) pins
Agda's original `UnexpectedWithPatterns.agda` at line 5. The
[elaborator tests](../../agda-oxide/semantics/elab/expressions/auxiliary_test.ml)
also cover a dangling wildcard after an ordinary clause and a valid
explicitly named pair of with-clauses.

The native elaborator suite and all 389 upstream rejection cases passed.
Agda 2.8.0 `--double-check` rejected both dangling forms and accepted the
paired with-clauses. Ag2O agreed on each verdict.
