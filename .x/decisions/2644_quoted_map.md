# Resolve hidden record fields and levels before quoting map

Tactic.Inline uses a record pattern to access the quotient of a proof.
The record itself is outside the open scope. For a written record pattern
in a binder use the scrutinee's known record, as in a clause. Preserve
the matchability checks and align the fields against that record. An
unknown field now gets a field-specific error.

Before reflecting the argument to quoteTerm, let pending obligations
infer the universe levels of implicit arguments. Keep unresolved terms
unsupported. Agda 2.8.0 and the checker agree on the private record
example, the rejected field and the reflected syntax of map applied to
suc with inferred versus explicit parameters.

Agda accepts the pinned Tactic.Inline. The checker gets past lines 60 and
155's quotation but cannot yet supply the clauses of map to getDefinition.
How can we retain checked clauses for this operation without reconstructing
source syntax from a compiled case tree? No coverage increment here.

See [the measurements](../bench/history/2026_12_19_quoted_map/README.md).
