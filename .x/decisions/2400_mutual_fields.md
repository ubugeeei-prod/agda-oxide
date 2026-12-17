# Check constructor universes fixed by later aliases

A constructor field may refer to a bare alias declared later in the
same explicit mutual block. In Cedille the ExCase constructor uses
ex-case-args before its definition. Checking the constructor's holes
immediately rejects the still unknown universe.

For an ordinary, non-generalized constructor with new holes and a
metavariable in its sort, retain the range, both sorts, context depth
and source position while the mutual block still has pending signatures.
The result must still build the declared type. At block exit finish all
saved ranges and check every original universe comparison. Restore the
outer list on failure as well as success. Cumulative constructors use
their existing later sort computation. Each saved entry belongs to a
checked constructor and each replay charges the step budget.

Agda 2.8.0 and Ag2O accept a field alias for a small datatype and
reject an unresolved alias and a field in a universe too large for the
datatype. Agda reports the latter at the alias, Ag2O at the constructor.
The [tests](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
also check a wrong constructor operand. The [example](../../agda-oxide/semantics/elab/datatypes/datatypes.agda)
checks computation after the alias is defined. See the
[measurements](../bench/history/2026_12_17_mutual_fields/README.md).
