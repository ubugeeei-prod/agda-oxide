# Check projected equalities in the monoidal structure on relations

The [relation instance](https://github.com/agda/agda-categories/blob/02be9337ad5bf0dedae84cefd58b11f25b18855a/src/Categories/Category/Monoidal/Instance/Rels.agda#L87-L170)
needs two pieces of type information. The target fixes the category in
`monoidalHelper _ record { … }`. Its choice of arrow determines how
many arguments a field's pattern lambda accepts. Then the associator laws
match equality proofs between components of differently nested products.

Extend [record argument planning](../../agda-oxide/semantics/elab/expressions/heads.ml)
from [pointwise laws](1400_pointwise_law.md) to an explicit record
literal in final position. The same leading hole and defined record
target are required. Each field still checks at its declared type.

In [clause checking](../../agda-oxide/semantics/elab/clauses/clauses.ml),
follow the idea of Agda's [etaExpandVarStrategy](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/LHS/Unify.hs#L392-L425).
Before splitting a proof of builtin equality between projection chains
on distinct variables, expose a flexible eta record by an ordinary
record split. Prefer the longer chain. This keeps the other fields
available when a subsequent proof constrains a sibling projection.
For example, the associator compares the second field of a first
projection with the first field of a second projection.

Limit this choice to one through three projections on each side.
Require a relevant, unerased variable in this clause, still neutral
at its own slot, with a defined unsealed two-field eta record type.
A first experiment also expanded larger records. It changed the
failure of a cross-field equation in a record with a dependent third
field from an undecided split to a later body mismatch. Keep larger
records on their existing index refinement path.
The split substitutes the record constructor for the selected variable.
The equality pattern still has to check. Ordinary split checks, including the restriction on
repeated reflexivity under `--without-K`, remain in force.

[Argument tests](../../agda-oxide/semantics/elab/expressions/heads_test.ml) and
[clause tests](../../agda-oxide/semantics/elab/clauses/clauses_test.ml) include
both orientations of the associator, incomplete patterns, missing
proofs, unrelated values and records without eta.
[Measurements](../bench/history/2026_12_15_projected_equalities/README.md)
cover the complete module and the common prefix. Longer projections
and spines containing applications remain outside this rule.
