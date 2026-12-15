# Infer a motive applied to nested record fields

For a motive applied to two nested projections, keep the whole record
variables in scope and drop an unused projected argument only after
checking both record owners, eta and relevance. A use of the same
field or the whole value prevents this pruning. An earlier step can
already have removed one source, so handle a single remaining field
too. Recheck the original equation after narrowing.

The nested example in [unify.agda](../../agda-oxide/semantics/core/unify/unify.agda)
proves its computed indices by reflexivity. All four modes checked the
1,024 definitions and Agda 2.8.0 accepted the file with safe double
checking. Same-field, whole-record and non-eta negative examples also
agreed. [Cardinality](../bench/history/2026_12_13_cardinality/README.md)
passes. A function type at the head of the result remains open.
