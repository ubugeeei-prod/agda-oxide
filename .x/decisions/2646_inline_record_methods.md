# Project completed methods from inline record constructors

Cubical Mini packages a container and a polymorphic equivalence in a
non-eta record. The checked fields include inferred universe levels,
an earlier definition and an abstraction forwarding to a checked method.

Keep these fields behind the existing projection helpers. A named call
must refer to an earlier unsealed definition outside the pending and
current groups. Exclude projections, primitive functions and constructor
heads. Accept only simple arguments, including solved levels and context
projections consuming precisely their argument spine. Reuse the original
syntax. More complex field bodies still need termination and nested
constructor analysis.

The [specification](../../agda-oxide/semantics/elab/clauses/definition_inline.agda)
computes through the polymorphic field. Agda 2.8.0 with `--double-check`
and the release checker accept it. Both reject the small record's whole
constructor equality and the mutual recursion example. The latter
reports an unsupported translation here and a termination failure
upstream. The native tests also preserve the fatal exact split warning.

The release definitions, declarations, clauses and pragma tests passed.
The Maybe and inductive vector instances check in all four modes with
the [upstream generated imports](../bench/history/2026_12_19_cubical_mini_container/README.md).
Substitution used 0.0200 more mean user seconds and 131072 more bytes at
peak. Fibration used 49152 more bytes at peak.

See the [control measurements](../bench/history/2026_12_19_inline_record_methods/README.md).
