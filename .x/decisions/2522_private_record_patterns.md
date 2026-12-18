# Resolve record patterns against the scrutinee

A public function can return a private record. Its constructor is
absent from lexical lookup, even when another accessible record has
the same fields. Let a written record pattern use the concrete record
constructor selected by clause refinement. Named constructor patterns,
let binders and synonym declarations keep their scope requirements.
The normal split restrictions still apply, and field alignment checks
all supplied names against the selected telescope.

Agda 2.8.0 with double checking and the release checker accept a private
record result and reject a missing field and an abstract split. The
regression also checks computation, a competing visible record and
duplicate names. Patterns, binders, synonyms and elaboration tests
passed. MLTT.Completeness checks its 237 definitions.

See the [control measurements](../bench/history/2026_12_18_private_record_patterns/README.md).
