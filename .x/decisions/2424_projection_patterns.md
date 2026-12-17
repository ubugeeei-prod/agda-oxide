# Compare one field of a captured record in a rewrite pattern

Calf.Step's zero rule compares a cost with the zero field of the
module's cost monoid. The record has already been captured as an
earlier argument. For a single projection, verify the record type,
field index, projection identity and relevance before compiling the
comparison. Keep other projected variables unsupported.

Project the actual bound value and use the same conservative conversion
as a repeated variable at an unknown type. A blocked or undecidable
comparison retains the existing rewrite behavior. No new binding is made.

Agda 2.8.0 with --double-check and the native suite reduce a projected
variable and the corresponding literal field, and reject a different
literal. The native tests also check that a projection preceding its
binding stays unsupported. Calf.Step checks 99 definitions. See the
[control measurements](../bench/history/2026_12_18_projection_patterns/README.md).
