# Compare instance witnesses at the goal type

Stdlib-classes supplies both `Dec-⊥` and `Dec-T` for an empty
proposition. Their proofs of negation are interchangeable because
a function into the standard library's empty eta record is unique.
Agda checks that equality at the instance goal type. Untyped conversion
can distinguish the proof closures by their bodies.

Keep ordinary conversion as the first check. When candidate matching
has settled and the goal contains no outstanding metavariables,
compare the witnesses at that goal using the same typed comparison
used for dependent arguments. The trial rolls back and requires an
equality independent of metavariable assignments. Existing overlap
and candidate-order rules continue to decide which answers are compared.

A dependent witness of an empty type with an irrelevant field agrees
with Agda 2.8.0 under `--double-check`. Giving the candidates different
Boolean fields makes the choice ambiguous. Making the field inside
the empty type relevant also leaves the choice ambiguous. The
[package and timing evidence](../bench/history/2026_12_15_typed_instance_witnesses/README.md)
records the original files and measurements.
