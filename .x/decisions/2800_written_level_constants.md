# Reject specialization of written universe levels

The negative control from [family result levels](2799_family_result_level.md)
reduces to `(Q : Set b) → F Q` in a section with `F : Set a → Set a`.
Agda 2.8.0 rejects this for a generalizable level `b`. The checker used
to identify it with the section level and omit it from the signature.

Check written level variables alongside the existing constructor checks.
Reject a fixed numeral or a bare local parameter. Leave inferred levels
of variable types available for specialization. This addresses direct
assignments and leaves general level expressions for separate analysis.

Double checking and the native regression reject both a distinct section
level and level zero. The original dependent composition probe now fails
as expected. Equality's `Modality.Basics` still reaches line 2262.
The controls ran under load. Substitution used 3.2% more mean CPU time
and Function-universe used 1.3% less. Mean instruction counts varied
by less than 0.1% on both inputs.

See the [control measurements](../bench/history/2026_12_19_written_level_constants/README.md).
