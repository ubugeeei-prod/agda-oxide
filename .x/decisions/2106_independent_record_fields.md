# Infer an independent variable beside a reconstructed record

The [rule for redundant projections](1932_redundant_projected_record_arguments.md)
defers inversion of a record built entirely from fields of earlier
arguments. In `?m p (fst p , snd p) = fst p`, two different parameters
could supply the result. Committing to one too soon can break the dependent
family in TypeTopology's `UF/Pullback.lagda`.

In `?m p q (fst p , snd p) = fst q`, the choice of where to read
`p` cannot change the result. The [pattern renamer](../../agda-oxide/semantics/core/rename/rename.ml)
passes the source variable of a bare rigid result or one projection
to [inversion](../../agda-oxide/semantics/core/rename/rename_inverse.ml).
A reused field is independent only for a single projection of a
different variable. Keep the original checks on eta, field relevance,
saturation, scope and repeated variables. Inversion without a known
result retains the previous behavior.

The [Agda example](../../agda-oxide/semantics/core/rename/rename_inverse.agda)
infers the motive from a witness at the reconstructed pair. Agda 2.8.0
with `--no-libraries --double-check` and all four Ag2O evaluators check
the six definitions. Changing only the result signature from
`F (fst q)` to `F (fst p)` fails at 33:12 in all five checks.
The [native test](../../agda-oxide/semantics/core/unify/unify_metavariables_test.ml)
also rejects an out-of-scope variable and leaves both ambiguous results
unsolved.

The full Cubical `HITs/SmashProduct/Base.agda` checks 197 definitions
again. This restores a previously counted result. The dependent
`Pentagon.agda` still exhausts the default budget and
`Experiments/ZCohomologyOld/Properties.agda` reaches the existing
[transport problem](1285_literal_walls.md) at 206:34. Whether deeper
projections justify a similar independence check remains open.

[Replays and cost comparison](../bench/history/2026_12_16_independent_record_fields/README.md)
