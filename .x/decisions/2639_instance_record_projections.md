# Infer the two levels of a projected record argument

Cubical Mini's `Map-Container` returns a class indexed by the
interpretation of a container. The universe join cannot determine the
position level by itself. Conversion exposes two equations instead.
The shapes agree and the positions agree at a fresh shape.

During a bound cubical search, inspect at most 32 new equations. Require
both fields of a two-field eta record with identical argument spines
and the same frozen or local receiver on the right. Compare the type of
the implicit argument with the receiver's type to determine its levels,
then compare the receivers. Use this in both the trial and the selected
application. The original equations still have to pass conversion.
Leave other telescopes, rewriting, operand capture and cumulativity
to ordinary search.

Agda 2.8.0 with `--double-check` and the release checker agree on the
generalized container, an explicit local container and rejection of
an interpretation with a second position argument. All four modes
check the eight definitions in `Data/Container/Instances/Map.agda`.
The substitution control took 0.0025 more user seconds on average and
245760 more bytes at peak. Concurrent work made wall times variable.

See the [control measurements](../bench/history/2026_12_19_instance_record_projections/README.md).
