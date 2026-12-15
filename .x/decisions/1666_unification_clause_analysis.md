# Separate argument variance and clause head analysis

Move polarity analysis, alias inspection, and nonvariant argument caching
to Unify_variance. Put the clause shape, result head, and pattern
freezing in Unify_clause_heads. Clause analysis uses the existing alias
and application head inspectors. Inversion and the judgment that chooses
when to use a clause remain in conversion.

The modules occupy 379 and 383 lines. Unify now occupies 5,986 lines.
The focused 252 native cases and their output matched the reference.
Agda 2.8.0 checked both colocated specifications. Alternating native
probes preserved the checksums, fuel consumption and allocation of
variance and inversion workloads.

[Measurements](../bench/history/2026_12_15_unify_clause_analysis/README.md)
