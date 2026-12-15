# 1547. Retain constructor evidence while checking an irrelevant result

PS-Lenses' `Domain/QList.agda` matches a pair inside
`Data.Irrelevant.Irrelevant` while defining an irrelevant projection.
The constructor telescope carries the field's rigid evidence beneath
an erased head. The clause checker previously passed that head to the
next pattern, which found no variable to split.

While checking an irrelevant result, keep that evidence variable as
the clause's alias for the constructor field. Require the original
field and the bound evidence variable to be irrelevant. Continue to
instantiate dependent constructor field types with the original
wrapped value. The alias can now take the ordinary constructor and
coverage checks.

Agda 2.8.0 and all four Ag2O modes accept the reduced pair match and
the exhaustive nested constructor match. Both reject a missing branch
and matching the same irrelevant field for a relevant result.
The [clause tests](../../agda-oxide/semantics/elab/clauses/clauses_test.ml)
cover those boundaries.

The original `QList` checks past line 31:20 and then reaches an
unresolved implicit argument on its second with-expression at
161:93. That module remains outside the
[PS-Lenses coverage total](../bench/history/2026_12_15_operator_copattern_operands/README.md).
The [replay and measurements](../bench/history/2026_12_15_irrelevant_field_patterns/README.md)
record the change in diagnostic and the common workloads.
