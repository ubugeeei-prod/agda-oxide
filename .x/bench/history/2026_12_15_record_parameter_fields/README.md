# Generalization of expanded record parameters

[Decision 1425](../../../decisions/1425_record_parameter_fields.md)

Agda 2.8.0 with `--no-libraries --double-check` and all four Ag2O
evaluators agree on the three source cases in the datatype test and
nine variants (seven positive, five negative altogether). The variants
include a dependent field, a no-eta record, an explicitly different
record, and a fixed constructor field. The original Ag2O build rejects
the inferred case.

Run the [single-job reference command](../2026_12_15_qualified_sections/README.md#replay)
on `Definition/Typed/Inversion.agda` with pinned OxCaml on Apple silicon.
The four fresh processes ran in before, after, after, before order
under `/usr/bin/time -lp`. Both builds printed identical output for
1,147 definitions.

| Build | User seconds | Instructions (billions) | Maximum RSS (bytes) |
| --- | --- | --- | --- |
| fb832f99 | 8.16, 10.09 | 77.688, 77.730 | 937738240, 940261376 |
| With record fields | 8.13, 9.60 | 77.693, 77.706 | 938885120, 938344448 |

Mean instruction counts differ by less than 0.02%. Timings overlap
under concurrent load. For a separate failing input use
`Definition/Typed/Decidable/Internal/Substitution.agda`. The first
diagnostic moves from line 202 to line 1171.
