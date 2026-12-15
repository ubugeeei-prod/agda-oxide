# 2159. Check nested absurd patterns when the body is absent

Kitcat's Core.Data.Irr eliminates an irrelevant empty argument by
matching on a constructor with an absurd field. Descend into parentheses
and applications only in ordinary bodyless clauses without with or
rewrite. Absence of the body decides the warning. Emptiness still
depends on the pattern checker.

Agda 2.8.0 with double checking and all four Ag2O modes accepted the
empty field and rejected an inhabited field, a missing body without an
absurd pattern and an absurd clause with a body under fatal warnings.
For the last case Ag2O refuses the undecided warning while Agda reports
it directly. The two checkers agree on rejection.

The [fixture measurements](../bench/history/2026_12_16_kan_and_pushouts/README.md)
also require [typed Kan comparisons](2158_kan_carrier_levels.md). The
partition proof in generalized_constraints.agda concerns the order and
rigidity of variables given the collected flags. It leaves the collection
of dependencies in OxCaml to the executable tests.
