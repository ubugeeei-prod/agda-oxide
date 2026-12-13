# Bind record patterns in local lets

Recognize record patterns on the left side of local bindings. A pattern
can name selected fields. Enforce linearity within that pattern and let
a later pattern shadow earlier names. Introduce the expected hidden
argument before checking a record binding so the implicit application of
the record can depend on that argument. Keep the projection checks for
eta, relevance, repeated fields and unsolved goals.

Agda 2.8.0 double-checked Equality's Prelude, Logical-equivalence and Dec
with the project flags. The original Logical-equivalence passed in all
four modes. The [package sweep](../bench/history/2026_12_13_library_inputs/README.md#follow-up)
also checks Dec.
