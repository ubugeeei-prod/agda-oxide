# Record field constraints on parameters

When a record parameter has an omitted type, a field can constrain the
parameter's type or universe. In stdlib-classes, the relation field in
`CommutativeMonoid c ℓ Carrier` needs the universe of `Carrier`. The later
fields fix that universe. In the baseline the relation field reached the
end of its own check while the universe was still open.

For a record with an unsolved header metavariable, settle field
constraints as each field is elaborated, then finish the group together.
The record checks the field group before it creates any projection or
constructor. Its header keeps the existing final check.

Agda 2.8.0 with `--double-check` agrees with the checker on the reduced
record and three controls. Removing the constraining field leaves an
unsolved universe, adding a conflicting level gives a type mismatch, and
an unrelated field hole leaves an unsolved metavariable. The
[package and timing evidence](../bench/history/2026_12_15_record_field_parameter_constraints/README.md)
records the original files and the measurements.
