# Resolve imported projection displays by record identity

Meta.Effect opens a separate record module for each effect. Its
projection displays refer to fields in the defining modules. Building
the original name with the importing module's prefix fails even when
the field and its instance-opened copy agree.

For an imported field, require the visible owner to be the original
record and check the fully qualified field name under that record.
Keep the existing copy, variable and cycle checks. Displays with
omitted indices and arbitrary record methods still use the local
rule. Renamed imports remain outside this change.

Agda 2.8.0 accepts a partial operator and a nullary field on the
imported record, and rejects an unbound argument on the right.
The regression also checks that an ordinary open cannot pass as
an instance-opened copy. The [package replay](../bench/history/2026_12_19_imported_displays/README.md)
covers the original re-exports under warnings as errors.
