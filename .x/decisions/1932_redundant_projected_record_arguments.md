# Defer inversion of redundant reconstructed records

A constructor argument can reconstruct a record entirely from projections
of variables already supplied to the metavariable. Treating that
argument as an invertible pattern could fix a dependent family to the
projection of the earlier variable before checking the expression that
determines the family. Defer inversion when reading the record fields
reuses an earlier variable and adds no coordinate. Retain the inverse
when another field contributes an independent coordinate, as in the
[refined record match](0639_fields_determined_by_a_refined_record_variable.md).
A fieldless record still contributes no coordinate.

The [rename specification and dependent-family example](../../agda-oxide/semantics/core/rename/rename.agda)
check with pinned Agda 2.8.0 and all four Ag2O modes. The native
renamer, unifier and meta suites pass their 27, 253 and 105 cases,
plus the separate level differential case. The HIR witnesses for the
rename specification still appear in the source conformance command.

The original `UF/Pullback.lagda` previously reached a typing error
at line 159 after the [binder change](1931_nested_binder_aliases.md).
It now checks 71 definitions with identical output in all four modes.
The [lambda substitution](../bench/history/2026_12_15_type_topology_substitution/additions.txt)
and [interval](../bench/history/2026_12_15_type_topology_nested_aliases/additions.txt)
controls retain their reference output. The original stdlib
`Data/Container/Relation/Binary/Pointwise/Properties.agda` still checks
four definitions with the default limit.

Replay the [pinned TypeTopology commands](1930_type_topology_substitution.md)
with the original `UF/Pullback.lagda`. Agda 2.8.0 checked it and its
imports from a clean export of pin `db9692d2733ffa5dca6256b6ad35e61cc53ccce3`
with the manifest flags, `--no-libraries --ignore-interfaces
--double-check` and the export's `source` include directory. The Ag2O
binary from `11f5c1dd5` with this change had SHA-256
`ada4a817fa6fdc675056be21dc9949e146ffd37317ba76df70d723e22299f88a`.
See the [verified addition](../bench/history/2026_12_15_type_topology_pullback/additions.txt)
and [replay records](../bench/history/2026_12_15_type_topology_pullback/replay.tsv).
