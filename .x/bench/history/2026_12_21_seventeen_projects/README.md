# Replay all seventeen complete projects

The [replay](verified.tsv) verified **2,483 of 2,483 files** across
17 complete projects in 341 successful invocations. The ordered
`checked` lines include each original path and definition count.
All 16 earlier digests match the [previous replay](../2026_12_21_complete_replay/verified.tsv).
The remaining digest matches the [Cubical Mini output](../2026_12_21_declaration_operands/replay.txt).
This adds no paths to package coverage.

Use the reference evaluator with compact diagnostics, pinned include
roots, ordinary package discovery and default budgets. Run the
standard library in batches of 1,024 and 163. Run each file of
standard_library_classes and mech_type_theories individually with
one job. Other groups use two jobs. For Cubical Mini follow the
[package generation steps](../2026_12_21_declaration_operands/README.md#full-replay).
All [546 input digests](../2026_12_21_declaration_operands/replay.sha256)
matched. Generated modules are dependencies only.

The OxCaml 5.4.0+ox release executable was built on f9a00febd with
the reflected argument change in 14a0487aa before the final
qualification of the clause type for lint. Its SHA-256 was
`eec9971fc916582c5aba442a46ba627bd36366a1b84fa3a90b4573c9b09f8016`.
This replay covers that binary. Later changes require separate
verification.
