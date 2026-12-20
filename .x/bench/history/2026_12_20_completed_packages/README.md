# Replay all previously complete packages

The [accounting rule](../../../decisions/2896_completed_packages.md) gives **16 / 52** complete packages on the
pinned inventory. The [replay](verified.tsv) covers all 1,937 files
of those 16 with release build `74c8b70f05efa9d2989646c556a220add0e00f39`,
OxCaml 5.4.0+ox, executable SHA-256
`2a96a9831c0869d601f1a319a757a8cc3d7128998aa9482ea2f3dfd9b675c436`.

For each project, run `ag2o check` with the fixture include roots
and original pinned sources. Use ordered batches of up to 1,024 files.
For standard_library_classes and mech_type_theories, run each file
separately with one job and the reference evaluator. Both larger
aggregate runs hit the source byte budget and contribute no results.
No limit was raised. The digest covers the UTF-8 lines beginning with
`checked ` in inventory order, each terminated by LF. Every name and
the count of paths were compared with the inventory.

The [cumulative ledger](../2026_12_20_cubical_mini_pair_sections/README.md)
spans revisions and remains at 7,636 / 12,343 files. This measurement
does not reconfirm all partial packages. For example, all four
evaluators checked 953 definitions in TypeTopology's
`DomainTheory/IdealCompletion/Retracts.lagda`, but pinned Agda 2.8.0
with double checking failed variable generalization at
`Naturals/Order.lagda` line 59, including on a clean export with
`--no-libraries` and the manifest flags. Leave that path uncounted.
