# Cubical free group exports

The [additional roots](additions.txt) raise the cumulative lower bound from
[996](../2026_12_17_cubical_tensor_product/checked.txt) to [997 of 1,257](checked.txt)
(79.32%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The entry module re-exports the base construction and
[its properties](../2026_12_17_cubical_free_group_properties/README.md).
It declares no definitions of its own. Each process at e16e3dd59
checked the complete import closure. Importers of the entry module
are counted only after passing their own checks.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
