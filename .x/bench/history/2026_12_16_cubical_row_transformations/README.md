# Checking row transformations and finite matrices

The [additional roots](additions.txt) raise the cumulative lower bound from
[906](../2026_12_16_cubical_ideal_closure/checked.txt) to [909 of 1,257](checked.txt)
(72.32%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The matrix roots used 578addd10 plus d8254c878 and checked 55 and
255 definitions. The ideal entry point imports the checked ideal
implementation. It used 7b9650d05 with the path macro change in
525ab7240. The original Ideal.Base was also rechecked at 525ab7240 in all
four modes with the same 169 definitions. It is counted only once.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
