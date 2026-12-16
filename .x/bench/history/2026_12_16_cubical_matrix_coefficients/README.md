# Checking matrix coefficients and free algebras

The [additional roots](additions.txt) raise the cumulative lower bound from
[900](../2026_12_16_cubical_big_ops/checked.txt) to [903 of 1,257](checked.txt)
(71.84%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The solver entry point used 15ee6a045 plus 882e4f76f. It imports the
solver implementation and exports its macro without introducing any new
definitions. It does not exercise a solver invocation. Matrix coefficients
and free algebras used 578addd10 plus the call bucket change in d8254c878.
The checker reported 182 and 41 definitions respectively in every mode.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
