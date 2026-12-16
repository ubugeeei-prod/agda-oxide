# Checking ideal closure with reflected ring proofs

The [additional roots](additions.txt) raise the cumulative lower bound from
[903](../2026_12_16_cubical_matrix_coefficients/checked.txt) to [906 of 1,257](checked.txt)
(72.08%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The polynomial universal property and unit module used 578addd10 plus
the bucket change in d8254c878. The ideal proof used 7b9650d05 plus the
operand planner fix in 525ab7240. Both uses of `solve!` in the original
source ran as part of checking its 169 definitions. Decision 2320 records
the isolated endpoint controls.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
