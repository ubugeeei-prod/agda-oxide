# Checking finite sums and matrices

The [additional roots](additions.txt) raise the cumulative lower bound from
[896](../2026_12_16_cubical_unit_maps/checked.txt) to [900 of 1,257](checked.txt)
(71.60%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Solver and Reflection used 15ee6a045 with the record prefix fix in
882e4f76f. Checking the definitions of the tactic is separate from invoking
it in an ideal closure proof. The latter remains open.
BigOps and Matrix used 578addd10 with the global bucket fix in d8254c878
(decision 2316). All modes used the default budget, including BigOps.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
