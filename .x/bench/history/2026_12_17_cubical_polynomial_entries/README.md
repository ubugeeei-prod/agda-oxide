# Checking integer notation and typevariate polynomial imports

The [additional roots](additions.txt) raise the cumulative lower bound from
[964](../2026_12_17_cubical_multivariate_quotient/checked.txt) to [967 of 1,257](checked.txt)
(76.93%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The integer notation module introduces 21 definitions. The two TypevariateHIT
entry points re-export the checked polynomial construction and add no local
definitions. The inventory counts source modules. The saved gc2 binary
matches 0b40338e6. No changes to the inputs, evaluator or budgets were needed.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
