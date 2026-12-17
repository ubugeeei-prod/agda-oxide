# Cubical rational poset and quoset

The [additional roots](additions.txt) raise the cumulative lower bound from
[1006](../2026_12_17_cubical_free_abelian_group/checked.txt) to [1008 of 1,257](checked.txt)
(80.19%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release a1495a202 checked each of the two instance files separately, including their imports of the [rational order](../2026_12_17_cubical_rational_order/README.md). Each defines one local instance in every mode.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
