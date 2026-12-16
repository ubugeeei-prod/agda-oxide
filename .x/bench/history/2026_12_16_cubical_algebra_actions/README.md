# Checking the commutative algebra action

The [additional roots](additions.txt) raise the cumulative lower bound from
[884](../2026_12_16_cubical_algebra_quotients/checked.txt) to [889 of 1,257](checked.txt)
(70.72%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Four modules used the checker from `021553823` (decision 2310).
`Cubical/Algebra/CommAlgebra/Base.agda` used the same checker plus
the anonymous definition fix from `882e4f76f` (decision 2312), before
the concurrent goal display changes. Its 234 definitions now check
through the record instance and the corresponding let expression.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
