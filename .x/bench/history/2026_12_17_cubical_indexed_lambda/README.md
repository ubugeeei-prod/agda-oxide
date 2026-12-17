# Checking indexed cohomology proofs

The [additional roots](additions.txt) raise the cumulative lower bound from
[969](../2026_12_17_cubical_polynomial_notation_mod_two/checked.txt) to [971 of 1,257](checked.txt)
(77.25%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2347](../../../decisions/2347_indexed_lambda.md) lets the expected
result determine the carrier of a trailing lambda. Before this change the
Properties run was stopped externally for memory use during the check
of isOfHLevel↑∙∙. The four successful runs peaked below 1.1 GB. This
does not give a speed ratio for the incomplete baseline.

The [first controls](controls.tsv) and [repeat](repeat.tsv) alternate
0d6f64c2f (cd6) and the release with this change (pla1) in ABBA order,
using the same command in reference mode. Base denotes ZCohomology/Base
and GroupPath denotes Algebra/Group/GroupPath. Their output matched.
During concurrent checks mean wall time rose 0.72% and 7.82% respectively.
On repeat it fell 0.89% and rose 0.75%. Mean retired instruction changes
were within 0.03% in both rounds.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
