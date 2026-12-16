# Checking multiplication on the Cubical graded direct sum

The [additional roots](additions.txt) raise the cumulative lower bound from
[959](../2026_12_17_cubical_algebra_generators/checked.txt) to [960 of 1,257](checked.txt)
(76.37%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2335](../../../decisions/2335_clause_visits.md) changes
termination component discovery. All four modes checked 67 definitions.
The old path exceeded a local memory guard during tracing. No time ratio
is available for that run.

The [controls](controls.tsv) alternate sur5 (53a9e13eb) and tg11
(this implementation) in ABBA order. Base is Algebra/Ring/Ideal/Base
and GroupPath is Algebra/Group/GroupPath. Use the reference evaluator.
Output matched byte for byte. Mean user time changed by −8.73% and
−0.44%, retired instructions by −7.64% and +0.90%, and peak RSS by
+0.15% and +1.16% respectively. These are two samples per build on
a shared host. An [earlier trial](every_application.tsv) probed each
application after the threshold and charged each visit after the block
budget. It took 8.5% more instructions on GroupPath and exhausted the
budget when importing DirectSumHIT from GradedRing.Base.

For the [budget check](steps.tsv), run the same command on Grove.agda
from the new termination components test with 17 nested duplications.
All four modes accepted at the listed step count and reported Resource
one step below it. Agda 2.8.0 and all four modes rejected the variant
with a late recursive call for failed termination.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
