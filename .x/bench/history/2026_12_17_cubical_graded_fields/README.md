# Checking Cubical graded rings and their polynomial instance

The [additional roots](additions.txt) raise the cumulative lower bound from
[960](../2026_12_17_cubical_graded_product/checked.txt) to [962 of 1,257](checked.txt)
(76.53%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2338](../../../decisions/2338_record_builder_occurrences.md)
keeps an earlier builder compact during positivity checking. All four
evaluators checked 56 definitions in GradedRing.Base and 48 in
GradedRing.Instances.Polynomials. Earlier tracing of Base crossed a
local memory guard, so there is no before/after elapsed ratio.

The [small controls](controls.tsv) record verdicts from Agda 2.8.0
with --double-check and four Agda Oxide modes. Step columns are minimum
reference budgets, with Resource at one less. The tree case is the new
test in positivity_datatypes_test.ml. Treebad changes the packed type
to A → ⊤. Plain omits the tree and tag and reads the type directly.
Neg negates the parameter in make, nread in read, and ignore drops a
negative input by returning unit. Mutual and m2 pass R A → ⊤ and R A
respectively to make inside an inductive R. All four negative cases
failed strict positivity in both checkers. Small calls can take 20–23
more steps, while the tree case drops from 8,536 to 538.

[Paired samples](runs.tsv) alternate gm2 (db77309ce) and gc2 (this
change) in ABBA order with the reference evaluator. Deep uses 17
iterations instead of 12. Its mean retired instructions fell 47.95%
and peak RSS fell 31.86%. The clock resolution is coarse for that run.
Base denotes Algebra/Ring/Ideal/Base and GroupPath denotes
Algebra/Group/GroupPath. Mean user time changed by −9.62% and +0.68%,
mean retired instructions by −0.03% and −0.02%, and mean peak RSS
by +0.39% and −0.05%. Output matched for each pair. These shared-host
samples do not establish a general speedup.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
