# Matching implicit levels at declaration completion

[Decision 2337](../../../decisions/2337_lossy_level_pairs.md) addresses a
level equation in the last part of GradedRing.Base. The [controls](controls.tsv)
compare Agda 2.8.0 with --double-check and all four Agda Oxide evaluators.
See metas_function_sorts_test.ml for the reduced example. The ordered and
reversed witnesses (ok, revok) pass. Swapping the witness alone (bad)
fails, as does omitting lossy mode (default). The remaining cases fix the
second implicit level to i while leaving the first open (same), or repeat
i in the carrier while keeping the original result sort (dup). Diagnostic
classes can differ. At 31fc01795 both positive witnesses failed.

[Paired samples](runs.tsv) compare gf3 (31fc01795) and gm2 (this change)
on Apple M5 Pro, OxCaml 5.4.0+ox release. Run each file separately using
`ag2o check --jobs 1 --include . --diagnostics compact FILE` from Cubical
f92da774 with the default evaluator and /usr/bin/time -lp. Base denotes
Cubical/Algebra/Ring/Ideal/Base.agda, GroupPath denotes
Cubical/Algebra/Group/GroupPath.agda. The output matched for each input.
Mean user time changed by +0.08% and +0.45% respectively. Mean retired
instructions and maximum RSS each changed by less than 0.03%. Two samples
per build cannot resolve a speed change this small.
