# 2332. Compare a retained fold with its wrapper during lossy inference

Cubical f92da774 Algebra.CommRing.BinomialThm line 75 checks
`sym (∑Split _ _)`. The abstract length blocks one fold on a variable.
The other fold waits for the length to be inferred. Both images are
applications of foldrFin, but one retained head is ∑. Comparing retained
names alone misses the opportunity to infer the length and the vectors.

Only align different retained heads in lossy mode, when one names the
common blocked function. Require an application on each side, checked
clauses, one rigid blocker and one meta blocker. Keep the exclusions for
rewriting, operand capture and projection-like definitions. No additional
unfolding is needed. Pass the aligned calls to the existing transactional
spine comparison. If it assigns anything, the blocked images must still
compare without solving. A delayed comparison rolls the trial back. Keep
the original values for fallback and postponement.

The fold regression failed on 584c7528b. Agda 2.8.0 and the four release
modes agree on 11 small inputs, including the reverse orientation, omitted
lossy mode, exchanged summands and incompatible endpoints. The reflexivity
example takes 538 steps. Two versions of the sum split take 695 and 655.
All three exhaust the budget one step earlier in every mode. The core,
elaboration and upstream fixture aliases passed 3,106 cases across 698
reports. See the [package checks and controls](../bench/history/2026_12_17_cubical_binomial/README.md).

The next failure in FGIdeal at line 466 is a macro inspecting a withheld
term. This change does not alter reflection or infer arbitrary aliases of
unrelated blocked functions.
