# Replay settled path equations before checking overlap

In Cubical Mini's `Foundations/Path/Reasoning.agda`, the argument
`ap sym p＝refl` at 50:34 requires choosing between a global
incoherent instance and dependent path reversal. Checking reversal
initially postpones two equations. Waking the older equations
then fixes the path family. Both pending comparisons now read
`A = A`, but the trial still reported that it was waiting.

Agda 2.8.0's `checkCandidateForMeta` in
`src/full/Agda/TypeChecking/InstanceArguments.hs` considers whether
a candidate's new equations block on goal metavariables when deciding
if overlap resolution can run. Use a sufficient condition. When
checking Cubical instances with an incoherent candidate, retry the
trial's new equations after waking older ones made progress. Keep the
older queue outside this replay. Require every retried equation to
settle with unchanged assignment and metavariable counts.

Use the existing rollback on a mismatch, another postponed constraint
or changed counts. The original trial then keeps its waiting status.
Resource errors propagate. The ordinary ranking, final witness check,
backtracking search and generalized bound checks retain their rules.
Cases where a remaining equation depends only on a fresh metavariable
may still be more conservative than Agda.

The [queue model](../../agda-oxide/semantics/elab/constraints/instances_trials.agda)
proves how a solved prefix and the obligations in the saved suffix
reconstruct the original queue under an unchanged assignment. It also
recovers evidence for each part from the full queue. The implementation's
rollback and unifier are tested separately.

[Verification and costs](../bench/history/2026_12_16_path_trial_replay/README.md)
