# Infer universe levels in chains of instances

In Meta.Variadic, the first composition instance leaves a fresh
level in the join that indexes the next premise. Freezing it as
a generalized level rejects the composition law. Treat a level
join containing a still open nullary metavariable as open for
candidate search. Keep frozen atoms rigid. Charge each atom
visited during this check.

The pointwise implication instance in the same module needs the
universe of a predicate. For an explicit function from a rigid
variable to a small universe, use its inferred sort to constrain
the candidate's fresh level, as for a datatype carrier. Keep the
restriction to non-cumulative trials. Trial assignments still roll
back and selected candidates must pass ordinary checking.

Agda 2.8.0 and the checker accept the reduced composition law and
pointwise implication. Both reject a composition at the wrong
level and an implication checked one level too high. The latter
fails with a pending constraint here and a missing instance upstream.
The nested action at line 118 is a separate problem.
See [controls and replay](../bench/history/2026_12_19_variadic_levels/README.md).
