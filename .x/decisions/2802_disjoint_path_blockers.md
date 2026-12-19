# 2802. Rank path reversal with independent blockers

Cubical Mini's transport of greatest lower bounds along an isomorphism
uses `sym (e .inv-o #ₚ _)`. Both a coherent path reversal and an
incoherent constant relation are in scope. The argument can act on
objects or order proofs. Waiting for that choice before ranking the
reversal left each search waiting on the other.

Agda 2.8.0's `checkCandidateForMeta` in
`src/full/Agda/TypeChecking/InstanceArguments.hs` permits overlap when
the comparison's blockers are disjoint from the original goal metas.
Snapshot up to sixteen distinct goal metas before trial assignments
for competing Cubical candidates with an incoherent alternative and
older equations. Inspect both sides of each new equation before waking
the older queue. A guarded equation, a shared meta, a lost queue suffix
or a larger goal keeps the previous conservative rules. Rewriting,
operand capture, bound and backtracking searches keep their own rules.

Only overlap ranking changes. Witness equality still requires its
original evidence. Commit rechecks the winner and all its equations.
The blocker check can still delay more searches than Agda because
it counts every meta on either side, including in rejected trials.

Agda and the release build accept the Boolean and unit actions in
the native regression. Both reject mismatched endpoints and removal
of the incoherence pragma. The previous checker delayed all four.
See the [package checks and control](../bench/history/2026_12_19_cubical_mini_bounds/README.md).

The [first CI run](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/50492349410)
failed the import audit on a local module open. Bind the two candidate
predicates explicitly. The import audit passed locally for the three
changed production modules with these bindings.
