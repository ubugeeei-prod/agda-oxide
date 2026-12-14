# Profile GroupPath's lossy comparisons before changing them

`Cubical.Algebra.Group.GroupPath` (Cubical f92da774) blocks 409 modules
that import it. It enables `--lossy-unification`. The
[profile](../bench/history/2026_12_14_lossy_equal_spines/README.md) shows
where the steps go and why the first fix did not hold.

## Findings

- In `uaCompGroupEquiv`, every equation over one million steps comes from
  `Heads.plan` through `Session.unify`, `equate_types`, `lossy_compare`
  and `Unify.trial`. The seven equations on lines 153–158 cost 49.0 M
  steps, and the clause compilation as a whole cost about 48 M. A trial
  commits in every case but one. The same `uaGroup` subproblem recurs six
  times with identical value hashes. Each time, the image comparison that
  [`1085_lossy_unification`](1085_lossy_unification.md) runs after the spine
  comparison costs 568,000–672,000 steps.
- Before `uaCompGroupEquiv`, the imports and earlier declarations use
  54.5 M steps: 24.9 M in clauses, 18.2 M in termination and 11.4 M in
  final constraint solving. Together with `uaCompGroupEquiv` that already
  exceeds the default budget of 100 M steps.
- With a budget of 10⁹ steps, checking gets past `uaCompGroupEquiv` and
  spends more than seven minutes of CPU in `PropTrunc→Group`. A sample of
  that phase is dominated by evaluation (`project`, `apply`,
  `quote_elims`, `read_back`, `transport`) rather than by unification.

## The rejected change

Agda's `compareAs` stops at equal spines under `optFirstOrder` and does
not compare images. The candidate skipped the image comparison only when
the spine comparison assigned and created no metavariable, postponed
nothing, and the head had no nonvariant argument. It saved 16% of the
seven equations' steps and 2.1% of the whole file's instructions, but
`GroupPath` still exhausted the budget. In the differential,
`Cubical.Data.IterativeSets.Sum` changed from an exhausted budget to an
unsolved implicit argument at 56:19. Agda accepts the module. The skipped
comparison therefore still influences solving: retained images can carry
information that equal spines do not determine. The change was withdrawn.
Removing the image check entirely, as Agda does, saved 7.2% of the
instructions and also left the module exhausting the budget.

## Open questions

- Which retained images carry information that their spines do not
  determine. Implicit level arguments in `IterativeSets.Sum` are the
  first lead.
- What `PropTrunc→Group` evaluates. Its square composes `uaCompGroupEquiv`
  with `PropTrunc→Group-coh-coh`.
- Whether evaluating the arguments of a stuck call lazily would let
  conversion compare unevaluated forms first, as Agda's syntactic
  equality check does. The proof lane's `100000 * v ≡ 100000 * v` fails
  in the same way: ag2o reaches the depth limit (20,000) at a literal of
  10⁵, and 10⁴ costs 121 M instructions. Agda's weak-head evaluation
  stops at `v + 99999 * v`. The suspensions of
  [`1329_threaded_proof_operands`](1329_threaded_proof_operands.md) would
  give the same weak-head behaviour.
