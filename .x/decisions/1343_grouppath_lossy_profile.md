# Profile GroupPath's lossy comparisons and stop at equal spines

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

## Stop at equal spines

Agda's `compareAs` stops at equal spines under `optFirstOrder` and does
not compare images. `lossy_compare` now skips the image comparison when
the spine comparison assigned and created no metavariable, postponed
nothing, and the head has no nonvariant argument. In that case every
argument pair is convertible, so the images of the one function are
equal by congruence. Every other case keeps the image check of
[`1085_lossy_unification`](1085_lossy_unification.md).

The change saved 16% of the seven equations' steps and 2.1% of the
whole file's instructions. `GroupPath` still exhausts the budget.
Removing the image check in every case, as Agda does, saved 7.2% and
also left the module exhausting the budget. That variant changes which
solutions a trial commits to, so it is not adopted.

The first differential appeared to change `Cubical.Data.IterativeSets.Sum`.
The baseline exhausted the budget after 133.5 G instructions, and the
candidate reported an unsolved implicit argument at 56:19 after 33.1 G.
Agda accepts the module. The change was withdrawn while the cause was
open. Two checks then showed that the outcome itself had not changed:

- The baseline with budgets of 3·10⁸ and 10⁹ steps reports the same
  unsolved implicit argument at 56:19, after 195.2 G instructions. The
  candidate reaches the existing failure about six times sooner.
- A debug baseline printed every lossy comparison whose spines fitted
  without assigning anything but whose image comparison did not fit. It
  printed nothing in any of the 29 lossy modules outside `GroupPath`'s
  dependents, nor in `GroupPath` at the default budget. On this corpus
  the skipped comparison therefore never decided a result.

## Open questions

- Why `IterativeSets.Sum` leaves the implicit level of `El⁰ x ⊎ El⁰ y`
  unsolved where Agda solves it. This happens with or without the change.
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
