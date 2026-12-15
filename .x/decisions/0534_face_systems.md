# Glue a system of partial elements only when its branches agree on overlaps

The cubical lane is adding `IsOne`, `Partial`, and `PathP`. agx stops at
`BUILTIN ISONE` with "unsupported: builtin ISONE" at this commit. This
record states the face-constraint semantics that systems and path
endpoints must follow, so the implementation can be checked against it.

## What is proved

Module `FaceSystems` of
[`eval.agda`](../../agda-oxide/semantics/core/eval/eval.agda) places each
interval variable of a point at 0, at 1, or strictly inside. A face
formula built from `i = 0`, `i = 1`, `∧`, and `∨` holds at some points.
`T` plays the role of `IsOne`: any two proofs are equal by eta. A
`Partial φ A` gives a value at each point where φ holds. A system is a
list of branches `φ ↦ u`. `Coherent` says every two branches agree
where both faces hold. `glue` takes the first branch whose face holds,
which defines an element on the disjunction of the faces.

- `restricts`: a coherent system's glued element equals each branch on
  that branch's face, whichever branch `glue` chose. This is the
  condition for a system to define one partial element.
- `corner-incoherent` and `corner-first`: `[i = 1 ↦ true, j = 1 ↦ false]`
  is not coherent, and at i = j = 1 the glued element can match only
  one branch.
- `disjoint-agree` and `ends-apart`: branches on disjoint faces always
  agree, and `i = 0` and `i = 1` are disjoint.
- `boundary-coherent`: the boundary `[i = 0 ↦ a, i = 1 ↦ b]` of a path is
  coherent for every a and b.
- `path-boundary`: for a path with endpoints a and b, applying the path
  on the boundary of i gives the glued boundary system. A neutral path
  applied to `i0` reduces to its endpoint, and a path lambda is checked
  against its endpoints. The two rules agree.

## Evidence from pinned Agda

With `--cubical --safe`, `Agda.Primitive.Cubical`, and
`Agda.Builtin.Cubical.Path`, pinned Agda 2.8.0:

- accepts `ends i (i = i0) = true; ends i (i = i1) = false` at
  `Partial (i ∨ ~ i) Bool` (disjoint faces);
- rejects `corner i j (i = i1) = true; corner i j (j = i1) = false` at
  `Partial (i ∨ j) Bool` with `UnequalTerms` (`true != false`);
- accepts the same system with `true` in both branches;
- rejects `half i (i = i0) = true` at `Partial (i ∨ ~ i) Bool`, which
  leaves the face `i = 1` uncovered;
- accepts `λ _ → true : PathP (λ _ → Bool) (p i0) true` for
  `p : PathP (λ _ → Bool) true false`, so `p i0` reduces to `true`;
- rejects `λ i → true : PathP (λ _ → Bool) true false` with
  `UnequalTerms`.

agx reports "unsupported: builtin ISONE" for all six at this commit.
When `Agda.Primitive.Cubical` loads, these are the conformance cases to
add.

## Divergence found while checking the proof

agx accepts a recursive call that Agda leaves with an unsolved
constraint. In `lookup-agree`, omitting `{c = c}` from the recursive
call leaves `holds p ?c.face = holds p (face c)` in Agda 2.8.0, while
agx solves it. The proof passes the argument explicitly, so both
checkers accept it. The divergence is reported to the main lane.

## Systems as clauses, the `primPOr` chain, and path application

The cubical lane asked for four lemmas about its representation: a system
`λ { ψ₁ → t₁ ; … }` whose faces are conjunctions of literals `x = i0` and
`x = i1`, agreement checked on every pair of clauses whose combined
literals are consistent, the value `primPOr ψ₁ (ψ₂ ∨ …) (λ _ → t₁) rest`,
the face-wise comparison of an unapplied `primPOr`, and `p @ r` reducing
to the endpoints of p's type. Module `FaceClauses` of
[`eval.agda`](../../agda-oxide/semantics/core/eval/eval.agda) proves the first
three over `FaceSystems`, and module `PathEndpoints` the fourth.

- `checked-coherent`: if every pair of clauses whose combined literals are
  consistent has bodies equal at every point satisfying those literals,
  the system is `Coherent`, so `restricts` applies to it.
  `sat-consistent` shows why the inconsistent pairs may be skipped: a
  conjunction that holds anywhere is consistent.
- `por-φ1`, `por-φ0`, `por-ψ0`, `por-ψ1`: `por`, `primPOr` read at a
  point, follows the four reductions `u` at `i = i1`, `v` at `i = i0`, `u`
  at `j = i0`, and `v` at `j = i1`. The last needs u and v to agree where
  both faces hold, which the clause check provides.
- `chain-glue`: the right-nested chain equals `glue` on the same branches,
  at every point and for every pair of face proofs.
- `dnf-sound` and `dnf-complete`: a face holds at a point exactly when one
  conjunction of its normal form does. Atoms are literals on variables,
  which is what makes the normal form exact.
- `facewise-sound`: if `w` agrees with u under every consistent
  conjunction of φ's normal form, and with v under every one of ψ's, then
  `w` equals `por φ ψ u v` as a partial element. `facewise-complete`: the
  converse, given that u and v agree on the overlap.
- `commute`: for well-formed terms, reducing `@` and then substituting an
  endpoint for an interval variable denotes the same value as substituting
  first. Well-formed asks that every application's path meet its
  endpoints (the boundary check of a path lambda, or the typing of a path
  variable) and that the argument's variable not be captured. `sub-val`
  and `sub-line` show that substitution is updating the environment, and
  `red-sound` that a step keeps the denotation. Module `Unchecked` gives
  the counterexample without the boundary check: `(λ k → false) @ n` at a
  path from true to false gives `true` when `n := i0` is substituted first
  and `false` when the beta step comes first.

Scope: bodies are modeled by their values at points, so "convertible
under the combined assignment" is read as "equal at every point that
satisfies it", and conversion is read as equal denotation. Path terms are
first-order with named interval variables; the model omits types, levels,
dependent lines, functions waiting for their interval argument, `hcomp`,
`transp`, and `Glue`. These are specification proofs about the models,
not refinement proofs of the cubical implementation.

While checking these proofs, agx rejected `g y ≡ g z` for `y z : ⊤` of
`Agda.Builtin.Unit`, which pinned Agda 2.8.0 accepts by eta for the unit
record. `T-unique` matches both proofs as `tt` so both checkers accept it.
The divergence is reported to the main lane.

## Scope

This is a specification proof about the model. It does not model the De
Morgan structure of face formulas (`~`, see the `IntervalConversion`
module of `unify.agda`), whether the face lattice is determined by these
points, coverage of systems beyond the disjunction of their faces,
`hcomp`, `transp`, or `Glue`, or dependent `PathP` lines.
