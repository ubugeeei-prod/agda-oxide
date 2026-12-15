# Read size constraints in ℕ with ∞, where ∞ < ∞

The sized lane is implementing the size solver for `--sized-types`. This
record fixes the constraint language, states what the solver may accept,
and records where the semantics is known to break.

## Agda's sized types are not sound

Pinned Agda 2.8.0 rejects `{-# OPTIONS --safe --sized-types #-}` with
`SafeFlagPragma`. Sized types are not part of the safe fragment because
some combinations are known to be inconsistent. The model below shows
one root cause: Agda accepts `∞ : Size< ∞`, so `<` is not well-founded
at ∞, while termination by size decrease assumes it is. agx must not
present a sized-types check as a consistency guarantee.

## What is proved

Module `SizeConstraints` of
[`unify.agda`](../../agda-oxide/semantics/core/unify/unify.agda) reads sizes
as ℕ extended with ∞, with `↑ ∞ = ∞` (`ups`), and `a < b` as `↑ a ≤ b`.

- `∞<∞`: ∞ < ∞ holds, as Agda accepts.
- `∞-inaccessible`: ∞ is not accessible for `<`, so no well-founded
  induction over sizes can reach it.
- `finite-accessible`: every finite size is accessible.

A constraint `a ≼ b` relates two terms, each `↑ⁿ x` for a size variable
x or ∞. `Entails hyps c` holds when every assignment that satisfies the
hypotheses, such as the bound of `i : Size< j`, satisfies `c`. This is
the most the solver may accept.

- `i<j⇒i≤j`: from `i < j` it may accept `i ≤ j` (Size< j is a subtype
  of Size).
- `j≤i-rejected`: from `i < j` it must not accept `j ≤ i`. The
  assignment i = 0, j = 1 is a counterexample.
- `cycle-infinite`: `↑ x ≤ y` and `y ≤ x` force x = y = ∞. A cycle that
  adds a successor has no finite solution, so a solver that assigns ∞
  to the variables of such a cycle loses no solution. `cycle-solved`
  shows that ∞ does solve it.

Termination by size decrease ([0549](0549_size_decrease_in_termination.md))
counts `j : Size< i` as below `i` only when a constructor pattern or a
coinductive projection binds `j`. The model shows why the bound alone is
not enough and a constructor pattern is:

- `descends-forever`: the constant chain at ∞ descends at every step, so
  a plain argument `j : Size< i` admits a call chain that never ends.
- `values-accessible`: for sized natural numbers `SNat`, with `↑ ∞ = ∞`,
  every value at every size, ∞ included, is accessible for the immediate
  subterm order. A size bound by a `suc` pattern names the field, so a call
  at that size descends in a well-founded order where the sizes do not.
  `one-at-∞` is a value at ∞ whose predecessor is at ∞.

The coinductive-projection case is not modelled.

## Evidence from pinned Agda

With `{-# OPTIONS --sized-types #-}` and `Agda.Builtin.Size`, pinned Agda
2.8.0:

- accepts `below : Size< ∞; below = ∞`;
- accepts `smaller i = i : Size< (↑ i)`;
- rejects `self i = i : Size< i` with `UnequalTerms`. A variable may be
  finite, so this is the `j≤i-rejected` case;
- solves the size in `two : Nat _; two = suc (suc zero)` for a sized
  `Nat`;
- rejects `loop x = suc (loop x) : Nat ∞` with a termination error;
- rejects `wf i = acc (λ j → wf j)` for a sized accessibility predicate
  with `EmptyTypeOfSizes`, a guard against using a possibly empty
  `Size< i`.

agx reports `module not found: Agda.Builtin.Size` for all of them at
this commit, so none is wrongly accepted.

## Conformance after sized types landed

After [`0535_sized_types`](0535_sized_types.md), agx agrees with pinned
Agda on the first five programs above. The case "should relate sizes as
the size constraint model does" in
[`sizes_test.ml`](../../agda-oxide/semantics/elab/constraints/sizes_test.ml) checks
them.

Until 2b5c28e1, agx wrongly accepted one program that Agda rejects:
`wf i j = acc (wf j)` at `∀ i → (j : Size< i) → Acc j`, for
`data Acc (i : Size) : Set where acc : ((j : Size< i) → Acc j) → Acc i`.
Agda reports a termination error at `wf j`. agx accepted it, and with
`stuck (acc f) = stuck (f ∞)` at `Acc ∞ → ⊥` derived `⊥` from
`stuck (wf (↑ ∞) ∞)`. This is the `∞<∞` and `descends-forever` situation
of the model. Since [0549](0549_size_decrease_in_termination.md), agx
rejects it as Agda does: the rejected fixture
`.x/fixtures/owned/rejected/sizes/sized_bottom.agda` holds the `⊥`
derivation, and the model case in `sizes_test.ml` rejects `wf` and accepts
`div (suc n) m = suc (div (minus n m) m)`, whose decrease a `suc` pattern
binds. Pinned Agda 2.8.0 gives both verdicts.

## Scope

This is a specification proof about the model. It does not model size
metavariables and their solutions, the solver's choice among several
solutions, `Size<` as a type, the `EmptyTypeOfSizes` guard, or size
polarity and subtyping of sized datatypes. The entailment criterion is
semantic. Agda's solver decides a fragment of it, so it may reject
entailed constraints. It must not accept unentailed ones.
