# Invert a blocked call only through its single candidate clause

The unification lane is replacing constructor guessing with inversion: to
solve `f ?x ≟ v`, where `f ?x` waits for `?x`, pick the clause of `f`
whose body can have the head of `v`, and unify `?x` with that clause's
patterns. This record states the condition under which committing to a
clause loses no solution, and when the solution is unique.

## What Agda 2.8.0 does

From `Agda/TypeChecking/Injectivity.hs` at tag v2.8.0:

- `checkInjectivity` drops absurd clauses and requires at least one proper
  match. It maps each clause to the head of its body (`headSymbol`): a
  constructor, a datatype, record, or postulate name (`ConsHead`), `Pi`, a
  sort, or a bare pattern variable. Any other body, and any body at an
  irrelevant or `Prop` type, has `UnknownHead`.
- The map is from a head to a *list* of clauses, so heads need not be
  distinct. Only two or more `UnknownHead` clauses make the function
  `NotInjective`. Clauses with interval copatterns do so too.
- `invertFunction` takes the clauses for the head of `v` *together with*
  the `UnknownHead` clauses. No candidate is an error (`UnequalTerms`).
  Several candidates postpone the problem. One candidate is used: fresh
  metavariables stand for its pattern variables, the arguments are
  compared with the patterns, and the call is unfolded once. If it does
  not reduce, the metavariables are rolled back.

The documented rule, "headed by distinct constructors", is the sufficient
condition under which inversion never postpones.

## What is proved

Module `Injectivity` of
[`unify.agda`](../../agda-oxide/semantics/core/unify/unify.agda) models a
function as a list of clauses, each with a matching test, a body, and a
recorded head (`nothing` for an unknown head). `Fires cs x i v` says that
clause `i` is the first that matches `x` and returns `v`. `Valid` says a
clause's recorded head is the head of every result it returns.

- `fired-candidate`: the clause that fires for a solution is a candidate
  for the head of the result.
- `none`: with no candidate, the equation has no solution, so the error
  is sound.
- `commit`: with exactly one candidate, every solution fires it, so
  committing loses nothing. The remaining equation, the unfolded body
  against `v`, is still checked, as Agda does.
- `distinct-decides`: when every clause has a known head that no later
  clause shares, each head has at most one candidate, so inversion
  reports an error or commits.
- `unique`: with distinct heads and bodies that are injective on the
  arguments their clause matches, `f x ≡ v` has at most one solution.
- `Examples.f-solved`: for `f zero = a`, `f (suc n) = b`, every solution
  of `f ?x ≟ a` is zero.
- `Examples.g-two`: for `g zero = a`, `g (suc n) = a`, both clauses solve
  `g ?x ≟ a`, so committing to either would lose a solution.
- `Examples.h-candidates` and `h-second`: for `h zero = a`,
  `h (suc n) = k n` with `k n = a`, only the first clause records head
  `a`, but the second also solves `h ?x ≟ a`. Unknown-head clauses must
  be candidates.

## Evidence from pinned Agda

Pinned Agda 2.8.0, on `data Three : Set where a b c : Three`:

- accepts `refl : f _ ≡ a` for `f` above, solving `_ := zero`;
- leaves `_n` unsolved in `refl : f _ ≡ b`: it commits to `suc _n` but
  `n` is free;
- leaves `g _ = a` unsolved (two candidates);
- leaves `h _ = a` unsolved (the known clause and the unknown clause);
- rejects `refl : f _ ≡ c` with `UnequalTerms` (no candidate);
- rejects `refl : h' _ ≡ b` for `h' zero = a`, `h' (suc n) = k' n`,
  `k' _ = c`: the unknown clause is the only candidate, and its unfolded
  body `c` is not `b`.

agx at this commit rejects all six with an unsolved metavariable, so the
first is a completeness gap. agx inverts only addition
(`invert_successor_sum`). The spine comparison of two calls of the same
function (`constructor_headed`, `returns_distinct_head`) is the separate
`f us ≟ f vs` case of [record 0505](0505_stuck_spine_comparison.md).

## Scope

This is a specification proof about the model. It does not cover
`VarHead` clauses (a bare variable body, whose head is the head of the
corresponding argument), over-applied clauses, polarity and forced
arguments in comparing the arguments, `Prop` targets, the depth bound,
or cubical clauses. When the unification lane lands inversion, the six
programs above are the conformance cases to add.
