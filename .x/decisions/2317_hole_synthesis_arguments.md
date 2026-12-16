# 2317. Search type arguments, hints and computed function types

Lane E7b, after [2315](2315_hole_synthesis_components.md). The search
filled 31 of the 38 goals of Agda's auto tests; each goal it missed had a
shape the search could not build at all, not one it ran out of steps on.
The filter that decides what an editor may offer is unchanged: only text
whose whole edited document checks is a fill.

## Decision

- Explicit arguments whose type is a sort are solved after the other
  arguments of the same component, which usually determine them by
  unification (`∨-e A B C x h₁ h₂`). One still open is searched among the
  locals whose type is a sort. Arguments are rendered in source order.
- A solved argument that is a function type is read back as text
  (`A ∨ (A → ⊥)`), named only when the codomain depends on it.
- At a goal of a function type, a local of a function type is tried as is
  at the cost of a local, before the lambda that would only expand it. A
  local whose type is still an unsolved metavariable, a variable such a
  lambda bound, fits every goal.
- The words in a goal `{! … !}` are hints, as for Agda's auto, except its
  options `-c`, `-l`, `-m`, `-u`, `-t TIME` and `-s N`. A hinted
  definition costs no more than one whose result has the goal's head.
- A component whose result type is a call its clauses do not reduce yet,
  such as `∥ a ∥` at an unsolved `a`, solves its arguments first; then its
  result type is computed again, applied to further arguments while it is
  a function type, and only then unified with the goal
  (`eval σ e (eval σ e₁)`).
- Proposals are eta-contracted and operators applied to all their holes
  are written in mixfix form (`f x ∷ map f xs`), as Agda prints them.
  Contraction keeps the type (functions have eta) and the checker sees the
  text it would offer.

## Rationale

Each item adds the goals in the [benchmark
record](../bench/history/2026_12_16_hole_synthesis_arguments/README.md):
37 of 38, against 32 for Agda's auto, and every goal Agda fills. Deferring
type arguments instead of searching every type for them keeps the
branching where it was: only arguments no other argument determined are
searched, and only among type variables. A component with a stuck result
loses the pruning that unifying with the goal first would give, so only
such components wait. Hints follow Mimer's `optExplicitHints`.

## Evidence

The testbox measured 285–291 ms for the 38 goals, 7.6 ms a goal.
`fill_test.ml` checks hints and a recursive call applied to what its
computed type takes; `synth_test.ml` checks type arguments solved after the
arguments that determine them; `synth_expr_test.ml` mixfix operators,
function types and eta contraction. `synth_expr.agda` proves that
contraction never makes a candidate larger, so it never ranks behind its
expansion.

## Open questions

- `h6` needs a case split on a variable and then on a pattern variable.
  The search has no split; the language server's case split could provide
  one before the search runs on each new clause.
- A document whose later declarations do not check yields no fills.
