# 2291. Synthesize hole fills by search and offer only checked text

Owner goal, 2026-12-16: editor integration far beyond Lean's, including
proof synthesis for holes. This record covers the offline search and the
filter that decides what an editor may offer. The LSP commands and the
optional language-model suggester build on it.

## Decision

- The search is `agda-oxide/prove/synth.ml`, beside the existing bounded
  introduction search in `prove.ml`. It needs the elaborator's goal state
  (the kernel signature, the typed context, unification with rollback), so
  it is Agda-specific and stays out of `lib/`. `prove` is the component
  AGENTS.md names for proof assistance.
- It follows Agda 2.8.0's Mimer (`src/full/Agda/Mimer/Mimer.hs`): every
  component has Mimer's default cost (local 3, constructor 3, record
  constructor 3, projection 3, definition 10, visible argument 10, hidden
  argument 1), and the search deepens a cost bound by 10 up to 60. Mimer
  refines the cheapest branch first; the deepening bound gives the same
  order of results with backtracking through `Unify.trial` instead of
  saved checker states.
- Components: local variables, constructors of the goal's datatype, a
  record constructor (rendered as `record { … }` when it has no name in
  scope), definitions in scope whose result type has the goal's head,
  definitions whose result is one of their own variables at cost 20,
  function introduction, and `λ ()` for a datatype without constructors.
  A definition whose clauses are still being checked (the one around the
  goal and its mutual block) costs 30 more, so recursive calls come last.
  Mimer by default uses no definitions besides recursive calls; the editor
  goal asks for lemmas, and the cost keeps them behind locals.
- The search builds source expressions (`synth_expr.ml`), not core terms.
  Each component is applied to fresh metavariables and its result type is
  unified with the goal inside a rolled-back trial, so unification prunes
  the candidates but never decides them.
- `fill.ml` decides. It checks the document once with a `solve` hook that
  runs the search at the target goal and abandons the check by raising, so
  nothing after the goal is checked. It then splices each candidate's text
  (parenthesized unless the goal is a whole right-hand side or the whole of
  a parenthesized expression) and checks the whole document again. Only an
  edited document that `Check.run` accepts yields a fill. At most 8
  candidates are checked by default.
- During both checks every other goal is a new opaque constant of its type,
  applied to its context. Agda treats other interaction points as
  metavariables a fill cannot rely on; a constant is rigid and equal only
  to itself, so `refl : a ≡ b` is refused when `a` and `b` are two goals.
  `Term.erased`, which the kernel accepts at any type and which equals
  itself, would accept it.
- The elaborator's `Session.goal` now carries the scope at the goal, which
  the search needs to name definitions and constructors.

## Rationale

The checker is the only judge of a fill: a core term the search believes
well typed can still render to text that resolves differently, misses an
implicit argument Agda cannot infer, fails termination, or breaks a later
declaration. Checking the rendered text in place covers all of these. The
cost is one document check per candidate; the search check stops at the
goal.

## Evidence

`fill_test.ml` checks fills for identity, locals before constructors, a
lemma (`sym p` for `m ≡ n`), a record from projections of a local,
`λ ()`, parenthesization in argument position, an uninhabited goal, two
open goals that must stay distinct, a goal after earlier goals, recursive
calls refused by the termination checker, both budgets, and goal listing.
`fill.agda` proves that the filter publishes only accepted candidates, in
the search's order, after at most the recheck budget of checks.

## Open questions

- Case splitting is not a component. Mimer has none either; Agsy had
  clause-level splits. A pattern-matching lambda candidate is possible.
- A document with an unrelated error after the goal yields no fills,
  because the whole edited document must check. Agda loads no goals at all
  in that case.
- Hints written in `{! … !}` are ignored; Mimer reads them as extra
  definitions.
