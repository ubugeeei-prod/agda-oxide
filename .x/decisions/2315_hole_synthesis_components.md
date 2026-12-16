# 2315. Choose hole search components as Mimer does

Lane E7b. [2291](2291_checked_hole_synthesis.md) left ag2o's search behind
Agda's auto on Agda's own auto tests (27 against 32 of 38 goals), with
most of its 8 rechecks per goal spent on proposals the checker refused
and most of its 100,000 steps spent on projections. This record changes
which components the search tries and in which order it proposes them.
The filter that decides what an editor may offer is unchanged: only text
whose whole edited document checks is a fill.

## Decision

- A call of a definition whose clauses are being checked, or of the one
  around the goal, is proposed only when one of its arguments, after
  unification, is a variable the clause's patterns bind under a
  constructor. This is Mimer's `genRecCalls` (Agda 2.8.0,
  `src/full/Agda/Mimer/Mimer.hs`), which fills one argument with such a
  variable; ag2o accepts the variable at any argument, hidden ones
  included, and leaves the decision to the termination checker. Such a
  call costs 8, Mimer's `costRecCall`, instead of 20.
- `recursion.ml` reads the variables from the clause's left-hand side:
  it parses the document, takes the innermost clause before the goal
  (looking into modules, blocks, records and `where` declarations), and
  keeps the names inside a parenthesized or braced application. It keeps
  constructor names too; the search resolves names in the goal's context,
  where constructors are not bound, and reads each through its value, so
  a pattern variable that the elaborator binds as an alias resolves to the
  variable it stands for.
- After a candidate is complete the search retries the equations it
  postponed (`Unify.wake`). One that is now false refutes the candidate;
  one that still waits marks it unsettled, and unsettled candidates rank
  after settled ones. Most proposals the checker refused had an equation
  such as `?B (wit ?r) = Σ B (λ _ → A)` waiting.
- Record projections are no longer definitions that fit every goal.
  As in Mimer's `applyProjections`, they apply to locals: a local of a
  record type, or a function returning one once applied, yields a
  component for each field path at most three deep, at cost 3 plus 3 a
  projection. `synth_components.ml` finds the paths with placeholder
  arguments and the search applies them after the local's own arguments.
- A type whose result is a variable of the context has that variable as
  its key, distinct from a variable the type binds itself, which still fits
  every goal. A local of type `C` is no longer tried at a goal `A`.
- `synth.ml` passed 666 lines and is split: `synth_scope.ml` (names in
  scope and fresh binders), `synth_components.ml` (components and their
  costs) and `synth.ml` (the search).

## Rationale

The recursion filter removes most refused proposals (85 to 28 on the
benchmark); a call that passes no smaller variable cannot pass Agda's
termination checker unless it decreases through something the search does
not build, such as a projection or a `with` abstraction. Retrying
postponed equations removes all but two of the rest. Projections were the
largest cost: four projections of cost 3 fit every subgoal and each asked
for a record to project, so the search spent its steps on terms such as
`_∧_.fst (_∧_.snd (Σ.prf x))`. Restricting them to locals ends every search
within its bound on this benchmark, at 5.5–11 ms a goal instead of 79.

## Evidence

[Benchmark record](../bench/history/2026_12_16_hole_synthesis_components/README.md):
27 to 31 goals, against Agda's 32; ag2o fills three goals Agda does not.
`synth_test.ml` checks that a recursive call needs a smaller variable,
`recursion_test.ml` the variables read from left-hand sides,
`synth_components_test.ml` the projection components. `recursion.agda`
proves that every kept name is under a constructor and every variable under
one is kept; `synth_components.agda` that projection paths stay within
their depth; `synth.agda` that no recursive call is offered without a
smaller variable; `synth_scope.agda` that a fresh binder name is free.
`fill.agda`, the proof that only accepted proposals are published, still
describes `fill.ml`.

## Open questions

- A function whose type only becomes a function after unification, such
  as `eval σ e : ∥ α ⇒ β ∥`, is never applied to more arguments.
- Arguments of type `Set` that only later arguments determine, as in
  `∨-e A B C`, have no candidates, and solved arguments that are function
  types cannot be read back as text.
- Case splits, hints in `{! … !}`, and documents with an unrelated later
  error remain as in 2291.
