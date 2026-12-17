# Folding retained calls in readback needs memoized calls first

Status: rejected for now. The trial patches are not part of the tree.

agda-categories' remaining 17 failures share one cause. Implicit
arguments and stored types hold fully unfolded normal forms. In
`Category/Complete/Properties/SolutionSet` the implicit object
`equalizer.obj` is read back as the limit apex `(Com …).terminal.⊤.N`,
with up to a million nodes per solution. One 6-line equational chain
(`prop`) then allocates about 22 GB, the GC takes about 89% of samples,
and the module exhausts the step budget at about 4.5 GB peak RSS. Agda
keeps the unreduced term `equalizer.obj` and assigns the unreduced side
of an equation.

[Decision 2275](2275_unique_retained_calls.md) retains such calls in
unique mode but still reads them back unfolded, except in a meta solution
whose unfolded renaming exceeds 8,192 steps. On top of it we tried keeping
retained calls folded in readback:

- readback keeps `Def id spine` for a retained call (a scope flag, on by
  default), with opt-outs where shapes are read: with-abstraction,
  diagnostics, positivity, constructor types, index fields, pruning,
  interval comparison and metaprograms;
- `solve` offers the retained side of an equation first, and a projection
  of a retained call stays retained;
- termination builds its group before switching retention off, because
  the mention scan of a lone definition otherwise re-unfolds solutions.

With this, SolutionSet checks its 335 definitions in about 7 s with about
500 MB, and the other 16 failures stay within memory (2.4–5.5 GB) and
fail only on the step budget. The semantics, unify and eval suites pass
after the opt-outs above.

A sweep of the 485 agda-categories modules that check on main, on a
32-vCPU Testbox with 16 parallel checks, found 158 regressions, all step
budget exhaustion (for example `2-Category`, `Bicategory`,
`CartesianClosed`, `Category/Construction/Functors`).
`Category/Instance/One` went from 0.44 s to budget exhaustion. A folded
call is evaluated again on every use of the stored term, without the
sharing that the unfolded value had. Decision 2275 measured the same
effect at a smaller scale: always keeping the call cost agda-unimath's
`set-truncations` 35% more instructions.

The following variants did not remove the trade-off:

- folding only in meta solutions and binder telescopes (opt-in) leaves
  SolutionSet over budget;
- deciding by the size of the reduct, with a trial or a full read, either
  pays the full unfolded readback or loses the quotation engine's sharing
  on an aborted trial (One: 47 s at 256 nodes, 87 s at 4,096, 842 s at
  32,768);
- folding only calls whose arguments read back within 32 or 256 nodes
  keeps SolutionSet within budget, but One still takes 4.5–30 s and
  stdlib `Effect/Monad/Partiality` leaves a constraint unsolved.

Folding therefore pays only once evaluating a folded call reuses its
earlier result, as Agda's lazy reduction and call-by-need would. The
prerequisite is the memoized operand plan in
[decision 1353](1353_operand_type.md) (stage 4, `VThunk`), or a unique-mode
call cache keyed by the call's arguments and invalidated by meta solutions,
like the lossy-mode `Calls` cache. After that, rerun the 485-module sweep
and the 17 remaining modules before enabling folding.

The trial patches and measurements are kept with the session notes of
2026-12-16, not in the tree. The step budget stays shared across a file's
imports, as decisions 0093 and 0193 require. Raising it is not a remedy.

## First step: pending reducts

A value can now hold the reduct of a call as `VPending`, computed when it
is first forced. `force`, application and projection compute it, and keep
it in an `Atomic` cell only outside trials, without operand capture or
active rewriting, and while calls are retained. A mutable field would make
values nonportable. Nothing creates a pending call yet, so behaviour is
unchanged. A local trial that deferred every retained call kept
`Category/Instance/One` at 0.49 s with folding, against 4.5–30 s for
eager folding.

## Second step: deferred calls

An elaboration session that retains calls now defers a call to a
definition without pattern matching. The call evaluates to
`VCall (id, spine, VPending …)` without unfolding. Calls of projections
stay as before for instance keys and record checks, and so do calls whose
type ends in `Level`, whose arithmetic reads levels directly. A pending
reduct asks for its own call once through the scope's `undeferred` slot.
Each store and each fork has its own scope generation, and a kept reduct
is reused only by the generation that computed it. Without this, a
checkpoint resumed after an edit reused a reduct that another run had
computed (`check checkpoints / should show after every random edit`).
`Eval.observed` already sees through these calls, and three compact record
checks now observe their operands.

All native tests pass. On a 32-vCPU Testbox the 485 agda-categories
modules that checked before all still check, and `Diagram/Limit/Ran`
checks its 422 definitions in 84 s with 1.7 GB, where it exhausted the
step budget before. `Bicategory/Instance/EnrichedCats` now reports a
mismatch at 63:41 instead of exhausting the budget, so it still fails.
