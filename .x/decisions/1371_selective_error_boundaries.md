# Design: selective error handling without a View layout change

Status: proposed, not implemented.

`catch` handles every error name. The owner's design asks for typed error
sets, so a component should also be able to handle the network errors of a
profile and let a `remote` error reach an outer boundary. The coordinator
asked for a design that keeps the View layout of
[decision 1356](1356_ui_core_erased_indices.md). Error rows are those of
[decision 1369](1369_typed_error_rows.md).

## Why `catch` alone cannot select

A selective boundary must decide at run time whether a failure shows its
fallback or passes on, so it needs the handled names at run time. `catch`
has the run-time fields `{p} fallback content`. Rows are erased, so a
refinement of its type cannot carry the names. The fallback is a view and
never sees the failure. Selecting by name therefore needs either a new
field or constructor in `View`, which is a layout change, or handling the
error where it arises: in the task.

## Proposal

Handle a named error inside the task, turn it into data, and show that data
with views that already exist. `catch` stays the catch-all for whatever
remains.

1. **Row arithmetic** (erased, `ui.availability`): `φ ∖ e` clears the flag
   of `e`. It computes field by field, like `_∪_`.
2. **A task operation** (`ui.core`, a new `Op` constructor at the end):

   ```agda
   attempt-task : ∀ {@0 ψ} {A} (e : ErrorName) → Task (only e ∪ ψ) A →
     Op R (task ψ) (Either String A)
   try : ∀ {@0 ψ} {A} (e : ErrorName) → Task (only e ∪ ψ) A → Task ψ (Either String A)
   ```

   `try network (fetch-user n)` has row `never`: a network failure becomes
   `left message`, and any other name still fails the task. The run-time
   fields are `{A} e task`. `View`, `Signal` and every row-free constructor
   keep their layouts. `Op` gains one tag after the existing ones. The table
   of 1356 does not list `Op`, but a lane that runs tasks must interpret
   the new operation.
3. **A view combinator** (a library function, no constructor):

   ```agda
   handled : ∀ {R p q r ε φ ψ k A} → Signal R p ε (Either String A) →
     (String → View R q φ k) → (A → View R r ψ k) → View R … k
   ```

   It is built from `switch` on whether the signal holds `left`, and two
   `each` over the zero or one values on either side. Markup could spell
   it `<Handle error={…} value={…}>` and desugar to the function, as
   `<Suspense>` desugars to `suspense`.
4. **Semantics.** `ui.ssr`'s `run-task` runs `attempt-task e t`. A failure
   named `e` gives `value (left message)`, and any other failure stays a
   failure. `fetching-honest` extends: after `try`, the remaining failures
   are named in `ψ`. `stream-within` needs no change, because the row of
   `async` already reflects the task's narrower row.

Example: `async (observe user-id) (λ n → try network (fetch-user n))` has
row `never`. The profile needs a Suspense boundary but no error boundary.
`handled` shows "offline" for a `left` and the profile for a `right`.

## What this does not give

- **A boundary at a distance.** The proposal does not catch the network
  errors of a whole subtree while passing on its other errors. That needs
  the handled names at the boundary at run time: a new View constructor
  `catching : ErrorName → …`, or a fallback that takes the failure as an
  argument. Both change the View layout. If the coordinator accepts a
  layout change later, `catching e f c : View R p (ε ∖ e) k` is the
  natural form.
- **User-defined names.** Rows still range over `rejected`, `network` and
  `remote`.

## Checks when implemented

- `try`'s row: a task that handles `network` but still fetches inside the
  handled part checks; one that fetches outside `try` without `network` in
  its row fails with `No instance of network ∈ᶠ …`.
- `run-task-honest` for `attempt-task`, and an example in `ui.core_examples`
  whose profile streams `left "offline"` with the offline host and needs
  no `catch`.
