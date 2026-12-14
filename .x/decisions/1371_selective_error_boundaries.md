# Selective error handling without a View layout change

Status: implemented, except the markup form and `catching`, as below.

`catch` handles every error name. The owner's design asks for typed error
sets, so a component should also be able to handle the network errors of a
profile and let a `remote` error reach an outer boundary. The coordinator
asked for a design that keeps the View layout of
[decision 1356](1356_ui_core_erased_indices.md). It approved this design
and the new `Op` constructor. Error rows are those of
[decision 1369](1369_typed_error_rows.md).

## Why `catch` alone cannot select

A selective boundary must decide at run time whether a failure shows its
fallback or passes on, so it needs the handled names at run time. `catch`
has the run-time fields `{p} fallback content`. Rows are erased, so a
refinement of its type cannot carry the names. The fallback is a view and
never sees the failure. Selecting by name therefore needs either a new
field or constructor in `View`, which is a layout change, or handling the
error where it arises: in the task.

## Decision

Handle a named error inside the task, turn it into data, and show that data
with views that already exist. `catch` stays the catch-all for whatever
remains.

- **Row arithmetic** (`ui.availability`). `φ ∖ e` clears the flag of `e`,
  field by field. `same-name` decides equality of names.
- **The operation** (`ui.core`). The new `Op` constructor comes after the
  existing ones:

  ```agda
  attempt-task : ∀ {@0 φ ψ} {A} (e : ErrorName) → @0 (∀ {n} → n ∈ᶠ φ ∖ e → n ∈ᶠ ψ) →
    Task φ A → Op R (task ψ) (Either String A)
  try : ∀ {@0 φ} {A} (e : ErrorName) → Task φ A → Task (φ ∖ e) (Either String A)
  ```

  Its run-time fields are `{A} e task`. The rows and the inclusion proof
  are erased, so a later `widen` of a task's row can reuse the
  constructor. `try e` fixes the remaining row to exactly `φ ∖ e`.
  `try network (fetch-user n)` has row `never`.
- **The view combinator** (`ui.core`, a function, no constructor).
  `handled s on-error on-value` is `switch (map is-left s) (each (map lefts
  s) on-error) (each (map rights s) on-value)`.
- **Semantics** (`ui.ssr`). `run-task` runs `attempt-task e t`. A result
  becomes `right x`, a failure named `e` becomes `left message`, any other
  failure stays a failure, and waiting waits (`attempt`).

## Theorems

| Name | Statement |
| --- | --- |
| `∖-removes φ e` | `e ∈ᶠ φ ∖ e` is empty: handling `e` removes it |
| `∖-keeps φ` | `¬ (n ≡ e) → n ∈ᶠ φ → n ∈ᶠ φ ∖ e`: every other name stays |
| `∖-within φ e` | `n ∈ᶠ φ ∖ e → n ∈ᶠ φ`: no name is added |
| `run-task-honest`, `fetching-honest` | Extended to `attempt-task`: a host running a handled task still fails only with names in the remaining row |

`stream-within` needed no change: the row of `async` is the row of its
task, `φ ∖ e` after `try`.

`ui.core_examples` has `tried-profile`. It handles the network error with
`try network` and uses `handled` with no `catch`, and still type-checks as
a `ClientView`. Its first render shows "Loading…". With a host that fetches
the user it shows the name. With the offline host it shows "Offline:
offline".

## Not done

- **Markup.** `<Handle error={…} value={…}>` would need an elaborator change,
  and `agda-oxide/semantics/elab` is frozen for the evaluator lane. The
  function form works today.
- **Demos.** The website demos still use `catch`. Their TypeScript host
  interprets task operations by tag and does not yet know `attempt-task`.
  The coordinator is asking the Wasm lane to interpret it. The demos'
  generated code is unchanged.
- **A boundary at a distance.** Catching the network errors of a whole
  subtree while passing on its other errors needs the handled names at the
  boundary at run time: a View constructor `catching : ErrorName → …`. The
  coordinator deferred it. Its natural type is `catching e f c : View R p
  (ε ∖ e) k`.
- **Widening a task's row.** A do block that mixes `try` with other failing
  operations needs a task in the row `φ ∖ e` to run in a larger row. The
  erased inclusion argument of `attempt-task` allows a `widen` over `Prog`
  later. It is not written.
- **User-defined names.** Rows still range over `rejected`, `network` and
  `remote`.

## Evidence

Pinned Agda 2.8.0 and Ag2O in all four evaluation modes check every module
of `lib/agda/ui`. The 14 `html_syntax` cases pass, and the demos' generated
code is unchanged.
