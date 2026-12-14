# Typed error rows on tasks

The owner's design asks for a type error both for a missing boundary and
for an unhandled error name, so a component's type should say which errors
it may fail with. [Decision 1366](1366_failed_state_in_ssr.md) named
failures at run time, but the fault index still had two points: a `Task`
did not say how it could fail, so `async` could only give `mayFail`. The
coordinator approved changing the public types of `Task`, `fetch`, `call`,
`async` and `debounce`, provided no runtime layout changes. This record
gives tasks an erased error row.

## Decision

- **Rows.** `ui.availability` holds `ErrorName` (`rejected`, `network`,
  `remote`) and `Faults`. A row is a record with one flag per name, and
  `_∪_` works field by field, so `never ∪ φ` reduces to `φ` by computation
  and eta. `never` is the empty row, `only e` a single name, and `mayFail`
  every name. `e ∈ᶠ φ` holds when the row names `e`. Its constructors are
  instances, so instance search proves it for a known row. A fixed set of
  names keeps union computable on open rows. A list of user-defined names
  would not.
- **Tasks.** The phase `task` takes an erased row: `Task φ A = ∀ {R} → Prog
  R (task φ) A`. `fail-task`, `fetch-text` and `call-remote-task`, and so
  `failed`, `fetch` and `call`, take an erased instance of `rejected ∈ᶠ φ`,
  `network ∈ᶠ φ` and `remote ∈ᶠ φ`. A task that fetches in a row without
  `network` fails with `No instance of network ∈ᶠ …`. `done` and `delay`
  work in every row. `await`, `perform` and `optimistic` take a task of any
  row.
- **Signals.** `async : Signal R p ε A → (A → Task φ B) → Signal R mayWait
  (φ ∪ ε) B`. The task's row comes first, so `debounce`, whose task cannot
  fail, keeps its source's row: `debounce : … → Signal R mayWait ε A`.
  `catch` still turns any row into `never`.
- **Layouts.** Every new argument is erased. `async` keeps the run-time
  fields `{p} {A B} s task` of [decision 1356](1356_ui_core_erased_indices.md),
  and no constructor gains a run-time field. The website demos compile to
  the same constructors with the same tags and fields; only generated
  variable numbers changed.
- **Hosts.** `Host = ∀ {@0 φ} {A} → Task φ A → Status A`. A host is
  `Honest` when it fails a task only with a name in the task's row.
  `fetching` reports a failed fetch as `network`. `fetching-honest` proves
  it honest: every failing operation carries the erased proof that its
  name is in the row.
- **Markup hint.** Ag2O prints a row as `faults r n c`. The `<ErrorBoundary>`
  hint of [decision 1352](1352_html_syntax.md) now also fires when a row
  that names an error meets the empty row `(faults false false false)`.

## Theorems

| Name | Statement |
| --- | --- |
| `stream-within host honest v` | For `v : View Id p ε k` and an honest host, `Within ε (stream host v)`: every failure is named in `ε` |
| `never-fails`, `catch-never-fails`, `client-never-fails` | With an honest host, a view of row `never`, an error boundary, and a `Component client ready never k` never fail |
| `fetching-honest net` | `Honest (fetching net)` |
| `∈-left`, `∈-right` | A row grows on both sides of a union |

These read the erased rows, so they are erased definitions (`@0`).
`stream-first`, `stream-named` and the boundary lemmas of decision 1366 stay
as they were.

The examples now declare their rows: `fetch-user : ℕ → Task (only network)
User`, and `profile-body : Component client mayWait (only network) flow`.
Both checkers reject the profile body declared with `only rejected`, a
fetch in a `Task never`, and the profile without its error boundary.

## Not claimed

- **User-defined error names.** Rows range over the three names of the core
  operations.
- **Server setup.** `await` accepts a task of any row, and a page whose
  awaited task fails fails as a whole. Setup has no error row.
- **Honesty of real hosts.** `stream-within` assumes an honest host. A
  backend's host must report a failure under the name of the operation that
  failed, as `fetching` does.
- **Selective boundaries.** `catch` still handles every name.
  [Decision 1371](1371_selective_error_boundaries.md) handles a named
  error in the task with `try` instead.

## Evidence

Pinned Agda 2.8.0 and Ag2O in all four evaluation modes check every module
of `lib/agda/ui`. The 14 `html_syntax` cases pass with the rows; the two
rejected boundary cases moved by two lines. `dune build
@apps/agda_demo/runtest` passes after promoting `search.mjs` and
`html_counter.mjs`.
