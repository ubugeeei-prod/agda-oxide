# A failed state, named errors and error boundaries in `ui.ssr`

[Decision 1332](1332_typed_declarative_ui.md) typed failure with the
erased two-point index `Faults` (`never`, `mayFail`) and the error boundary
`catch`. `ui.ssr`'s first render never fails, because no task has run, so
`catch` only rendered its content. This record adds what happens once
tasks answer: a failed state, named errors, and a stream in which `catch`
shows its fallback. The View layout of
[decision 1356](1356_ui_core_erased_indices.md) and every public `ui.core`
name stay as they were.

## Decision

- **Named failures.** `Fault` is a record with an `ErrorName` (`rejected`
  for a task that called `failed`, `network` for a fetch, `remote` for a
  server function) and a message. `Status` has a third case,
  `failed : Fault → Status A`. `bind-status` continues with a value, and a
  failure is final. `pair-status` fails if either part fails, even while
  the other waits.
- **The first render is unchanged.** `render` still returns `Avail p`, so a
  ready view renders to a tree. Its helpers handle `failed` totally, but it
  never arises there (`stream-first`). The fault index stays erased, so
  `render`'s type cannot depend on it, and a ready view inside a Suspense
  boundary may still fail once tasks answer. The stream therefore returns a
  `Status` for every view.
- **The stream.** `stream host v` is the server's render once `host` has
  answered tasks. `outcome` gives an asynchronous signal the host's answer
  for its task. A Suspense boundary shows its content, its fallback while
  the content waits, or passes a failure on (`stream-settle`). `catch` shows
  its fallback when its content failed (`recover`). `stream-page` streams a
  server page.
- **Hosts.** `Host` may now answer `failed`. `serve` fails a page whose
  awaited task failed. `fetching net` runs a task: it fetches through `net`,
  fails `failed m` with `rejected`, and fails a server function call with
  `remote`, since it reaches no server. `quiet` answers nothing.
- **`ui.compile`.** A failed task stops an action, and a failed optimistic
  layer leaves the cell's base value. Holes decide equality of failures.

## Theorems

| Name | Statement |
| --- | --- |
| `stream-first v` | `stream quiet v ≡ status p (render v)` |
| `stream-page-first db page` | `stream-page quiet db page ≡ serve db quiet page` |
| `stream-named host E answers v` | If `∀ t → Named E (host t)`, then `Named E (stream host v)`: every failure in the stream has a name in `E` |
| `catch-fallback host f c` | `stream host c ≡ failed e → stream host (catch f c) ≡ stream host f` |
| `suspense-fails`, `suspense-waits` | A Suspense boundary passes its content's failure on, and shows its fallback while the content waits |
| `never-fails host v` | `ε ≡ never → Named [] (stream host v)` for `v : View Id p ε k`, whatever the host answers |
| `catch-never-fails`, `client-never-fails` | An error boundary, and a client component of type `Component client ready never k`, never fail |

`Named [] s` says that `s` is not a failure. `never-fails` and its
corollaries read the erased fault index, so they are erased definitions
(`@0`). Both checkers accept them. They are proofs about the types, and
compiled code cannot call them.

`ui.core_examples` streams the profile of the design notes: with a host
that fetches the user, the boundary shows the profile; with a host that
fails the fetch with `network`, the error boundary shows "Could not load
the user."

## Not claimed

- **Named error sets in the types.** The failure carries a name, and
  `stream-named` bounds the names by the host's. The fault index of views
  still has two points, because a `Task` does not say how it can fail, so
  `async` can only give `mayFail`. Typed error sets need typed tasks, for
  example an erased error row on the `task` phase with each operation
  requiring its error in the row. That changes the public types of
  `Task`, `fetch`, `call`, `async` and `debounce`. It changes no runtime
  layout, but it needs the coordinator's agreement, and the lanes that use
  `ui.core` would have to follow.
- **Selective boundaries.** `catch` handles every error. A boundary for some
  names only would be a new View constructor and a layout change.
- **Client recovery.** The stream is the server's denotation. Retrying,
  resetting a boundary, and failures after hydration are not modelled.
- **`ui.compile`.** The compiled graph still follows the first render, in
  which no task answers ([decision 1363](1363_compiled_ui_views.md)).

## Evidence

Pinned Agda 2.8.0 and Ag2O in all four evaluation modes check every module
of `lib/agda/ui`, including the erased proofs.
