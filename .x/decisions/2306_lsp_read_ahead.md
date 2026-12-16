# 2306. Read waiting LSP messages ahead and check a burst once

Owner goal, 2026-12-16: editor integration that is fast and light, beyond
existing tools. This record covers the first measured step of the
interactive loop's speed: what the server does with messages that are
already waiting when it finishes one.

## Decision

- `ag2o lsp` already reads the editor's messages on a thread of its own
  into a bounded queue (`agda-oxide/bin/agx_serve.ml`). When the next
  queued message is another `textDocument/didChange`, the session handles
  the current change with `Lsp.handle ~defer:true`.
- `Lsp.run ?ready`, for a host that can tell whether input is waiting,
  reads every waiting message into a bounded queue
  (`agda-oxide/lsp/schedule.ml`): at most 1,024 messages and 64 MiB of
  bodies, and defers in the same way.
- A `textDocument/didChange` directly followed by another queued
  `didChange` is applied without a check (`Sync.did_change ~defer:true`).
  The check of each deferred document runs before any other message is
  handled (`Sync.check_deferred`), in the order the documents first
  changed, and before a non-deferred change of another document. A burst
  of typing is therefore checked and published once, at its last version.
- In `Lsp.run ?ready`, a `$/cancelRequest` that arrives while the request
  it names is still queued makes the session answer that request with `RequestCancelled`
  (-32800) without its work. A cancellation of a handled request changes
  nothing, as before.
- Hosts that call `Lsp.handle` or `Lsp.receive` without `defer`, and
  `Lsp.run` without `ready`, behave exactly as before.

## Rationale

The serial loop checked every version it received. Measured on
`Data/List/Properties.agda`, one recheck takes about 100 ms, so eight
keystrokes that arrive within a few milliseconds kept the editor waiting a
second for the diagnostics of the last one, and every intermediate report
was discarded by the client. Agda's own interaction and Lean's server
likewise do the work of the latest edit only.

Deferring only to a directly following change keeps every other message's
view identical to the serial session's: a request always sees checked
documents, and the published sequence is a subsequence of the serial one
ending in the same report. LSP does not require a server to publish every
version.

Read-ahead bounds the latency of the last diagnostics by the check in
progress plus one check. Preempting the check in progress would halve it
again, but the elaborator has no quiet point at which to stop: see the open
questions.

## Evidence

- `schedule_test.ml`: the queue defers a change only before another change,
  cancels only a queued request with the same id, and keeps its bounds.
  Twelve randomized sessions of forty single-character edits and hovers,
  for a standalone document and a local file, give the same replies to
  every request read ahead as serially, publish only reports the serial
  session published, end with the same report, and publish fewer.
- `schedule.agda` proves that checking a burst once shows, last, what the
  serial session shows last, with at most one check, and that cancellation
  neither drops nor reorders a queued message and marks the request it
  names. These are specification proofs about a model, not refinement
  proofs of the OCaml code.
- [Measurements](../bench/history/2026_12_16_lsp_sessions/README.md) with the
  new `./x bench-lsp-session`, which replays keystrokes, typing, bursts and
  queries through the stdio transport on standard library modules.

## Open questions

- The native CLI does not yet cancel a request still queued in its reader
  thread's queue; only `Lsp.run ?ready` does.

- Preemption of a running check. The kernel's step counter is the only
  point the checker visits regularly, and it is on the hottest path. A
  cancellation test between top-level declarations would need a hook in
  the declaration loop of `Elab_modules`.
- Checkpoints between the root's declarations, so that an edit rechecks
  only from the edited declaration and error recovery's further runs
  resume before the blanked one. The editor import cache
  ([1361](1361_editor_import_reuse.md)) stops at the leading imports
  because the root's elaboration environment has no fork.
- Library files: the server checks a Cubical module without the flags of
  its `.agda-lib`, so it fails at its first path type.
