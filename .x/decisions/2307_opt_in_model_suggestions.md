# 2307. Offer language-model suggestions only through a configured command and the checker

Owner goal, 2026-12-16: editor assistance with AI power, beside the offline
search of [2291](2291_checked_hole_synthesis.md). The rules: off by default,
enabled only by the user's configuration, only enabled data is sent, process
and network I/O only at the executable root, every suggested term checked,
bounded time and size, any provider, no third-party OCaml dependencies.

## Decision

- A provider is a command the user names in
  `initializationOptions.ag2o.suggest.command`. It reads one JSON request on
  standard input and writes one JSON reply on standard output
  (`agda-oxide/suggest/README.md`). ag2o has no HTTP client and holds no
  keys: a provider for a remote API, such as Claude's Messages API, uses the
  user's own credentials. The model name is passed through unchanged.
- `agda-oxide/suggest/` is a library of values: it parses the configuration,
  builds requests and parses replies. Its only dependency is `agx-json`. The
  goal's type is always sent; the context only with `sendContext` (default
  on) and the nearby source only with `sendSource` (default off).
- The LSP borrows a `Suggest.provider` for each message, as it borrows its
  file reader, so no callable is retained in session state.
  `Cli_io.suggestion_provider` adapts the root's process runner; `agx.ml`
  spawns the command without a shell, keeps standard error apart, kills it at
  the configured timeout (at most 60 s) and keeps at most 1 MiB of output.
- `ag2o/suggest` checks every suggested term with `Fill.check_texts`, the
  same complete check of the edited document as the offline search, with the
  other goals opaque. Only accepted terms are fills. `ag2o/explain` returns
  prose with `verified: false`; it is never offered as an edit.

## Rationale

A command keeps the network, credentials and prompt design out of the
checker's dependency graph and lets a user plug in any model, including a
local one, or a fixed script for tests. Checking suggestions exactly as the
search's proposals are checked means a model cannot make the editor insert
anything the checker would refuse.

## Evidence

`suggest_test.ml` covers the default-off configuration, rejected settings,
the fields each setting sends, the request budget, and reply parsing.
`assist_test.ml` drives a session with a fake provider: an unconfigured
provider is never called, of `Set`, `x` and `y` only `x` becomes a fill,
the request carries the goal and context but no source, a failed or
malformed reply yields no fill, and explanations are unverified.
`suggest.agda` proves that a configuration without a command calls nothing
and that disabled fields are never in a request.

## Open questions

- The request does not yet carry the offline search's rejected proposals,
  which would steer a model away from them.
- Editors still need commands that call `ag2o/suggest` and `ag2o/explain`
  and label explanations.
