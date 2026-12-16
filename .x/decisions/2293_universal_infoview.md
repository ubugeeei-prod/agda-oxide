# 2293. Serve one web infoview to every editor

Owner goal, 2026-12-16: editor integration far beyond Lean's, in VS Code,
Neovim, Emacs, Helix and Zed, including editors whose UI APIs cannot draw a
rich panel. This record covers the infoview: what shows the goal at the
cursor, and how it reaches each editor. The wire protocol is
[2285](2285_editor_interaction_protocol.md).

## Decision

- One infoview, a dependency-free TypeScript page in
  [`agda-oxide/editors/infoview/`](../../agda-oxide/editors/infoview/README.md),
  is the rich view for every editor. Native editor panels (the Neovim and
  Emacs clients' goal buffers) stay as the lightweight view; the web page is
  the one that grows features.
- The page talks JSON-RPC 2.0 to a host: a VS Code webview relays to its
  language client, the language server's own loopback bridge serves it to
  any browser, and a page may embed it with an object. The `ag2o/`
  requests pass through unchanged; four `infoview/` messages
  (connect, reveal, cursor, theme) belong to the host.
- The built page is checked in under `dist/` with fixed file names, so
  `ag2o` embeds it without Node.js and editor packages copy it.
- The bridge is served by `ag2o lsp` itself on `127.0.0.1`, with a random
  port and a random token in the URL fragment, server-sent events from the
  session and `POST` for the page's messages.
- The bridge infers the cursor of editors that cannot send one from the
  positions they already send.

## Rationale

A web page is the one UI every editor can show: VS Code natively, Emacs
through xwidgets, and every other editor through a browser window beside it.
One implementation means that a feature added once (diffs, the timeline,
the boundary figure, exploring a term) reaches all five editors, instead of
five partial copies; Lean's infoview is likewise one web component, but it
exists only inside VS Code and a few ports.

The view keeps everything that is not the server's job: the timeline of
states, diffs against the state that a goal continues (an earlier version
whose goal contains or shares the line of the current one), filtering,
folding and tree layout of bracketed terms, windowed rendering for huge
contexts, and the boundary figure parsed from the printed faces. The
server's `goalDiffs` and `explore` extensions improve them when present.

Server-sent events and `POST` need only HTTP/1.1 framing on the server.
WebSocket would add a handshake with SHA-1 and frame masking for no gain:
messages are small and ordered, and the browser reconnects event streams on
its own.

Serving from the language server process gives the bridge the session's
document versions and the editor's messages without a second process or a
discovery file. The token is 256 random bits in the URL fragment, which
browsers do not send in requests or `Referer` headers. Every data endpoint
requires it, and the server also refuses foreign `Host` headers, which
defeats DNS rebinding, and cross-origin `Origin` headers.

Helix and Zed cannot send `ag2o/cursor`, but they send positions anyway:
hover, document highlights, code actions, and edits. The last such
position is a good proxy for the cursor, and the infoview follows it.

Text fields keep every platform editing key. Shortcuts are single
unmodified keys outside fields; the command bar and filter are never
re-rendered while they exist, because detaching a focused field loses its
selection, undo history and input method composition. Browser tests compare
each field with a plain input in Chromium and WebKit.

## Evidence

- The page is 36 kB of script and 10 kB of CSS before compression.
- Unit tests cover diffs, the filter, boundary faces, the timeline and hover
  text. Browser tests in Chromium and WebKit cover following the cursor,
  give and refine with diffs, proof-search fills, the timeline, the
  boundary square, names with signatures, the filter over a 20 000-entry
  context, keyboard navigation, and every platform editing key in the text
  fields, compared with a plain input.
- OCaml tests cover HTTP heads and events (`lib/http`), routing and its
  refusals, cursor inference, and the bridge over a real session. Agda
  models state that only authorized requests reach the session's stream,
  that a stated cursor dominates inferred ones, that answers return to the
  page and id that asked, and that a full channel refuses without change.
  `agx_serve_test` runs `ag2o lsp --infoview` with an editor on pipes and a
  page over HTTP.
- The bridge parses each editor message once, as the session did before.
  Reading the editor on a separate thread cost about 30 to 50 µs per
  256 KiB message, so the session thread reads it until the loopback
  server starts ([benchmark](../bench/history/2026_12_16_infoview_bridge_lsp_io/README.md)).

## Open questions

- `ag2o/explore` has no fixed shape yet. The view sends
  `{ term, action }` for a `term` handle on a `Display` or `Span` and
  expects `{ display }`; the handles are proposed in the protocol.
- Whether Helix and Zed open `window/showDocument` URLs externally; the
  bridge falls back to `window/showMessage` with the URL.
