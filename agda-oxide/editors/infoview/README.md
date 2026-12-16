# Infoview

One infoview for every editor. It shows the goal at the editor's cursor and
the changes since the previous state, the goal's context with a filter,
Agda's interaction commands, the proof search's checked fills (one click
gives one), every goal of the file, a cubical goal's boundary as a segment
or square, and a timeline of every state the proof passed through. It is a
small web page (about 50 kB of script, no runtime dependencies, no remote
resources) that runs in three kinds of host:

| Host                       | How it reaches the language server                                                        |
| -------------------------- | ----------------------------------------------------------------------------------------- |
| VS Code webview            | The extension relays messages between the webview and its language client.                |
| Any browser or side window | `ag2o lsp` serves the page on `127.0.0.1` and relays it to the session (see below).       |
| A page that embeds it      | The page installs `globalThis.ag2oInfoviewHost` before the script runs, as the demo does. |

Editors with weak UI APIs (Helix, Zed, terminal Neovim, Emacs without
xwidgets) get the same view in a browser window beside the editor.
[Decision record](../../../.x/decisions/2293_universal_infoview.md)

## Files

## Design

The view takes VS Code's look and every colour of the editor's theme: each
colour is a role in `theme.css` (surface, muted text, focus, inserted and
removed text, …) that reads the theme's `--vscode-*` variable inside VS
Code and the site's palette elsewhere, in light, dark and high contrast.
Chrome uses the UI font, terms the code font; the goal's type, in a card at
the top, is the largest text on the page. Icons are VS Code's
[Codicons](https://github.com/microsoft/vscode-codicons) (CC BY 4.0, ©
Microsoft Corporation), bundled as path data by `vite.config.ts` and drawn
in the text colour. The toolbar holds icon toggles with tooltips; rare
commands sit in the command bar's menu; changes are highlighted in place;
the timeline is a scrubber over the open-goal count; empty, loading and
error states say what to do next; motion stops for readers who ask for less.
[Decision record](../../../.x/decisions/2321_editor_design.md)

`dist/` holds the built page that hosts load: `index.html`, `infoview.js`
and `infoview.css`. The build writes it with fixed names and it is checked
in, so `ag2o` can embed it without Node.js and editor packages can copy it.
`demo.html` adds `src/demo.ts`, a host that plays an editor and a server,
for the browser tests and as a showcase.

| Module                                   | Responsibility                                                              |
| ---------------------------------------- | --------------------------------------------------------------------------- |
| `main`                                   | Find the host and mount the view                                            |
| `host`                                   | Transports (VS Code, loopback bridge, embedded) and JSON-RPC requests       |
| `app`                                    | Cursor following, requests, the timeline, and rendering the panels          |
| `goal_view`                              | The goal: type, diff, boundary, context with filter, constraints            |
| `command_bar`                            | The persistent expression field and Agda's commands                         |
| `fills_view`                             | The proof search's checked fills (`ag2o/fills`, under `synthesis`)          |
| `sections`                               | The expression at the cursor, messages, all goals, the goal-count sparkline |
| `display`                                | `Display` values as DOM: spans, foldable brackets, diff marks               |
| `names`                                  | Hover, jump to definition, and in-place exploring of names                  |
| `keys`                                   | Keyboard shortcuts and the help dialog                                      |
| `icons`                                  | The Codicons the view draws                                                 |
| `vscode_themes`                          | VS Code's theme variables for the demo and the visual tests                 |
| `diff`, `filter`, `boundary`, `timeline` | Pure logic, unit-tested                                                     |
| `virtual_list`                           | Windowed rendering of contexts above 300 entries                            |

Build and test from `web/`: `pnpm --filter @ag2o/infoview build`, `pnpm
--filter @ag2o/infoview unit` and `pnpm exec playwright test --project
infoview --project infoview-webkit`. `visual_test.js` compares the view in
VS Code's Light Modern, Dark Modern and High Contrast themes
(`demo.html?vscode=light|dark|hc`) with the baselines in `.snap/`, rendered
by Chromium on Linux as CI runs it; after an intended change, regenerate
them there with `--update-snapshots` and review each image. The VS Code extension packages a copy
of `dist/`: after a rebuild, also run `pnpm --filter agda-oxide build` and
commit both, since CI checks that each build is checked in.

## Host protocol

Every host carries JSON-RPC 2.0 messages in both directions. The view sends
the `ag2o/` requests of the
[interaction protocol](../../lsp/interaction_protocol.md) unchanged, and
the host forwards them to the language server and the replies back. Four
messages belong to the host itself:

| Message                                                                               | Direction   | Meaning                                                                                                                                                                                                                                                                            |
| ------------------------------------------------------------------------------------- | ----------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `infoview/connect` request, params `{ client: string }`                               | view → host | Answer `{ capabilities, cursor?, theme?, host? }`: `capabilities` is the server's `capabilities.experimental.ag2o`, or `null` before it initialized; `cursor` the editor's current cursor; `host` is `{ name, reveal }`, where `reveal` says whether the host can move the editor. |
| `infoview/reveal` request, params `{ uri, range, takeFocus? }`                        | view → host | Show the range in the editor (VS Code: `showTextDocument`; the bridge: `window/showDocument`). Answer `null`.                                                                                                                                                                      |
| `infoview/cursor` notification, params `{ uri, position, version? }`                  | host → view | The editor's primary cursor moved. Send it on every selection change; the view coalesces bursts.                                                                                                                                                                                   |
| `infoview/theme` notification, params `{ kind: "light" \| "dark" \| "highContrast" }` | host → view | The editor's theme. Inside VS Code the view follows the theme's CSS variables without it.                                                                                                                                                                                          |
| `infoview/capabilities` notification, params `{ capabilities }`                       | host → view | The server (re)initialized.                                                                                                                                                                                                                                                        |

The host also forwards these server notifications: `ag2o/didCheck` and
`textDocument/publishDiagnostics`. Either makes the view refresh the
document at the cursor: the server sends `ag2o/didCheck` only to editors
that declare the extension. Commands go through
`workspace/executeCommand`; the server applies edits to the editor with
`workspace/applyEdit`, so the view never edits text itself.

### VS Code

Create a webview with scripts enabled and `localResourceRoots` on the
copied `dist/`. Load `infoview.css` and `infoview.js` (a module script) into
a page with an element `<div id="ag2o-infoview">`, and a CSP such as
`default-src 'none'; script-src ${webview.cspSource}; style-src
${webview.cspSource}`. Relay `webview.onDidReceiveMessage` requests to
`client.sendRequest(method, params)` and post back `{ jsonrpc: "2.0", id,
result }` or `{ jsonrpc: "2.0", id, error }`; answer `infoview/connect` and
`infoview/reveal` in the extension; post `infoview/cursor` from
`onDidChangeTextEditorSelection` and the forwarded notifications. The page
detects VS Code by `acquireVsCodeApi`.

### The loopback bridge

`ag2o lsp --infoview` starts an HTTP server on `127.0.0.1` with a random
port and a random 256-bit token, and the client command `ag2o.openInfoview`
starts it on demand. The server sends the editor
`window/showDocument { uri: "http://127.0.0.1:PORT/#token=TOKEN", external:
true }` to open a browser, or `window/showMessage` with the URL when the
client cannot show documents. The page reads the token from the fragment,
which browsers never send to a server, and keeps it in session storage.

- `GET /`, `/infoview.js`, `/infoview.css`: the embedded page, with a strict
  `Content-Security-Policy` (`default-src 'none'`, scripts, styles and
  connections only from the same origin), `X-Content-Type-Options:
  nosniff`, `Referrer-Policy: no-referrer` and `Cache-Control: no-store`.
- `GET /events?token=TOKEN`: a `text/event-stream`. Its first event is the
  notification `infoview/hello { client }`; every later event is one
  JSON-RPC message for the page.
- `POST /rpc` with `Authorization: Bearer TOKEN` and `X-Ag2o-Client: ID`:
  one JSON-RPC message from the page; the answer arrives on the stream.

Requests for any other path, from any other `Host` than the server's own
address, with a cross-origin `Origin`, or without the token are refused, so
other pages and other users of the machine cannot reach the session. The
server bounds request heads, bodies, connections and per-client queues.

The bridge learns the cursor from the editor: clients that can send it use
the notification `ag2o/cursor { textDocument: { uri }, position }`; for the
others the bridge follows the positions the editor already sends, such as
`textDocument/hover`, `textDocument/documentHighlight`,
`textDocument/codeAction`, and the end of the last `textDocument/didChange`.

### Neovim and Emacs

Neovim opens the bridge's URL with `vim.ui.open` when the server sends
`window/showDocument`. Emacs can render it in `xwidget-webkit-browse-url`
when built with xwidgets, or hand it to `browse-url` otherwise. Both clients
may send `ag2o/cursor` on cursor movement for exact following.

## The bridge library

[`bridge/`](bridge/) is the OCaml side of the loopback bridge, without I/O;
the executable root owns the sockets and threads.

| Module            | Responsibility                                                                                                                        |
| ----------------- | ------------------------------------------------------------------------------------------------------------------------------------- |
| `bridge`          | Share one session between the editor and pages: id remapping, the allowed page requests, `infoview/` answers, and `ag2o.openInfoview` |
| `cursor`          | The editor's cursor from `ag2o/cursor` or from the positions of other messages                                                        |
| `routes`          | Host, origin and token checks, the embedded page, and the event and message endpoints                                                 |
| `infoview_assets` | Generated by Dune from `dist/`                                                                                                        |

Each has a colocated Agda model: the cursor a client states dominates
inferred ones, only authorized requests reach the stream and messages, and
answers return to the page and id that asked.
