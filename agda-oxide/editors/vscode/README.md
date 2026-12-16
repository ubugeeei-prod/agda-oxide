# Agda Oxide for VS Code

The VS Code client of `ag2o lsp`: diagnostics, hover, definitions and the
rest of the language server's features, plus the
[`ag2o/` protocol extension](../../lsp/interaction_protocol.md) for interactive proofs.

| Feature         | What it does                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
| --------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Language client | Starts `ag2o lsp` with the configured executable and include directories. **Agda: Restart language server** restarts it; the _Agda Oxide_ and _Agda Oxide Trace_ output channels show its log and, with `ag2o.trace.server`, the JSON-RPC traffic.                                                                                                                                                                                                                                                                                 |
| Infoview        | A panel beside the editor that follows the cursor: the goal with its context, constraints and boundary, the type of the term at the cursor, the messages there, every goal of the document, pinned goals and the history of the goal's type. Names open their definition and show a hover card. Give, refine, case split and auto buttons act on the goal; each local variable has a split button. Changes since the last edit are highlighted. `/` filters the context and `j`/`k` move between goals.                            |
| Unicode input   | `\` starts an abbreviation, which stays underlined with a preview of its symbol until it is complete, a character ends it, Tab converts it, or the cursor leaves it: `\to` → `→`, `\bN` → `ℕ`. Completion lists the abbreviations that extend the one being typed and every candidate of it (`\r` offers all its arrows). Hovering a symbol tells how to type it. **Agda: Insert Unicode symbol** searches the whole table. The table is the server's `ag2o/abbreviations`, with the bundled copy of the same table as a fallback. |
| Commands        | The Agda-mode commands below, sent as the protocol's `workspace/executeCommand` requests. Edits come back through `workspace/applyEdit`; query results appear in the infoview.                                                                                                                                                                                                                                                                                                                                                     |
| Goals           | Goals are highlighted and numbered in the editor. The _Agda_ activity bar view lists the goals of every open document.                                                                                                                                                                                                                                                                                                                                                                                                             |
| Syntax          | A TextMate grammar for highlighting until the server's semantic tokens arrive, comment and bracket configuration with `{! !}` and pragma auto-closing, and snippets.                                                                                                                                                                                                                                                                                                                                                               |
| Status bar      | Whether the server runs, whether the document is being checked, and its errors and goals. Clicking it toggles the infoview.                                                                                                                                                                                                                                                                                                                                                                                                        |

Without `capabilities.experimental.ag2o` the extension still works as a
plain LSP client: the infoview shows the diagnostics at the cursor and goal
positions found by a lexical scan, and the goal commands say that the server
does not implement them.

## Commands and keys

The chords are Agda's Emacs bindings. They apply only in Agda editors and
only without a selection, so copying keeps working, and never replace other
editing or navigation keys. With `ag2o.keybindings.agdaMode` set to `auto`
(the default) they are bound on macOS, where Ctrl+C is free. On Linux and
Windows, set it to `always`; Ctrl+C then still copies a selection.

| Chord                 | Command                              | Protocol                          |
| --------------------- | ------------------------------------ | --------------------------------- |
| `C-c C-l`             | Load (save, check and refresh goals) | —                                 |
| `C-c C-,`             | Goal type and context                | `ag2o.goalTypeAndContext`         |
| `C-c C-SPC`           | Give                                 | `ag2o.give`                       |
| `C-c C-r`             | Refine                               | `ag2o.refine`                     |
| `C-c C-m`             | Elaborate and give                   | `ag2o.elaborateAndGive`           |
| `C-c C-c`             | Case split                           | `ag2o.caseSplit`                  |
| `C-c C-a`             | Auto                                 | `ag2o.auto`, else `ag2o.solveOne` |
| `C-c C-d`             | Infer type                           | `ag2o.inferType`                  |
| `C-c C-n`             | Compute normal form                  | `ag2o.normalize`                  |
| `C-c C-f` / `C-c C-b` | Next / previous goal                 | —                                 |
| `C-c C-i`             | Toggle the infoview                  | —                                 |
| `C-c C-u`             | Insert a Unicode symbol              | —                                 |
| `C-c C-x`             | Restart the language server          | —                                 |

A command that needs an expression takes the goal's contents, or asks for
one when the goal is empty.

## Settings

| Setting                                                           | Default                        | Meaning                                                         |
| ----------------------------------------------------------------- | ------------------------------ | --------------------------------------------------------------- |
| `ag2o.server.path`                                                | `ag2o`                         | The executable; a bare name is looked up on `PATH`              |
| `ag2o.server.includeDirs`                                         | `[]`                           | `--include` directories, relative to the first workspace folder |
| `ag2o.server.extraArgs`                                           | `[]`                           | Further arguments after `ag2o lsp`                              |
| `ag2o.trace.server`                                               | `off`                          | JSON-RPC tracing in the trace channel                           |
| `ag2o.input.enabled`, `ag2o.input.leader`, `ag2o.input.languages` | on, `\`, `agda` and `markdown` | The input method                                                |
| `ag2o.keybindings.agdaMode`                                       | `auto`                         | `auto`, `always` or `never`                                     |
| `ag2o.infoview.autoOpen`, `ag2o.infoview.debounceMs`              | on, 80                         | The infoview                                                    |
| `ag2o.goals.decorations`                                          | on                             | Goal highlighting in the editor                                 |

## Build and install

The extension is a package of the site's pnpm workspace (`web/`), built and
tested with its toolchain: Vite+ (`vp`) bundles, checks and tests it, and
`scripts/package.ts` assembles the package without further tools.

```sh
cd web
pnpm install --frozen-lockfile
pnpm --filter agda-oxide check   # format, lint, type check
pnpm --filter agda-oxide unit    # unit tests
pnpm --filter agda-oxide build   # bundle and package
```

The build writes two outputs at stable paths, relative to this directory:

| Path                   | Contents                                                                                                                                      |
| ---------------------- | --------------------------------------------------------------------------------------------------------------------------------------------- |
| `dist/extension/`      | The unpacked extension: `package.json`, `out/`, `media/`, `syntaxes/`, `snippets/`, `language_configuration.json`, `README.md`, `LICENSE.txt` |
| `dist/agda-oxide.vsix` | The same files as a VS Code package                                                                                                           |

Both are reproducible: the same sources give the same bytes. The extension's
identifier is `ag2o.agda-oxide`; its version is `version` in `package.json`.
To install:

- `code --install-extension dist/agda-oxide.vsix` (or `codium`, `cursor`, …),
  which registers the extension and replaces an older version; or
- copy `dist/extension/` to
  `~/.vscode/extensions/ag2o.agda-oxide-<version>/` (`~/.vscode-oss/…` for
  VSCodium, `~/.vscode-server/…` on a remote host) and reload the window.

The extension starts the `ag2o` it finds on `PATH` unless
`ag2o.server.path` says otherwise.

## Tests

Unit tests cover the pure modules: the abbreviation engine, the hole scan,
capability parsing and goal lookup, `Display` rendering with escaping and
goal diffs, the infoview HTML and its content security policy, the webview
message parser, the keybinding table against `package.json`, the settings,
and the ZIP and VSIX writers. The integration test drives the real server
(`$AG2O`, else the Dune build, else `ag2o` on `PATH`, else it is skipped);
`AG2O_STRICT=1` fails when the server does not advertise a protocol
feature instead of accepting the degraded path:

```sh
AG2O=/path/to/ag2o AG2O_STRICT=1 pnpm --filter agda-oxide integration
```

The end-to-end suite, `src/e2e/suite.ts`, runs inside a downloaded VS Code
(by default the oldest that `engines.vscode` admits; `VSCODE_VERSION`
picks another) with the packaged extension and a real server. It checks
activation and the server connection, the server's goals, goal
navigation, the input method on typed keys, give through
`workspace/applyEdit` and the recheck, and the infoview's goal at the
cursor. VS Code and its profile stay under `dist/vscode_test/`. On Linux
without a display, run it under `xvfb-run -a`:

```sh
AG2O=/path/to/ag2o xvfb-run -a pnpm --filter agda-oxide e2e
```

| Module                                                                               | Responsibility                                             |
| ------------------------------------------------------------------------------------ | ---------------------------------------------------------- |
| `extension`                                                                          | Activation and wiring                                      |
| `client`                                                                             | The language client and the typed `ag2o/` requests         |
| `protocol`                                                                           | Protocol types, capability parsing, goal lookup            |
| `holes`                                                                              | Lexical scan for `?` and `{! !}`                           |
| `goals`                                                                              | Goals per document, decorations, navigation, the goal tree |
| `commands`, `goal_actions`                                                           | The Agda-mode command table and running it                 |
| `abbreviations`, `input_method`                                                      | The input method's engine and its editor side              |
| `render`, `infoview_html`, `infoview_messages`, `infoview_panel`, `webview/infoview` | The infoview                                               |
| `settings`, `status_text`, `status`                                                  | Settings and the status bar                                |

The infoview's rendering is interim: the shared infoview app of
`agda-oxide/editors/infoview/` replaces it, and this panel will host that
app's bundle. See [the decision record](../../../.x/decisions/2292_vscode_extension.md).
