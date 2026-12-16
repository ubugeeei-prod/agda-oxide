# Agda Oxide for VS Code

The VS Code client of `ag2o lsp`: diagnostics, hover, definitions and the
rest of the language server's features, plus the
[`ag2o/` protocol extension](../../lsp/interaction_protocol.md) for interactive proofs.

| Feature         | What it does                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              |
| --------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Language client | Starts `ag2o lsp` with the configured executable and include directories. **Agda: Restart language server** restarts it; the _Agda Oxide_ and _Agda Oxide Trace_ output channels show its log and, with `ag2o.trace.server`, the JSON-RPC traffic.                                                                                                                                                                                                                                                                                                                                        |
| Infoview        | The shared infoview of [`agda-oxide/editors/infoview/`](../infoview/README.md) in a panel beside the editor, following the cursor: the goal with its context and the changes since the last edit, the term at the cursor, the messages there, every goal, the command bar and the proof timeline. The extension hosts it: it answers the view's `infoview/connect` and `infoview/reveal`, relays its `ag2o/` requests and the server's advertised commands, and sends it the cursor, the theme, checks and diagnostics.                                                                   |
| Unicode input   | `\` starts an abbreviation, which stays underlined with a preview of its symbol until it is complete, a character ends it, Tab converts it, or the cursor leaves it: `\to` → `→`, `\bN` → `ℕ`. Completion lists the abbreviations that extend the one being typed and every candidate of it (`\r` offers all its arrows). Hovering a symbol tells how to type it. **Agda: Insert Unicode symbol** searches the whole table. The table is the server's `ag2o/abbreviations`, with the bundled copy of the same table as a fallback.                                                        |
| Commands        | The Agda-mode commands below, sent as the protocol's `workspace/executeCommand` requests. Edits come back through `workspace/applyEdit`. A query's result appears after the goal as ghost text until the next edit, with the whole text on hover and in the output channel.                                                                                                                                                                                                                                                                                                               |
| Goals           | One quiet mark per goal: a tint, its number as a chip, a gutter target. A code lens row above each line with a goal runs Auto, Give, Refine, Split or Type; inside a goal, quick fixes (Ctrl+. / Cmd+.) offer the proof search's checked fills and the same commands, as does the editor's context menu under **Agda**. The goal hover shows the type and the commands. The _Agda_ activity bar view lists the goals of every open document, and of the workspace's other Agda files from a scan of the disk (`ag2o.goals.workspaceScan`). Goals stay marked while a file does not parse. |
| Getting started | **Agda: Get started** opens a walkthrough: connecting to `ag2o`, goals and their commands, the infoview and Unicode input. **Agda: New Agda file** opens an example with goals.                                                                                                                                                                                                                                                                                                                                                                                                           |
| Syntax          | A TextMate grammar for highlighting until the server's semantic tokens arrive, comment and bracket configuration with `{! !}` and pragma auto-closing, and snippets.                                                                                                                                                                                                                                                                                                                                                                                                                      |
| Status bar      | A Codicon and the count that matters (errors, else goals); its tooltip links the infoview, the next goal, problems, **Agda: Commands and keys** and the output. The language status item beside the language mode shows the server and spins while checking. Clicking the item toggles the infoview.                                                                                                                                                                                                                                                                                      |

Without `capabilities.experimental.ag2o` the extension still works as a
plain LSP client: goals come from a lexical scan, the infoview shows the
diagnostics it is sent, and the goal commands say that the server does not
implement them.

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
one when the goal is empty. On every platform, the code lenses, quick fixes
(Ctrl+. / Cmd+.), the context menu and the editor title's **Check file** and
infoview buttons reach the same commands; **Agda: Commands and keys** lists
them all with their chords. Server hovers may link only ag2o's own commands.

## Try the examples

`ag2o editor examples ~/ag2o-examples` copies the interactive proving
examples into a folder: modules with holes and guided comments, from give
and case split to induction and proof search. Open the folder and start
with `holes_and_give.agda`; the walkthrough's goal step says the same.

## Settings

| Setting                                                           | Default                                          | Meaning                                                                 |
| ----------------------------------------------------------------- | ------------------------------------------------ | ----------------------------------------------------------------------- |
| `ag2o.server.path`                                                | `ag2o`                                           | The executable; a bare name is looked up on `PATH`                      |
| `ag2o.server.includeDirs`                                         | `[]`                                             | `--include` directories, relative to the first workspace folder         |
| `ag2o.server.extraArgs`                                           | `[]`                                             | Further arguments after `ag2o lsp`                                      |
| `ag2o.trace.server`                                               | `off`                                            | JSON-RPC tracing in the trace channel                                   |
| `ag2o.input.enabled`, `ag2o.input.leader`, `ag2o.input.languages` | on, `\`, `agda` and `markdown`                   | The input method                                                        |
| `ag2o.keybindings.agdaMode`                                       | `auto`                                           | `auto`, `always` or `never`                                             |
| `ag2o.infoview.autoOpen`                                          | on                                               | Open the infoview with an Agda file                                     |
| `ag2o.goals.workspaceScan`                                        | on                                               | Goals of unopened files in the goal tree (at most 2,000 files of 1 MiB) |
| `ag2o.goals.decorations`                                          | on                                               | Goal highlighting in the editor                                         |
| `ag2o.goals.codeLens`                                             | on                                               | The command row above lines with goals                                  |
| `ag2o.inlayHints.*`                                               | pattern variables, let bindings, ≤ 30 characters | Which inlay hints the server sends (after a restart)                    |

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

The build writes two outputs at stable paths, relative to this directory.
`dist/extension/` is checked in, as the infoview's build is, so that
`ag2o editor setup` embeds it without Node.js; the website workflow
rebuilds it and fails when the checked-in copy differs.

| Path                   | Contents                                                                                                                                                                                              |
| ---------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `dist/extension/`      | The unpacked extension: `package.json`, `out/extension.cjs`, `infoview/` (the shared infoview's build), `media/`, `syntaxes/`, `snippets/`, `language_configuration.json`, `README.md`, `LICENSE.txt` |
| `dist/agda-oxide.vsix` | The same files as a VS Code package                                                                                                                                                                   |

Both are reproducible: the same sources give the same bytes. The extension's
identifier is `ag2o.agda-oxide`; its version is `version` in `package.json`.
To install:

- `code --install-extension dist/agda-oxide.vsix` (or `codium`, `cursor`, …),
  which registers the extension and replaces an older version; or
- copy `dist/extension/` to (this is what `ag2o editor setup vscode` does)
  `~/.vscode/extensions/ag2o.agda-oxide-<version>/` (`~/.vscode-oss/…` for
  VSCodium, `~/.vscode-server/…` on a remote host) and reload the window.

The extension starts the `ag2o` it finds on `PATH` unless
`ag2o.server.path` says otherwise.

## Tests

Unit tests cover the pure modules: the abbreviation engine, the hole scan,
capability parsing and goal lookup, the infoview host's message routing
and its content security policy, the keybinding table against
`package.json`, the settings, and the ZIP and VSIX writers. The integration test drives the real server
(`$AG2O`, else the Dune build, else `ag2o` on `PATH`, else it is skipped);
`AG2O_STRICT=1` fails when the server does not advertise a protocol
feature instead of accepting the degraded path:

```sh
AG2O=/path/to/ag2o AG2O_STRICT=1 pnpm --filter agda-oxide integration
```

The end-to-end suite, `src/e2e/suite.ts`, runs inside a downloaded VS Code
(by default the oldest that `engines.vscode` admits; `VSCODE_VERSION`
picks another) with the packaged extension and a real server. It checks
activation and the server connection, the server's goals, the goals of an
unopened file, the walkthrough and new-file commands, goal navigation, the input method on typed keys, give through
`workspace/applyEdit` and the recheck, and the infoview's goal at the
cursor. VS Code and its profile stay under `dist/vscode_test/`. On Linux
without a display, run it under `xvfb-run -a`:

```sh
AG2O=/path/to/ag2o xvfb-run -a pnpm --filter agda-oxide e2e
```

| Module                              | Responsibility                                                                   |
| ----------------------------------- | -------------------------------------------------------------------------------- |
| `extension`                         | Activation and wiring                                                            |
| `client`                            | The language client and the typed `ag2o/` requests                               |
| `protocol`                          | Protocol types, capability parsing, goal lookup                                  |
| `holes`                             | Lexical scan for `?` and `{! !}`                                                 |
| `goals`, `workspace_goals`          | Goals per document and in unopened files, decorations, navigation, the goal tree |
| `commands`, `goal_actions`          | The Agda-mode command table and running it                                       |
| `abbreviations`, `input_method`     | The input method's engine and its editor side                                    |
| `infoview_host`, `infoview_panel`   | Hosting the shared infoview                                                      |
| `results`                           | Query results as ghost text                                                      |
| `settings`, `status_text`, `status` | Settings and the status bar                                                      |

See [the decision record](../../../.x/decisions/2292_vscode_extension.md).
