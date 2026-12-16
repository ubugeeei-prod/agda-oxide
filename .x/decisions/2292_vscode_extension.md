# 2292. Build the VS Code extension with the site's toolchain

Owner goal, 2026-12-16: editor integration richer than Lean 4's VS Code
extension, set up from the `ag2o` CLI. This record covers the VS Code client
in `agda-oxide/editors/vscode/`. The protocol is
[2285](2285_editor_interaction_protocol.md); the other editors are
[2287](2287_terminal_editor_clients.md).

## Decision

- The extension is a package of the site's pnpm workspace:
  `web/pnpm-workspace.yaml` lists `../agda-oxide/editors/vscode`. It shares
  `web/pnpm-lock.yaml`, Node, pnpm and Vite+ with the site, so the website
  workflow's `pnpm check`, `pnpm unit` and `pnpm build` cover it with no new
  tool or lockfile. pnpm accepts a workspace package outside the workspace
  root; the probe below shows the lockfile records it as an importer.
- One runtime dependency, `vscode-languageclient` 12.0.0, pinned. Vite+
  bundles it into `out/extension.cjs`, so the package ships no
  `node_modules`. `@types/vscode` 1.91.0 matches `engines.vscode`
  `^1.91.0`, the client's own minimum.
- The `.vsix` is written by `scripts/package.ts` with a 100-line ZIP writer
  on Node's `zlib`, not `@vscode/vsce`, which would add about 100
  transitive packages. Entries are sorted and stamped 1980-01-01, so the
  package is reproducible byte for byte. The build writes
  `dist/extension/` (the unpacked extension) and `dist/agda-oxide.vsix` at
  fixed paths for `ag2o editor setup`; the README documents both install
  routes (`code --install-extension`, or copying to
  `~/.vscode/extensions/ag2o.agda-oxide-<version>/`).
- `dist/extension/` is checked in, as the infoview's `dist/` is
  ([2293](2293_universal_infoview.md)), so that
  [2297](2297_editor_setup.md)'s `ag2o editor setup` embeds it through
  Dune without Node.js. `dist/dune` admits only that directory to Dune;
  the intermediates, the `.vsix` and the end-to-end VS Code download stay
  ignored beside it. The bundle is minified (515 kB instead of 1 MB) to
  keep the checked-in copy and its diffs small. The website workflow
  rebuilds it after `@ag2o/infoview`, which the package lists as a
  development dependency for that order, and fails when the checked-in
  copy differs or has untracked files.
- Package scripts are TypeScript run by Node's type stripping or by Vite+,
  like the site's configuration. No shell or Python task logic.
- The bundled `abbreviations.json` is the server's `ag2o/abbreviations`
  reply. Its Dune `diff` rule compares it with the Neovim client's
  generated expectation, as the Emacs client does. The live reply replaces
  it when the server advertises `abbreviations`.
- Features are detected from `capabilities.experimental.ag2o` with a known
  `version`. Without it the extension is a plain LSP client with a lexical
  goal scan, and the goal commands say they are unsupported.
- Keybindings never shadow platform keys. Agda's `C-c` chords apply only in
  Agda editors without a selection, so Ctrl+C keeps copying. On Linux and
  Windows, Ctrl+C copies the line even without a selection, so
  `ag2o.keybindings.agdaMode` defaults to `auto`, which binds the chords on
  macOS only; `always` binds them everywhere. Tab converts an abbreviation
  only while one is pending, outside suggestions and snippets. A test checks
  every contributed binding against these rules. The input method only acts
  on single code-point insertions, so IME composition, which replaces its
  own text, never triggers a replacement.
- The panel hosts the shared infoview ([2293](2293_universal_infoview.md))
  instead of rendering its own: the package copies its checked-in build to
  `infoview/`. The extension answers `infoview/connect` and
  `infoview/reveal`, sends the cursor, theme, capabilities, checks and
  diagnostics, and relays the view's requests. The relay admits only
  `ag2o/` requests and the commands the server advertised, since a webview
  is untrusted input; the page's policy admits only the extension's copy of
  the script and stylesheet. An interim renderer of the extension's own
  preceded it and was removed when the shared app landed.
- Results of query commands run from the editor appear after the goal as
  ghost text until the next edit, with the whole text on hover and in the
  output channel; the infoview's command bar shows its own results.

## Rationale

VS Code requires a JavaScript extension host. The site already pins Node
24, pnpm 12 and Vite+ in CI, so a second toolchain or lockfile would only
duplicate the supply-chain review of
[1487](1487_web_workspace.md). Bundling keeps the installed package to 12
files and makes the setup command a copy.

Lean 4's extension shows the goal at the cursor beside the editor; Agda's
Emacs mode puts the same goal and context in a buffer and binds the
interaction commands to `C-c` chords. The extension takes both: the panel
follows the cursor, and the chords send the protocol's commands.

## Evidence

- Probe: a workspace whose `pnpm-workspace.yaml` lists `../ext` installs it
  and records `../ext` under `importers` with pnpm 12.
- `vp build` bundles the extension in 0.2 s: `out/extension.cjs` is 986 kB,
  `out/infoview.js` 5.5 kB. Packaging twice gives the same SHA-1.
- `code --extensions-dir … --install-extension dist/agda-oxide.vsix` with
  VS Code 1.149 installs it as `ag2o.agda-oxide-0.1.0`.
- 66 unit tests pass. The 7 integration tests drive the Dune-built
  `ag2o lsp` at a1a6a568e with `AG2O_STRICT=1`, so every protocol feature
  they use must be advertised: the unsolved-goal diagnostics and
  `ag2o/goals` match the lexical scan's goals, `ag2o/infoview` renders the
  goal at the cursor, `ag2o/abbreviations` matches the bundled table,
  `ag2o.give` edits through `workspace/applyEdit` and the recheck reports
  one goal, a stale version is rejected with -32602, and shutdown exits 0.
- `@vscode/test-electron` 3.1.0 (development only) runs
  `src/e2e/suite.ts` in VS Code 1.91.0, the oldest `engines.vscode`
  admits, under `xvfb-run` on the test box against the Dune-built server.
  Its first run found that `sendRequest(method, params, undefined)` sends
  `[params, null]` (vscode-jsonrpc gathers every argument after the
  method), which the server rejected with "expected an object"; the client
  now passes a token only when it has one. All 7 cases then pass:
  activation, the server's goals, navigation, the input method on typed
  keys, give and the recheck, and the infoview's goal at the cursor. With
  the shared infoview hosted, the last case checks that the view's
  `ag2o/infoview` request went through the relay. Later cases cover the
  goal tree's scan of an unopened file and the walkthrough and new-file
  commands; all 9 pass.
- Checking in the build made VS Code bundled, which an `ag2o editor status`
  test still expected to be absent; the test now expects "not found".
  The website workflow's rebuild check passed on CI.
- The build on the test box (Linux, Node 22) gives the same bytes for every
  file of `dist/extension/` as on macOS (Node 26).
- `ag2o editor setup vscode --dry-run` on the test box lists the extension's
  files under `~/.vscode/extensions/ag2o.agda-oxide-0.1.0/`.
- The server sends `ag2o/didCheck` only to a client that declares
  `capabilities.experimental.ag2o`, so the client registers a static
  feature declaring `{ version: 1 }`.

## Open questions

- The end-to-end suite downloads VS Code, so it is not part of `pnpm unit`
  or the website workflow. It could join a workflow that already builds
  `ag2o`, under `xvfb-run`.
- The protocol's `shutdown` request: the server answers `params: null`
  with `-32600` and a null id. VS Code omits the params, so the client is
  unaffected; the integration harness does the same.
