# 2287. Ship Neovim, Emacs, Helix and Zed clients beside the server

Owner goal, 2026-12-16: editor integration richer than Lean 4's VS Code
extension in every editor, set up from the `ag2o` CLI. This record covers
the Neovim, Emacs, Helix and Zed clients in `agda-oxide/editors/`. The
protocol they speak is
[2285](2285_editor_interaction_protocol.md). VS Code and `ag2o editor setup`
are separate lanes.

## Decision

- Each editor has one directory, `agda-oxide/editors/<editor>/`, laid out
  as that editor loads it, so setup copies the directory without
  rearranging it. Each README lists what goes where and the configuration
  that enables it. Tests, `dune` files and READMEs are not installed.
- The clients use only what the editor ships. Neovim 0.10 or later uses
  the built-in LSP client, `vim.ui.select` and extmarks. Emacs 29 or later
  uses `eglot`, `quail` and `transient`. Neither needs a plugin manager or a
  package archive. Optional completion plugins (nvim-cmp, blink.cmp) get
  a source module when they are present.
- Clients detect features. The `ag2o` extension is used only when
  `capabilities.experimental.ag2o.version` is a version the client knows.
  Each optional request is sent only when its member is advertised.
  Commands are sent only when they are in `commands`. Standard features
  are enabled when their provider is advertised: inlay hints, code lenses
  and completion. Without the extension, holes come from a lexical scan,
  and the infoview shows hover and line diagnostics.
- The bundled `abbreviations.json` in each client directory is the
  server's `ag2o/abbreviations` reply, generated from `agda-oxide/input/`.
  A Dune `diff` rule fails when a copy differs; `dune promote` refreshes
  it. A client prefers the live reply when the server advertises
  `abbreviations`.
- Filenames stay `snake_case`, including Emacs Lisp: `ag2o.el` provides
  `ag2o` and `ag2o_infoview.el` provides `ag2o_infoview`. Emacs only
  requires the provided feature to match the file name. The `ag2o-` prefix
  of every function and variable keeps the Emacs naming convention. Files
  whose names a tool fixes keep them: Zed's `extension.toml` and
  `Cargo.toml`, and Helix's `languages.toml`.
- Editor tests are written in the editor's language: Lua run with
  `nvim --headless -l`, and ERT run with `emacs --batch`. Each client
  directory's `dune` defines an `editors` alias that runs them, and
  attaches it to `runtest` only when `%{bin-available:…}` finds the editor.
  `./x test` therefore runs them on machines with the editor installed. No
  shell or Python task logic is added. Helix and Zed TOML is checked by
  parsing it in the same suites.

## Rationale

A client that talks to an in-process stub server covers the client's
logic without depending on the server's progress. The stub is given to
Neovim's `vim.lsp.start` as `cmd`. It checks argument building, edit
application through `workspace/applyEdit`, infoview rendering and the
fallbacks. Tests against the real `ag2o lsp` are separate and need a built
executable.

Generating the bundled table from the server's library keeps one source
of truth, as 2285 requires, while letting a client expand abbreviations
before the server starts or when it is an older build.

Gating `runtest` on the editor binary keeps CI green on runners without
Neovim or Emacs. The alias is still explicit and can be required where
the editors are installed.

## Evidence

- `nvim --headless --clean -l agda-oxide/editors/neovim/test/run.lua`
  passes 24 cases on Neovim 0.12.5. The cases cover UTF-16 conversion,
  Display layout, infoview rendering, folds and differences, and typed
  Unicode input. They also cover hole scanning, command arguments,
  completion ranking, and a stub session: goal decorations, cursor-following
  infoview, give with an applied edit, a query result, refresh on
  `ag2o/didCheck`, the server table, version rejection and the plain-LSP
  fallback.

## Open questions

- CI does not install Neovim or Emacs, so the editor suites run only
  locally and on the Testbox. Adding both to the flake's CI shell would
  make them required.
- Helix has no client-side extension API. It can show only what standard
  LSP carries: hover, code actions, inlay hints and completion.
