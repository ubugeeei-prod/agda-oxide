# 2297. Set up editors from the ag2o executable

Owner goal, 2026-12-16: users set up every editor integration from the
`ag2o` CLI, as easily as Lean 4's VS Code extension. This record covers
`ag2o editor` and the embedding of the client assets. The clients are
[2287](2287_terminal_editor_clients.md) and
[2292](2292_vscode_extension.md), and the protocol is
[2285](2285_editor_interaction_protocol.md).

## Decision

- `ag2o editor setup|update|status|doctor|uninstall|list` lives in
  `agda-oxide/bin/cli_editor.ml`. The pure planning library is
  `agda-oxide/editors/setup/` (`agx-editors.setup`). It has host paths per
  platform, managed blocks and JSON-with-comments member edits, the
  install manifest, per-editor recipes and the plan. A plan lists every
  write, deletion, pruned directory and editor command before anything
  runs. `--dry-run` and `--print` show the same plan that setup applies.
- User files change only inside a marked block (Lua, Emacs Lisp, TOML) or
  through one JSON member (VS Code and Zed settings). Setup writes
  `FILE.ag2o-backup` before it changes an existing file. Neovim needs no
  user file at all: a generated script in the start package changes the
  client's default command. The `# >>> … >>>` markers follow conda's
  `conda init` block, so users recognize the convention.
- A manifest per editor in ag2o's data directory records the installed
  files, blocks, members and extensions. It also records the asset digest
  and the server path. `update`, `status` and `uninstall` act on the
  manifest alone. A file that exists, differs and is not in the manifest
  is refused unless `--force` holds. A forced replacement is backed up
  first.
- The server path is the running executable, or a link on `PATH` that
  resolves to it. This follows `rustup`'s use of a stable proxy path, so
  an upgrade managed by Homebrew or Nix does not leave editors pointing at
  a removed store path.
- Editor assets are embedded at build time. A Dune rule runs
  `.x/embed/embed.exe` over the client directories and compiles the
  generated `Editor_assets` module. Only file kinds that an editor loads
  are kept, so build outputs beside the sources (a rule's `.expected`
  file) never change the digest. The generator is a development tool in
  `.x/`, and no production library depends on it.
- The process root gains `Environment`, `Executable` and `Entry` reads
  and the `make_directories`, `remove_entry`, `run_process` and
  `exchange_lsp` operations through `Cli_io`. `exchange_lsp` frames
  messages with `Json_rpc` at the root, so the doctor's handshake keeps
  framing at the executable boundary. The pure C wrapper text and the
  clean-header predicates moved to `Cli_link` and `Cli_clean`, which keeps
  `agx.ml` under 666 lines.
- `--prefix DIR` replaces the home directory, ignores every variable and
  runs no editor command. Tests use it or an isolated `HOME`, so they never
  reach a real configuration.

## Rationale

A plan computed from file contents makes dry runs exact and makes
idempotency a plain comparison. A second run produces an empty plan.
Keeping user edits to one block or member and recording them makes
uninstall precise. Removing the block from a file that held only the
block deletes the file, so a created `init.el` does not stay behind empty.

Embedding through an OxCaml generator keeps task logic out of the shell
and lets a single binary set up an editor offline. The digest tells
`status` and `doctor` when an installation came from another build.

## Evidence

- `dune build @agda-oxide/editors/runtest` passes the host-path, text-edit,
  manifest, recipe, plan and embedded-asset suites. They cover macOS,
  Linux and Windows layouts and XDG overrides. They cover the
  block round trip, JSON edits with comments, trailing commas and nested
  paths, and malformed inputs. They also cover idempotency, forced
  replacement with a backup, stale asset removal and pruning that stops at
  configuration roots, and exact uninstall.
- `cli_editor_test` runs the command through a fake host. It covers
  usage, a dry run that writes nothing, `--print`, write order with the
  manifest last, refusal of an unbundled editor, status and the doctor's
  handshake. `cli_editor_host_test` covers the search path, the server
  link and the order of applied changes. The `editor` section of
  `agx_test` runs the real binary with an isolated `HOME`. It sets up the
  detected Emacs and Helix, checks the backup and a second run that
  changes nothing, then runs status, the real `ag2o lsp` handshake in
  `doctor`, and an uninstall that restores both files byte for byte.
- The I/O audit, import audit, formatting and self-check pass. The new
  specifications check with Agda 2.8.0.

## Open questions

- VS Code is set up by copying the built extension into each installed
  variant's extensions directory, as [2292](2292_vscode_extension.md)
  documents, and by setting `ag2o.server.path`. The build writes
  `vscode/dist/extension` with pnpm, and Dune does not see `dist/`, so
  ordinary builds carry no VS Code client until the built extension is
  checked in, as the infoview's `dist/` is. Installing through
  `code --install-extension` needs a `.vsix` and an OxCaml ZIP writer.
  `Extension` targets and their uninstall commands are already planned and
  recorded.
- Zed installs local extensions only through its command palette. Setup
  copies the extension to a stable directory and prints that step. The
  first installation and the rebuild after `update` stay manual.
- Setup does not prompt. Scripts and interactive use run the same
  command, and `--dry-run` previews it.
- On Windows, the search path tries `.exe`, `.cmd` and `.bat`. Starting a
  `.cmd` launcher such as `code.cmd` through `create_process` is untested.
