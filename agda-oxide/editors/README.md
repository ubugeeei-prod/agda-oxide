# Editor clients

Each editor's client lives in its own directory, laid out as the editor
loads it. Every client speaks `ag2o lsp` and the
[interaction protocol](../lsp/interaction_protocol.md).

| Editor | Client | Needs |
| --- | --- | --- |
| Neovim | [neovim/](neovim/README.md) | Neovim 0.10 |
| Emacs | [emacs/](emacs/README.md) | Emacs 29.1 (Eglot) |
| Helix | [helix/](helix/README.md) | Helix |
| VS Code | [vscode/](vscode/README.md), built to `vscode/dist/extension` | VS Code 1.91 |
| Zed | [zed/](zed/README.md) | Zed and `rustup` |

## Editor setup

`ag2o editor` installs the clients bundled in the executable and wires
them to this `ag2o`. A single binary is enough and no network access is
needed.

```sh
ag2o editor setup [EDITOR...|all] [--dry-run] [--print] [--force]
ag2o editor update [--dry-run]
ag2o editor status [EDITOR...]
ag2o editor doctor [EDITOR...]
ag2o editor uninstall EDITOR...|all [--dry-run]
ag2o editor list
ag2o editor examples DIR [--dry-run] [--force]
```

Editors are `vscode`, `neovim`, `emacs`, `helix` and `zed` (also `code`,
`nvim` and `hx`). The subcommands and editor names are fixed words, and
`ag2o editor list` prints the names for shell completion.

- `setup` with no editor sets up every editor it finds: its command is on
  `PATH` or its configuration directory exists. An editor whose client is
  not bundled in this build is skipped with a note. Naming such an editor
  is an error.
- `--dry-run` prints every change. For an edited file it prints the
  removed and added lines. `--print` prints the configuration that setup
  would add, so you can paste it yourself. Neither writes anything.
- `update` sets up again every editor that has a manifest. Run it after
  upgrading or moving `ag2o`.
- `status` reports for each editor whether it is not found, found but not
  set up, current, or outdated, with the reason.
- `doctor` runs `ag2o lsp` through an `initialize`, `shutdown` and `exit`
  exchange and reports the protocol version it advertises. It checks the
  editor versions (Neovim 0.10, Emacs 29.1) and reports asset or server
  skew. It also reports a configured server that no longer exists. Each
  problem comes with a fix. The status is 1 when a check fails.
- `uninstall` deletes the files setup installed, removes its blocks and
  settings, and removes the manifest.
- `examples` copies the [interactive proving examples](examples/README.md)
  into `DIR`: modules with holes and guided comments, from give and case
  split to induction and proof search. It needs no home directory. A copy
  that you edited is kept unless you pass `--force`, which backs it up
  first.

Common options: `--prefix DIR` treats `DIR` as the home directory, ignores
`HOME` and the XDG variables, and runs no editor command, for staging and
tests. `--server PATH` configures another executable. `--color
auto|always|never` controls color (`NO_COLOR` is honored).

### What setup changes

| Editor | Installed files | User configuration |
| --- | --- | --- |
| Neovim | `neovim/` into the start package `site/pack/ag2o/start/ag2o` under Neovim's data directory, plus a generated `plugin/ag2o_setup.lua` | None. The generated script sets the client's default server command. Options passed to `require("ag2o").setup` still win. `vim.g.ag2o_manual = true` turns it off. |
| Emacs | `emacs/` into `ag2o/emacs` under the data directory | A managed block in the init file Emacs reads (`~/.emacs.el`, `~/.emacs`, `~/.emacs.d/init.el` or `$XDG_CONFIG_HOME/emacs/init.el`). It adds the `load-path` entry and sets `ag2o-program`, unless Customize saved one. Then it loads `ag2o`. |
| VS Code | The built extension into `ag2o.agda-oxide-VERSION` in the extensions directory of each installed variant: VS Code, Insiders, VSCodium and Cursor | The `ag2o.server.path` member of the variant's user `settings.json` |
| Helix | None | A managed block in `languages.toml` with the bundled `ag2o` server, pointed at this executable, and the `agda` language. Another block in `config.toml` adds the `space A` keys, unless `space A` is already bound. Setup warns when another Agda entry may take precedence. |
| Zed | The extension into `ag2o/zed/ag2o` under the data directory, from which Zed's `zed: install dev extension` builds it once | The `lsp.ag2o.binary` member of Zed's `settings.json` |

The data directory is `~/Library/Application Support/ag2o` on macOS,
`$XDG_DATA_HOME/ag2o` on Linux and `%LOCALAPPDATA%\ag2o` on Windows. It
holds one manifest per editor in `editors/`. A manifest lists the files,
blocks, settings and extensions that setup installed. It also records
the digest of the bundled assets and the server path.

A managed block sits between two marker comments:

```toml
# >>> ag2o editor setup: managed by `ag2o editor setup`; edits are replaced
[language-server.ag2o]
command = "/usr/local/bin/ag2o"
args = ["lsp"]
…
# <<< ag2o editor setup <<<
```

Setup never rewrites a user file wholesale:

- Before it changes a file that already exists, setup writes a copy to
  `FILE.ag2o-backup`.
- Only the block, or the one JSON settings member, changes. Comments and
  trailing commas in JSON settings are kept.
- A second block or unbalanced markers stop setup for that editor.
- A file that setup would own but did not install is left alone. With
  `--force`, setup backs it up and replaces it.
- Running setup again changes nothing when nothing changed. A file that
  newer assets drop is removed, and emptied directories go with it.

The server is the running executable. If a link on `PATH` resolves to
it, such as a package manager's `bin/ag2o`, setup uses the link instead,
which survives upgrades.

### Embedded assets

The Dune rule in [setup/assets](setup/assets/dune) runs
[`.x/embed`](../../.x/embed/embed.ml) at build time. It embeds every
client file below these directories into the `Editor_assets` module.
Tests, `dune` files, READMEs and build outputs are left out. VS Code
loads the bundle that its build writes, so the rule embeds
`vscode/dist/extension` under `vscode/`. A build that cannot see that
directory carries no VS Code client, and setup says so. The digest
of the embedded files identifies an installation, so `status` and
`doctor` notice an installation made by another build. Adding a file to a
client directory adds it to the next build.

The planning library, [setup/](setup/), is pure. It decides every change
from the bundled files, the environment and the current file contents.
[`agda-oxide/bin/cli_editor.ml`](../bin/cli_editor.ml) reports and
applies the plan through the CLI's I/O effects.
