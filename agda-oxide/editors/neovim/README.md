# Neovim client

A Neovim plugin for `ag2o lsp`. It needs Neovim 0.10 or later and uses the
built-in LSP client. It depends on no other plugin.

## Install

Copy the files in this directory into a package directory on
`packpath`. `ag2o editor setup neovim` does this.

```
~/.local/share/nvim/site/pack/ag2o/start/ag2o/
  abbreviations.json     bundled Unicode input table
  ftdetect/ag2o.lua      .agda and .lagda.md → filetype agda
  ftplugin/agda.lua      buffer options; starts ag2o for the buffer
  plugin/ag2o.lua        :Ag2o command, highlight groups
  lua/ag2o/*.lua         the plugin
```

The `test/` directory, `dune` and this README are not needed at runtime.
Neovim loads the plugin at startup. Calling `setup` is optional:

```lua
require("ag2o").setup({
  cmd = { "ag2o", "lsp" },          -- or a path to the executable
  include = {},                     -- extra --include directories
  infoview = { layout = "split", position = "right", width = 56, auto_open = true, diff = true },
  goals = { virtual_text = true },  -- goal types at the end of each hole's line
  keymaps = true, input = true,
  inlay_hints = true, code_lens = true, completion = true,
})
```

Set `vim.g.ag2o_autostart = false` before an Agda buffer opens to start
the client yourself with `require("ag2o").attach(buffer)`.

## Features

| Feature | How |
| --- | --- |
| Diagnostics, hover, definition, highlights, symbols, folding, selection ranges, formatting, semantic tokens, code actions | Built-in LSP client |
| Inlay hints, code lenses, LSP completion | Enabled when the server advertises them |
| Infoview | A split or floating window that follows the cursor. It shows the goal, its context and the term type at the cursor. It also shows diagnostics, messages and the last query result. Changed context entries are highlighted and marked in the sign column: `+` added, `~` changed, `-` removed. Hidden entries fold closed. |
| Goal decorations | Each hole is highlighted and shows `?id : type` at the end of its line. Away from a goal, the infoview lists every goal with a link to its hole. `require("ag2o").statusline()` gives `?3`, or `✓` when no goal is left, for `'statusline'`. |
| Interaction commands | Give, refine, case split, infer, normalize, auto, solve and elaborate-and-give run through `workspace/executeCommand` |
| Proof search | With the server's `synthesis`, `<LocalLeader>p` lists the checked fills of `ag2o/fills` with their costs and gives the chosen one. The server's completion inside goals offers the same fills. |
| Unicode input | Type `\` followed by an abbreviation such as `\to` or `\bN`. It converts once no longer abbreviation can continue it, or when the next character cannot. The table comes from `ag2o/abbreviations` when the server offers one, otherwise from `abbreviations.json` |
| Completion | Inside a goal, context names, ranked by how well their type fits the goal. After `\`, symbols. Use `<C-x><C-u>` (`completefunc`), the nvim-cmp source `ag2o` or the blink.cmp module `ag2o.blink` |
| Pickers | Goals and Unicode symbols through `vim.ui.select` |
| Browser infoview | `<LocalLeader>w` asks the server for the [shared web infoview](../infoview/README.md), which Neovim opens with `vim.ui.open`. The cursor is then sent as `ag2o/cursor`. |
| Health | `:checkhealth ag2o` |

Without `capabilities.experimental.ag2o`, holes are found lexically. The
infoview then shows hover and line diagnostics, and the interaction
commands report that the server does not offer them.

## Keymaps

Buffer-local, under `<LocalLeader>` (Agda mode's `C-c C-…` letters). ag2o
maps only keys that are still free, so mappings the user already made win,
and it leaves standard motions, `iskeyword` and insert-mode keys alone.
`]g` and `[g` are added when free; `goal_motions = false` drops them.
With a count, the goal commands pass a mode: no count uses the command's
default. `1` is instantiated, `2` normalised and `3` head normal.

| Keys | Action | Keys | Action |
| --- | --- | --- | --- |
| `l` | load: refresh goals and the infoview | `a` | auto: give the cheapest checked fill |
| `,` | goal type and context | `e` | elaborate and give |
| `<Space>` | give | `f` / `]g` | next goal |
| `r` | refine | `b` / `[g` | previous goal |
| `c` | case split | `?` | goal picker |
| `d` | infer type | `i` | toggle the infoview |
| `n` | normalize | `u` | Unicode symbol picker |
| `s` | solve: give the only checked fill | `w` | open the browser infoview |
| `p` | choose a proof search fill | | |

In the infoview: `<CR>` or `gd` jumps to the definition of a name, `c`
case splits on the context variable under the cursor, `g<Space>` gives it,
`H` toggles hidden entries, `za` toggles a fold, and `q` closes the view.

`:Ag2o {action} [expression]` runs any action by name, for example
`:Ag2o infer_type suc zero` or `:2Ag2o goal_type_and_context`.

## Try the examples

`ag2o editor examples ~/ag2o-examples` copies the
[interactive proving examples](../examples/README.md) into a folder:
modules with holes and guided comments, from give and case split to
induction and proof search. Open `holes_and_give.agda` first.

## Highlight groups

Every group is defined with `default = true`, linked to a standard group:
`Ag2oGoalText`, `Ag2oGoal`, `Ag2oGoalType`, `Ag2oAbbreviation`, `Ag2oHeader`,
`Ag2oDiffAdded`, `Ag2oDiffChanged`, `Ag2oDiffRemoved`, and one per span kind
(`Ag2oConstructor`, `Ag2oFunction`, `Ag2oDatatype`, …).

## Tests

```
nvim --headless --clean -l test/run.lua
```

The tests use an in-process stub server, `test/stub_server.lua`, given to
`vim.lsp.start` as `cmd`. They check UTF-16 conversion and Display layout.
They check infoview rendering, folds and differences, and Unicode input as
typed keys. They also check hole scanning, command arguments, completion
ranking, and a session that decorates goals, follows the cursor, gives
with an applied edit, shows a query result, refreshes on `ag2o/didCheck`,
opens the browser infoview, and falls back to plain LSP.
`test/server_test.lua` drives the real `ag2o lsp` named by `AG2O`: protocol
negotiation, the server's table, diagnostics, hover, and goals in the
infoview. `dune build @runtest` runs every suite with the built server when
`nvim` is on `PATH`. `dune build @agda-oxide/editors/neovim/editors` runs
them on demand. They pass on Neovim 0.10.4, 0.12.5 and 0.13.0.
