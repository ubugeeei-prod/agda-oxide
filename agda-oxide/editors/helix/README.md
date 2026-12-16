# Helix configuration

Helix has a built-in LSP client and an `agda` language with the
tree-sitter-agda grammar, but no plugin API. These files add `ag2o lsp` as
the language server and suggest keys. There is nothing to compile.

## Install

The files are snippets to merge, named so that a copy never replaces
Helix's own configuration files. `ag2o editor setup helix` writes the
language server block into `languages.toml` itself. To merge by hand:

| File | Merge into | Contents |
| --- | --- | --- |
| `ag2o_languages.toml` | `~/.config/helix/languages.toml`, or a project's `.helix/languages.toml` | The `ag2o` server and the `agda` language: `.agda` and `.lagda.md` files, comments, two-space indent |
| `ag2o_keys.toml` | `~/.config/helix/config.toml` | Keys under `space A` for ag2o's LSP features |

Helix merges a `[[language]]` entry with the built-in one of the same name.
Run `hx --grammar fetch && hx --grammar build` once if the Agda grammar is
missing. Then check the setup with `hx --health agda`, which should show
`✓ ag2o` and the tree-sitter parser.

## What Helix shows

| Feature | In Helix |
| --- | --- |
| Diagnostics, including each unsolved goal | Inline and in `space d` / `space A e`; `]d` and `[d` move between them |
| Hover: the type of a name | `space k` or `space A k` |
| Go to definition and references, document highlights | `gd`, `gr`, `space A d`, `space A r` |
| Document symbols | `space s` |
| Formatting | `:format` (`auto-format` is off) |
| Proof actions (checked hole fills), and give, refine and case split when the server offers them as code actions | `space a` / `space A a` |
| Inlay hints, when the server advertises them | `:toggle lsp.display-inlay-hints` (`space A h`) |
| Completion, when the server advertises it | Helix's completion menu |
| Server commands | `:lsp-workspace-command` (`space A c`) lists them |

Helix highlights with tree-sitter and does not read LSP semantic tokens.
It has no custom UI. It cannot show an infoview panel, goal types beside
holes, code lenses or a Unicode input method. It also cannot send the
`ag2o/` requests. `:lsp-workspace-command` runs a command without
arguments, so the `ag2o.*` interaction commands need code actions instead.
For the full infoview, open the browser view that `ag2o lsp` serves (see
[`../infoview`](../infoview/README.md)) with `space A i`, which runs
`:lsp-workspace-command ag2o.openInfoview`, or start the server with
`args = ["lsp", "--infoview"]` to open it with every session. It follows
the cursor through the positions Helix already sends: hovers, highlights,
code actions and edits. Type Unicode with the system input method or
the browser view's symbol table.

## Try the examples

`ag2o editor examples ~/ag2o-examples` copies the
[interactive proving examples](../examples/README.md) into a folder:
modules with holes and guided comments, from give and case split to
induction and proof search. Open `holes_and_give.agda` first.
