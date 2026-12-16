# Zed extension

A Zed extension that runs `ag2o lsp` for Agda files and highlights them
with tree-sitter-agda.

## Install

Zed installs local extensions from a directory: open the command palette,
run `zed: install dev extension` and choose a copy of this directory. Zed
compiles `src/ag2o.rs` to WebAssembly with the Rust toolchain from
`rustup`, and fetches the grammar pinned in `extension.toml`. `ag2o editor
setup zed` copies the files and prints these steps.

| File | Purpose |
| --- | --- |
| `extension.toml` | Extension metadata, the `ag2o` language server and the pinned grammar |
| `Cargo.toml`, `src/ag2o.rs` | Starts `ag2o lsp`: `lsp.ag2o.binary.path` when set, otherwise `ag2o` on `PATH` |
| `languages/agda/config.toml` | The `Agda` language: `.agda` and `.lagda.md`, comments, brackets |
| `languages/agda/highlights.scm`, `brackets.scm` | Tree-sitter queries |

Settings, in Zed's `settings.json`:

```json
{
  "lsp": { "ag2o": { "binary": { "path": "/path/to/ag2o", "arguments": ["lsp"] } } },
  "languages": { "Agda": { "inlay_hints": { "enabled": true } } }
}
```

## What Zed shows

| Feature | In Zed |
| --- | --- |
| Diagnostics, including each unsolved goal | Inline, in the diagnostics panel, `F8` to move between them |
| Hover: the type of a name | Hover popover |
| Go to definition, references, document highlights, outline from symbols | Standard LSP features |
| Formatting | `editor: format` |
| Proof actions, and give, refine and case split when offered as code actions | `cmd-.` code actions |
| Inlay hints, completion | When the server advertises them |

Zed's extension API runs no code in the editor: an extension supplies the
server command, languages and queries. It cannot add an infoview panel,
goal decorations, commands that send `ag2o/` requests, or an input method.
Interaction therefore goes through standard code actions. Zed highlights
with tree-sitter. For the infoview, open the browser view that `ag2o lsp`
serves (see [`../infoview`](../infoview/README.md)): start the server with
`"lsp": { "ag2o": { "binary": { "arguments": ["lsp", "--infoview"] } } }` in
Zed's settings, and the page opens beside the editor and follows the
positions Zed sends with hovers, highlights, code actions and edits.

The queries are adapted from tree-sitter-agda's `queries/highlights.scm`
(MIT, Copyright (c) 2018 LUA Ting-Gan). They use Zed's capture names.

## Try the examples

`ag2o editor examples ~/ag2o-examples` copies the
[interactive proving examples](../examples/README.md) into a folder:
modules with holes and guided comments, from give and case split to
induction and proof search. Open `holes_and_give.agda` first.

## Checks

`cargo build --release --target wasm32-wasip1`, `cargo clippy` and `cargo
fmt --check` pass with `zed_extension_api` 0.7.0. `tree-sitter query`
accepts both query files against the pinned grammar.
