# Unicode input

`Input` is Agda's input method as data: the abbreviations an editor expands
after a backslash, such as `\to` for `→`, `\bN` for `ℕ` and `\==` for `≡`.
It is the one table every editor integration uses. The language server
answers `ag2o/abbreviations` with `Input.json`, and editor setup embeds the
same JSON for clients that cannot send custom requests. See the
[protocol](../lsp/interaction_protocol.md).

The table has Agda 2.8.0's `agda-input-translations` from
`src/data/emacs-mode/agda-input.el` in their order. A later entry for a key
appends its candidates, as Agda's `quail-defrule` call does, and a key
without candidates is dropped. Agda also inherits Emacs' TeX input method,
whose table is not part of Agda's sources. `input.ml` owns a subset of
those names: Greek letters, common logic, set and arrow symbols, and digit
subscripts and superscripts. Their candidates follow Agda's own.

Regenerate the Agda part from the pinned fixture. From the repository root
with the pinned opam tools on `PATH`:

```sh
ocaml .x/input/generate_input_table.ml \
  .x/fixtures/git/agda/src/data/emacs-mode/agda-input.el \
  > agda-oxide/input/input_table.ml
dune build @fmt --auto-promote
dune runtest agda-oxide/input .x/input
```

The Agda translations are distributed under Agda's license,
[`agda_license.txt`](agda_license.txt).

`input.agda` models how a later entry keeps the known candidates first, and
`input_table.agda` proves that the record encoding reads each field back.
The tests check the native table and the generator; neither model proves the
executable code.
