# Agda libraries

These are libraries written in Agda for Agda users. Unlike the colocated
specifications elsewhere under `lib/`, they model no OCaml code. Each one
proves its properties beside its definitions, under `--safe --without-K`,
and every module is checked by both pinned Agda 2.8.0 and `ag2o check`.
[Decision 1328](../../.x/decisions/1328_agda_libraries.md) records the
layout and the checks.

| Library | Name | Depends on | Contents |
| --- | --- | --- | --- |
| [`prelude`](prelude/prelude) | `ag2o-prelude` | | Equality, logic, Booleans, naturals, lists, `Maybe`, `Either`, decisions, characters, strings, ordering |
| [`markdown`](markdown/README.md) | `ag2o-markdown` | `ag2o-prelude` | CommonMark and GFM parser with positions, HTML renderer with escaping proofs |
| [`docs_site`](docs_site/README.md) | `ag2o-docs_site` | `ag2o-prelude`, `ag2o-markdown` | The documentation's page sources, built from Markdown by the site generator |
| [`signals`](signals/README.md) | `ag2o-signals` | `ag2o-prelude` | A reactive graph after alien-signals: batches, effects, disposal, glitch freedom |
| [`ui`](ui/README.md) | `ag2o-ui` | `ag2o-prelude`, `ag2o-signals` | Typed DOM, views without a virtual DOM, agdax, Suspense |
| [`styles`](styles/README.md) | `ag2o-styles` | `ag2o-prelude` | Typed atomic styles after StyleX, merging and static extraction |
| [`validation`](validation/README.md) | `ag2o-validation` | `ag2o-prelude` | Applicative validation that accumulates errors, with its laws |
| [`router`](router/README.md) | `ag2o-router` | `ag2o-prelude` | File-system routes with typed parameters and an unambiguous resolver |
| [`editor`](editor/README.md) | `ag2o-editor` | `ag2o-prelude` | A code editor core: a piece rope with a line index, edits, selections and undo |
| [`webidl`](webidl/README.md) | `ag2o-webidl` | | WebIDL subset parser and binding generator, run by the JavaScript backend |

### Foreign libraries

These hold trusted bindings to a host. They omit `--safe`, no safe library
may depend on them, and their modules are counted apart from the safe ones.
[Decision 1328](../../.x/decisions/1328_agda_libraries.md#foreign-libraries-amended)
states the rules.

| Library | Name | Depends on | Contents |
| --- | --- | --- | --- |
| [`ffi_js`](ffi_js/README.md) | `ag2o-ffi_js` | | JavaScript actions (`JS A`), the console, and DOM bindings generated from WebIDL |
| [`ffi_ui`](ffi_ui/README.md) | `ag2o-ffi_ui` | | A runtime for `ui.core` views written in Agda, for the Wasm backend |

## Layout

Each library is one directory with one library file:

```
lib/agda/<library>/<library>.agda-lib
lib/agda/<library>/<library>/<module>.agda   -- module <library>.<module>
```

The library file names the library `ag2o-<library>`, includes `.`, sets
`flags: --safe --without-K`, and lists the libraries it uses with
`depend:`. Module and file names are lowercase `snake_case`. No part between
underscores may be an Agda keyword, so `data_set` is not a valid name, and
no name starts with a digit. Every `open` and `open import` has an explicit
`using` list.

## Checking a library

List the library files in a libraries file and name the library that owns
the module:

```sh
ls "$PWD"/lib/agda/*/*.agda-lib > /tmp/agda_libraries
agda --library-file=/tmp/agda_libraries -l ag2o-prelude \
  lib/agda/prelude/prelude/list.agda
```

Ag2O applies the owning `.agda-lib` but does not resolve `depend:` yet.
Pass each dependency's directory with `--include`:

```sh
ag2o check --safe --include lib/agda/prelude lib/agda/markdown/markdown/block.agda
```

`./x check` does both for every module: `verify proofs` runs Agda and the
generated `@@self` rules run Ag2O in all four evaluation modes.
