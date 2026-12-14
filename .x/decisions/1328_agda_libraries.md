# Agda libraries under `lib/agda`

The project owner asked for Agda libraries in this repository: a Markdown
parser, renderer and static site generator inspired by
[ox-content](https://github.com/ubugeeei-prod/ox-content), a declarative UI
library, and a JavaScript and Wasm backend with a foreign function
interface. All of them are coverage targets of Ag2O. This record fixes the
layout, naming, flags and checks that every such library shares.

## These are user-facing libraries, not specifications

A colocated specification such as `lib/sexp/sexp.agda` models the OCaml
module beside it. `lib/agda/` holds programs written in Agda. They have no
OCaml counterpart, so AGENTS.md's rule that every non-test `.ml` has a
colocated specification and tests does not apply: there is no `.ml` under
`lib/agda/`. They are language-independent in the AGENTS.md sense, depend
on nothing in `agda-oxide/`, and nothing in the production build depends on
them. Their properties are proved in the same modules, beside the
definitions they describe, so the proofs are specification proofs of Agda
programs. Executable conformance against another implementation (for
example ox-content's HTML) is a separate test, and end-to-end refinement of
a compiled artifact is a further, separate claim.

## One directory per library

```
lib/agda/
  README.md
  prelude/
    prelude.agda-lib          name: ag2o-prelude, include: .
    prelude/list.agda         module prelude.list
  markdown/
    markdown.agda-lib         name: ag2o-markdown, depend: ag2o-prelude
    markdown/block.agda       module markdown.block
```

* `lib/agda/<library>/` holds exactly one library file,
  `<library>.agda-lib`. Its `include:` is `.`, so module names start with
  the library's directory name and every module lives under
  `lib/agda/<library>/<library>/`. A library's modules therefore never
  collide with another library's, and the include root exposes no sibling
  library: a library sees another one only through `depend:`.
* The `name:` field is `ag2o-<library>`. Names are what `depend:` refers
  to, so the prefix keeps them distinct from libraries in a user's own
  libraries file.
* `.agda-lib` is a tool-required extension. The naming audit accepts
  `<snake_case>.agda-lib` and keeps rejecting every other hyphenated name.
* No root module re-exports a library. Users import the modules whose names
  they use, with an explicit `using` list.

## Module names

Module names and file names are lowercase `snake_case`, the same names that
AGENTS.md requires for files. Pinned Agda 2.8.0 and Ag2O both accept them.
Two restrictions follow from Agda's treatment of `_` as a mixfix hole:

* No part between underscores may be a keyword. `data_set` fails in Agda 2.8.0
  with "the part data is not valid because it is a keyword". Avoid `data`,
  `record`, `field`, `module`, `open`, `import`, `where`, `with`, `let`, `in`,
  `do`, `of`, `mutual`, `abstract`, `private`, `instance`, `macro`,
  `postulate`, `primitive`, `syntax`, `pattern`, `infix`, `infixl` and
  `infixr`. `to_html` is accepted: `to` is not reserved.
* No name may start with a digit.

Identifiers inside modules follow the standard library's style
(`++-assoc`, `≤-trans`, `_≟ᶜ_`), since they are Agda names rather than file
names.

## Flags

Every library sets `flags: --safe --without-K` in its `.agda-lib`, and every
module repeats `{-# OPTIONS --safe --without-K #-}` so that it also checks
with `--no-libraries`. No library currently needs `--cubical`,
`--guardedness` or `--sized-types`. A library that needs one adds it to its
`flags:` and states the reason in its README; the flags must keep `--safe`.
Postulates are therefore impossible, and every function passes the
termination and coverage checkers of both Agda and Ag2O.

### Foreign libraries (amended)

The JavaScript backend needs bindings to the host
([decision 1342](1342_javascript_foreign_interface.md)). They live in foreign
libraries, the only exception to the rule above:

* A foreign library is `lib/agda/ffi_<name>`, named `ag2o-ffi_<name>`. Its
  flags omit `--safe` (`--without-K` stays), and the inventory rejects one
  that claims `--safe`. Its modules hold opaque types, postulates with
  `{-# COMPILE JS #-}` bindings and thin definitions over them, and no
  proofs that the rest of `lib/agda` could rely on.
* No safe library may depend on a foreign library, directly or through
  another library: `verify` rejects such a `depend:` before any module is
  read, and Agda would reject the import anyway. A foreign library may
  depend on safe ones and on other foreign ones.
* Both checkers still check every module: Agda through the library file and
  Ag2O without `--safe`. The proof phase counts foreign modules apart from
  the safe library modules, and the [library table](../../lib/agda/README.md)
  lists foreign libraries in their own section.
* Every binding a compiled program uses is named in the header of the
  emitted module, so trust is visible per program.

## The prelude

`lib/agda/prelude` (`ag2o-prelude`) is small and depends only on Agda's
builtin modules:

| Module | Contents |
| --- | --- |
| `prelude.equality` | `_≡_`, `sym`, `trans`, `cong`, `cong₂`, `subst`, `≡-reasoning` |
| `prelude.logic` | `⊥`, `⊤`, `¬_`, `_≢_`, `Σ`, `_×_`, `∃`, `_⊎_` |
| `prelude.bool` | `Bool`, connectives, `if_then_else_`, `T`, case lemmas |
| `prelude.nat` | `ℕ`, inductive and Boolean order, `max`, `min`, `_≟ℕ_` |
| `prelude.maybe` | `Maybe`, `map`, `_>>=_` |
| `prelude.either` | `Either`, `left`, `right`, `map`, `_>>=_` |
| `prelude.list` | list functions, `All`, `Any`, `_∈_`, concatenation lemmas |
| `prelude.decidable` | `Dec`, `does`, `DecEq` |
| `prelude.char` | `_==ᶜ_`, `_≟ᶜ_`, ASCII classes |
| `prelude.string` | `String` conversions, `_≟ˢ_`, `show-ℕ` |
| `prelude.ordering` | `Ordering`, lexicographic comparison, stable `sort-by` |

Strings are `Agda.Builtin.String`. Processing converts them with
`primStringToList` and works on `List Char`, where structural recursion and
proofs apply. Decidable equality of characters and strings uses the
builtin injectivity properties `primCharToNatInjective` and
`primStringToListInjective`, which `--safe` admits.

`lib/proof_prelude` stays separate. It serves specifications through an
include directory, has no `.agda-lib`, and must not depend on `lib/agda`.

## Checks

Every module of every library is checked by both checkers:

* Pinned Agda 2.8.0, from the repository root, with a generated libraries
  file `.tools/check_cache/agda_libraries` that lists every
  `lib/agda/*/*.agda-lib`, and `-l ag2o-<library>` for the library that owns
  the module. Agda then applies the owning library's `flags:` and resolves
  `depend:` itself. The check runs in `verify proofs` beside the
  specifications, with the same stamps.
* `ag2o check --safe` in each of the four evaluation modes, as for
  `@@self`, from Dune rules that `verify check-rules` generates from the
  inventory. Ag2O finds the owning `.agda-lib` and applies its `include:`
  and `flags:`, but does not resolve `depend:`. The generator therefore
  passes `--include` for the include directories of every transitive
  dependency. This is recorded as a checker gap.
* The import audit requires a `using` list on every `open` in these
  modules.

A module that Ag2O rejects is not removed from the inventory. It is a
coverage gap: the library README names it with a minimal reproduction, and
the README coverage row counts it as unchecked.

## Writing the documentation site in Agda

The owner also wants the documentation written in Agda. The end target of
the Markdown library is to build the pages of `apps/website/docs/` from
Agda. The migration is incremental:

1. The SSG is a pure function from an input file map (Markdown sources,
   navigation, theme) to an output file map. It is proved and tested inside
   the checker first.
2. The documentation content moves to Markdown sources that both the
   existing Vite build and the Agda SSG read. `apps/website` keeps
   building and deploying as it does now.
3. An Agda-built copy of the docs is generated beside the Vite output. A
   task compares the two page by page: the document structure, the link
   targets, and the text. The site switches to the Agda output only when
   every page is equal.

How the build step evaluates the SSG: until the JavaScript and Wasm backend
exists, the checker is the only evaluator, and Ag2O cannot yet print a
string or a file map from `ag2o run`. The SSG therefore defines its output
encoding in Agda (`markdown.file_map.encode`: each path and each content
ended by NUL, with `\` and NUL escaped; `decode-encode` proves the round
trip) and `markdown.site.stream` emits a built site in it, so that any
evaluator can hand the output over unchanged. The build
task is OxCaml in `.x/`, as AGENTS.md requires: it invokes the evaluator
(the compiled JavaScript or Wasm module, or a future `ag2o run` mode that
prints a `String` main), reads the serialized file map from standard output,
and writes the files below `_build/`. No shell or JavaScript task logic is
added. Until an evaluator exists, the checked fixtures in the Markdown
library are the evidence that the SSG produces the expected pages.

## Markdown conformance

The CommonMark 0.31.2 and GFM extension examples run in
`.x/fixtures/commonmark` against ag2o-markdown compiled to JavaScript with
`ag2o build --target js`, compared byte for byte. At this revision 575 / 652
CommonMark and 23 / 24 GFM examples pass. 72 of the CommonMark failures and
the GFM one expect raw HTML to pass through; the renderer escapes every
`html` node by design, and no sanitising passthrough is offered because its
safety is not proved. Four more need tab stops, and one reads a lazy
continuation line as a setext underline.

Compiled code evaluates eagerly and the backend does not erase proofs, so
the bound of a `Position` and the invariant of `locate` are delayed behind
`⊤`. Building the documentation page took 55 s under Node before and 2.4 s
after.

## The documentation copy

The build task (`./x docs`: compile `lib/agda/docs_site` to JavaScript, run
it on the Markdown sources, write the site below `_build/docs_agda`, and
report per page whether headings, links and text equal the Vite page) is
written but held back while the documentation is split into pages with
previous and next links. It will mirror the new page list, and its theme
will add previous and next links and copy buttons.

## Embedding rendered Markdown

The UI libraries render Markdown inside server components and may stream
the page. `markdown.render.document-nodes` therefore returns typed
`markdown.html.Node` values, not a string, and serialization is a token list
in document order (`markdown.html.node-tokens`) that can be emitted
incrementally. A UI library embeds the nodes through a conversion into its
own view type; the Markdown library depends on nothing but the prelude.

## Checker gaps

The [Markdown measurements](../bench/history/2026_12_14_agda_markdown/README.md)
record each gap with a reproduction: projection mode evaluates both arms of
`if_then_else_` (exponential when both recurse), a pattern-lambda `refl`
after a `with` match is rejected, `syntax` with two `_` binders is rejected,
`depend:` is ignored, and one terminating definition passes Ag2O's
termination check but not Agda's. The libraries work around each, so all
modules are covered in all four modes.

## Open questions

* Ag2O should resolve `depend:` through a libraries file, as Agda does, so
  that the generated `--include` flags can go.
* A Markdown printer for a normal form, with `parse ∘ print` proved, is
  open; the proved round trips are escaping, front matter and the file
  map stream.
* Whether the libraries get installable packages, like the specifications'
  `agx-*` packages, is left until a user asks for it.
