# Ag2O site

The project's static site is one pnpm workspace of apps, each with its own
Vite configuration, unit tests, and Playwright project. Each app builds on
its own and [`site`](site/vite.config.ts) assembles them into one directory
with these URLs, all linked relatively so the site also works under a
repository path:

| App | URL | Contents |
| --- | --- | --- |
| [`site`](site/) | [`/`](https://ag2o.dev/) | The landing page, and the assembly of the others with the licenses |
| [`docs`](docs/) | [`/docs/`](https://ag2o.dev/docs/) | The documentation, one directory per page |
| [`tutorial`](tutorial/) | [`/tutorial/`](https://ag2o.dev/tutorial/) | The Japanese Agda tutorial |
| [`playground`](playground/) | [`/playground/`](https://ag2o.dev/playground/) | Monaco, the checker's Wasm worker, and the examples |
| [`editor`](editor/) | [`/editor/`](https://ag2o.dev/editor/) | An editor whose core is written in Agda, and its benchmark page |
| [`agda_demo`](agda_demo/) | [`/agda_demo/`](https://ag2o.dev/agda_demo/) | Pages written in Agda and compiled by `ag2o build --target js` |
| [`brand`](brand/) | `/design/`, `/images/`, `/favicon.svg` | The shared design and code rendering, a package of the others |

`brand` holds the owner's design handoff and the images in `public/`, the
docs' and tutorial's folio (`public/design/agda-oxide/folio.css`), and the
modules the other apps import as `@ag2o/brand/…`: the code palette, the static
code renderer, the shell tokenizer, the build-time colouring of code blocks,
the copy buttons, and [`site.ts`](brand/src/site.ts), which gives every app the
brand's public directory. The brand's public files are copied once, into the
site root; [`brandApp`](brand/src/site.ts) points a page mounted at `docs/` or
deeper back to them through the right number of parent directories. The
tutorial imports the playground's checker and editor as `@ag2o/playground/…`.
Dune must not read the apps' `dune` files again through pnpm's links, so
each app's `dune` file excludes `node_modules`.
[Split record](../.x/decisions/1368_site_apps.md) ·
[Workspace path record](../.x/decisions/1487_web_workspace.md)

The Japanese [Agda tutorial](https://ag2o.dev/tutorial/) puts four editing
exercises beside a Monaco editor connected to the playground's Wasm worker.
It shares the documentation's folio: the lessons are the frontispiece's
contents, and each lesson links to its neighbours by their headings.
Each exercise starts with an error. The lesson explains what to change and
the checker reports the result as the reader edits. Lesson links can be
bookmarked, and edits survive switching lessons until the page is reloaded.
Each lesson's prose is Markdown in
[`tutorial/lessons/`](tutorial/lessons); the build renders it with the
documentation's generator into the lesson's empty section of `index.html`.
The browser test opens each exercise, observes the diagnostic, and checks
the repaired source with the Wasm worker.

`docs/` holds the documentation: one Markdown file per page in
[`docs/content/`](docs/content), listed in reading order in
[`docs/layout.ts`](docs/layout.ts). The build first runs
[`ag2o-docs_site`](../lib/agda/docs_site/README.md), a site generator written
in Agda and compiled by Dune into `docs/generated/`, which writes each page's
source to `docs/<path>index.html`: a title, a description and one
`<article>`. The build then frames it with the frontispiece and its contents,
a folio number, "On this page" and the previous and next links. The
development server rebuilds the sources when a Markdown file changes. After a
change to the Agda libraries, `dune build @web/docs/generated` refreshes the
generator. The single page's old anchors, such
as `docs/#tools`, lead to their pages.
[Documentation pages record](../.x/decisions/1357_documentation_pages.md) ·
[Markdown record](../.x/decisions/1372_docs_from_markdown.md)

The Agda code blocks of the docs and the tutorial, marked
`class="language-agda"`, are colored at build time like the playground:
[`brand/src/code_blocks.ts`](brand/src/code_blocks.ts) loads the same Wasm
language server into the build, asks it for each block's semantic tokens, and
renders them as spans with the playground's palette, so the build needs the
Wasm worker first. Shell blocks, marked `language-sh`, `language-shell` or
`language-console`, are colored by [`brand/src/shell_code.ts`](brand/src/shell_code.ts)
with the same palette, and every code block gets a Copy button from
[`brand/src/code_copy.ts`](brand/src/code_copy.ts) that leaves out prompts and
output.
[Landing page record](../.x/decisions/0531_landing_page.md) ·
[Design handoff record](../.x/decisions/0537_site_design_handoff.md)

## Design handoff

`brand/public/design/agda-oxide/` holds the owner's design handoff, including the
tokens, `styles.css`, `playground-refinement.css`, the fonts with their
licenses, the stone textures, the Euclid engraving, and `ASSET-SOURCES.md`,
which records where each came from. The project name and paths in the
metadata reflect the repository rename. The formatter skips the directory.
Edit the design there only by replacing it with a newer handoff.

The pages show the engraving as images rendered from the handoff's
`euclid-brand.svg` and `euclid-figure.svg`, which embed the 3 MB original.
`public/images/euclid_brand.*` is 1200 × 2400 and `euclid_figure.*` is
480 × 1040, each in WebP with a PNG fallback. They were drawn by Chromium
from the SVG at those widths, so they keep the crop and the off-white ink of
the handoff's filter.

- Engraving: Euclid, detail from a 1663 engraving. Wellcome Collection,
  46318i. Public Domain Mark 1.0. Cropped and recolored using SVG for
  agda-oxide. <https://wellcomecollection.org/works/a2y8dwm6>
- `red-stone.png` and `stone-slab.png` were generated for this design. They
  carry no separate license name and are not covered by the engraving's mark.
- Archivo, EB Garamond, IBM Plex Mono, and JuliaMono are under the SIL Open
  Font License 1.1. The build copies their licenses and `ASSET-SOURCES.md` to
  `dist/licenses/`.

## Landing page

[`site/landing.ts`](site/landing.ts) and `landing.css` port the handoff's brand
page. Its words are Markdown in [`site/content/index.md`](site/content/index.md):
the description, the name, the sentence and the two links. The build renders
it with the documentation's generator into `index.html`, and `landing.ts`
frames it with the sharing metadata, the masthead and the figure. The page
has no script. Its lengths are the handoff's container units on an 8 : 5 canvas,
limited by the window's height so the composition fits wide windows. Below
56rem the name, the sentence, and the figure stack in that order. The red
stone lies in soft light at opacity 0.7 over `#7c252b` and over the figure,
which is at opacity 0.85. Offsets are calibrated to the owner's reference
screenshot, as the decision record explains. The masthead links to the
documentation, the repository, and the playground.

## Playground

The static Monaco page starts the Ag2O language server inside a browser worker.
It checks one editable module and shows the server's versioned UTF-16
diagnostics. The checker can read its embedded Agda builtin modules. The
worker has no project filesystem.

Hover and Go to Definition ask the checker's navigation index of the current
revision, through the worker's language server. Hover shows the type as the
checker prints it, the kind, the qualified name, the defining module, the
`BUILTIN` bindings, and the comment before the declaration, for local
variables, imported and qualified names, operator parts, constructors,
fields, literals, and sorts. Go to Definition jumps within the module or
opens an embedded builtin module, such as `Agda.Builtin.Nat`, read-only in the
editor; Back returns to the source. Until the checker has indexed the
current revision, a textual lookup of the word in the parsed outline of that
revision answers, and its hover says it is only a textual match. Completion
suggests matching declarations from that outline. The inspector's Outline tab jumps to
declarations, including mixfix names, in the current revision. On narrow
screens the editor wraps source lines and puts
the check status, a diagnostics shortcut, Agda symbol keys, and navigation
actions immediately above the source. Monaco popups can extend past the
stone frame.

The page opens on a module about length-indexed vectors with one deliberate
index mistake, so the first check shows a diagnostic. The examples menu holds
that module, the complete examples, and a blank module, grouped into numbered
fields such as "03. Algorithms". Examples are numbered from 01 within their
field, as in "03. Red–black trees", and consecutive examples on one topic,
such as Dynamic programming, share a subheading. A filter narrows the list by
number, title, description, field, or topic. The arrow keys, Home, and End
move between the shown examples, and Enter in the filter opens the first.

Each example is the module `playground/examples/NN_field/<name>.agda`, named `<name>`
after its file as Agda requires, in lowercase snake case. Module names cannot
start with a digit, so the numbers live in the field directories and in the
Markdown index [`examples/index.md`](playground/examples/index.md): the directories'
two-digit numbers order the fields, and within a field examples follow the order
of the index, whose headings name the fields and topics and whose items give
each example's title and description. Vite reads the index with
`ag2o-docs_site` and supplies the labels to the playground and editor as a
virtual module. A unit test compares its exports to the index.
[`example_labels.ts`](playground/src/example_labels.ts) names the module the page
opens on. Names are stable when examples are
renumbered. The blank module is `playground/examples/blank.agda` and closes the list. The
modules use only Agda's builtin and primitive modules, because the worker has
no library. [The catalog](playground/src/example_catalog.ts) derives the menu from the
paths and the labels and rejects misnumbered fields, malformed or repeated
names, and unlabelled fields or modules. [Its unit test](playground/src/examples_test.ts)
checks those invariants, that every module and label is in use, that each
module is named after its file, and that each imports builtin names
explicitly.

`dune test` checks each complete example with the native Ag2O and the browser
language server's budget of 1,000,000 checking steps, and compares the opening
module's diagnostic with [a snapshot](playground/examples/.snap/vectors.diagnostic). The
browser test checks each one again in the Wasm worker. Each was also checked
by the pinned upstream Agda 2.8.0 with `--no-libraries`.

The worker checks the document as the file named after its top-level module,
so `module red_black_trees where` is checked as `red_black_trees.agda` and a
document without a header as `playground.agda`. The running head and the
diagnostics show that name, and renaming the module reopens the document under
the new name. [The naming rule](playground/src/document_file.ts)
[Examples record](../.x/decisions/1296_playground_examples.md)

Share, beside the examples menu, puts the document in the link's fragment and
copies the link: `#code=1d.` followed by the deflate-raw compressed UTF-8
source in base64url, or `#code=1u.` with the uncompressed source where the
browser lacks `CompressionStream`, and `&example=<id>` while the source is an
unchanged example. The page reads the fragment before the first check, so the
link opens on the same code and diagnostics. A link carries at most 64 KiB of
decoded source. A malformed, oversized, or undecodable link leaves a notice
under the description and opens the default example; the code is only ever
placed in the editor as text. Nothing is sent to a server.
[Share link format](playground/src/share_link.ts) ·
[Share link record](../.x/decisions/1330_playground_share_links.md)

A separator between the editor and the inspector sets the inspector's width.
Drag it with any pointer, or focus it and use the arrow keys (Shift for larger
steps), Home and End for the narrowest and widest, and Enter or a double-click
to return to the default. The inspector stays between 220 and 720 pixels and
leaves the editor at least 360. The width is kept in `localStorage` under
`ag2o.playground.inspector-width.v1` and refitted to the window, and the editor
lays out again as it changes. Below 820 pixels the inspector stacks under the
editor and the separator is hidden. [The separator](playground/src/inspector_splitter.ts)

The running head, the title, and the description start at the code's first
column. The page measures where Monaco's gutter ends and sets that offset as
`--code-inset`, again whenever the editor's layout changes, the window
resizes, the fonts load, or the line numbers gain a digit. The gutter is
narrow: the editor starts at the paper's edge, the line numbers take only the
digits the line count needs and sit in the stone's 24-pixel border, and a gap
of 8 pixels (6 on narrow screens) leads to the code, which starts about 30
pixels inside the paper, near the inspector's right margin.

The help button beside Share opens a dialog with the input method's reference
and a search over its abbreviations and symbols, the keyboard shortcuts of the
editor, the examples menu, the separator, and the inspector's tabs, and notes
on checking, hover, definitions, highlighting, and share links. Escape, the
close button, and a click outside close it and return focus to the button.
The inspector keeps two tabs, Diagnostics and Outline. On phones the symbol
keys above the editor remain, and Share becomes an icon so the running head
fits 320 pixels. [The help dialog](playground/src/help_dialog.ts)

The page loads the handoff's `styles.css` and `playground-refinement.css`,
then [`playground.css`](playground/playground.css), which fits them to Monaco and to the
checker's panels. The body carries `class="playground-page"` and
`data-texture="subtle"`, which sets how strongly the stone slab under the
workbench shows; the red around it carries the landing page's red-stone texture.
The design is light only.

### Modules

The TypeScript entrypoint `playground/src/main.ts` composes the page.

- `playground/src/checker.ts` schedules edits and accepts diagnostics for the current
  document version.
- `playground/src/editor.ts` owns the Monaco configuration, markers, and the input
  method binding. `playground/src/agda_language.ts` holds the lexical grammar.
- `playground/src/document_navigation.ts` connects Monaco hover and definition to the
  checker's navigation index, with the outline as the textual fallback,
  semantic highlighting to the server's semantic tokens, and completion to the
  current document outline.
- `playground/src/input_method.ts` translates `\abbreviation` to its symbol with a
  subset of Agda's Emacs input method. Space keeps the space and Tab is
  consumed. Undo restores the abbreviation.
  [Unit tests](playground/src/input_method_test.ts)
- `playground/src/themes.ts` sets the code palette in Monaco, after Agda's
  highlighting faces. The lexical grammar colors keywords, symbols, numbers,
  strings, comments, pragmas, and holes. Once the checker has indexed the
  current revision, the server's semantic tokens color each resolved name by
  its kind: modules, datatypes and records, constructors, functions, fields,
  postulates, primitives, and sorts; variables keep the ink. Names after the
  first error keep the lexical colors. Every color keeps WCAG AA contrast on
  the stone. [Contrast tests](brand/src/code_palette_test.ts)
- `playground/src/status_readout.ts` and `playground/src/diagnostics_view.ts` render the check
  state. The readout shows the time from a request to its reply as measured by
  the page. Selecting a diagnostic moves the editor to its range.
- `playground/src/error_steps.ts` steps through a revision's errors from the
  diagnostics panel: it counts them, then shows which one the editor is at.
  [Unit tests](playground/src/error_steps_test.ts)
- `playground/src/inspector_splitter.ts` resizes the inspector.
  [Unit tests](playground/src/inspector_splitter_test.ts)
- `playground/src/share_link.ts` encodes and reads share links.
  [Unit tests](playground/src/share_link_test.ts)
- `playground/src/example_catalog.ts` orders and numbers the curated modules from their
  paths, `playground/examples/index.md` names them, `playground/src/examples.ts` bundles their
  sources from `playground/examples/`, and `playground/src/examples_menu.ts` opens them from the
  running head. `playground/src/inspector_tabs.ts` switches the
  marginal panel between diagnostics and the outline, and
  `playground/src/help_dialog.ts` opens the help with the input method's
  reference from `playground/src/input_method_view.ts`.
- `playground/backend/worker.js` adapts the browser worker to Ag2O's LSP entrypoint.

## Build and verify

With the repository toolchain from `./x setup`, install Binaryen 119 or later,
Node.js 24.11 or later in the 24 series, and the pinned pnpm version. The apps
use Vite+ for formatting, lint, type checking, the build, and preview.
Run these commands from the repository root. `check`, `unit` and `build` run
in every app, `build` in dependency order so `site` assembles last, and
`test` runs every app's Playwright project against the assembled site.
[Package pins](package.json)

```sh
opam install --switch=. --yes 'wasm_of_ocaml-compiler.6.4.1+ox'
opam exec --switch=. -- dune build --profile wasm @web/generated web/playground/agx_worker.bc.wasm.js
pnpm --dir web install --frozen-lockfile
pnpm --dir web check
pnpm --dir web unit
pnpm --dir web build
pnpm --dir web exec playwright install chromium webkit
pnpm --dir web test
```

`@web/generated` builds the documentation generator, editor core, and demo
modules from Agda into their `generated/` directories. The site checks and
build use those files. `dune clean` removes them.

`pnpm --dir web/docs dev` serves one app; links to the other apps work only
in the assembled site.

The deployable directory is `web/site/dist/`. Serve it over HTTP and
keep the JavaScript loader beside its generated Wasm assets in
`playground/backend/`. The browser tests serve the build under
`/agda-oxide/`. [The landing test](site/landing_test.js) checks the heading, the
links, the illustration's description, self-hosted resources, and the layout
at 320 pixels. [The playground test](playground/browser_test.js) opens `playground/` and
verifies the downloaded Wasm. It expects the opening module's diagnostic and error marker, corrects the index,
and expects a clean check. It checks every other example from the menu,
filters the menu and moves through it with the keyboard, edits
a Word64 proof from a false equality to a checked one, types input method
abbreviations, searches them in the help dialog, switches the inspector's
tabs, follows the cursor and checks the page at 320 pixels.
The [phone tests](playground/phone_test.js) exercise the toolbar with an
emulated touchscreen, including checked hovers and a jump into the embedded
`Agda.Builtin.Nat`. The [iPhone test](playground/iphone_test.js) runs the Wasm checker
and exercises diagnostics, outline jumps, and Unicode input through WebKit.
The build embeds the current commit from
`GITHUB_SHA` or Git in the status line.

The Wasm build uses the pinned OxCaml fork of Wasm_of_ocaml. Its
`--enable=portable-int` flag preserves the native 63-bit integer semantics
needed by the lexer, parser, LSP, and literal checker. The default Wasm
integer mode is 31-bit and truncated their constants during compilation.
[array_local.wat](playground/array_local.wat) forwards the missing local-array primitive
to the same generic allocator used by `Array.make` on the garbage-collected
Wasm heap. Checking the imported builtin module in the browser exercises this
path. [Wasm_of_ocaml overview](https://ocsigen.org/js_of_ocaml/latest/js_of_ocaml/wasm_overview.html)

The build carries the Ag2O, Monaco, Wasm_of_ocaml, font, and image notices in
`dist/licenses/`. The pages make no requests to other hosts. The compiler and standard library are from the
[pinned OxCaml source](https://github.com/oxcaml/oxcaml/tree/5b5f19c242ee617ba50e88a43d89fb45afb744bd).

## GitHub Pages

The Website workflow builds and tests changes to the checker and app on
`main` and retains a Pages artifact. To publish, enable GitHub Actions as the
repository's Pages source, then dispatch the Website workflow on `main`
with its `deploy` input enabled. The deploy job uses the artifact from the
same tested run.
