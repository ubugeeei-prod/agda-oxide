# 1372: Write the documentation in Markdown and build it with Agda

The owner asked that the playground and the documentation be writable in
Agda too. `lib/agda/markdown` already parses CommonMark and GFM, renders
HTML with escaping proofs and builds a static site, so the documentation's
pages can come from Markdown through a site generator written in Agda.

## Decision

- The six pages are Markdown files under `apps/docs/content/`, one per page
  at the page's path (`index.md`, `cli/index.md`, …). They are the source
  of truth; the hand-written HTML sources are gone. Front matter gives the
  title and the description; `{#anchor}` keeps each section's existing
  anchor; links name the Markdown file they lead to and are rewritten to
  the page's directory URL.
- `lib/agda/docs_site` (`ag2o-docs_site`, depending on `ag2o-prelude` and
  `ag2o-markdown`) configures `markdown.site.build` with a layout that
  writes only a page source: a `<title>`, a `<meta name="description">` and
  one `<article>`. `layoutDocsPage` in `apps/docs/layout.ts` stays the one
  frame. Raw HTML (the `<dl>` of commands, the coverage table, `<details>`,
  `<kbd>`, the formula index) is rebuilt from the allowlist. The layout
  drops the `<h1>`'s generated anchor and the line feed CommonMark keeps at
  the end of a code block, which the hand-written pages did not have.
- The allowlist drops comments, so the progress page marks the places the
  build fills from `README.md` with ids: `<tbody id="package-results">` and
  `<strong id="cubical-release">`. The build replaces both elements with
  plain ones, as before.
- The docs build runs the generator itself. `apps/docs/generated/` holds
  `docs_site.mjs`, compiled by `ag2o build --target js`, as the editor and
  the Agda demos hold theirs, so the site build needs Node but not ag2o.
  The Vite plugin in `apps/docs/vite.config.ts` reads `content/`, runs the
  generator in a worker thread with a 256 MB stack, because the compiled
  code recurses once per character, and writes each page's source to
  `apps/docs/<path>index.html` before the build resolves its inputs. Those
  files are ignored by Git, the formatter and the linter. The development
  server rebuilds them when a Markdown file changes.
- `apps/docs/dune` recompiles the generator whenever a module of
  `prelude`, `markdown` or `docs_site` changes, and `@runtest` fails while
  the committed copy differs; `dune promote` updates it. Markdown edits need
  no promotion.
- `./x docs` (`.x/docs/docs_run.ml`) compiles `docs_site.build` with the
  freshly built ag2o, builds the pages below `_build/docs_agda`, and
  compares each with the source the site build last wrote to `apps/docs`:
  title, description, element sequence, headings, link targets and text
  words. It shows how a library change would alter the pages before the
  generator is promoted. Its native test runs it on a two-page fixture.

- The tutorial's lesson prose is Markdown too, one file per lesson in
  `apps/tutorial/lessons/`. `@ag2o/docs` exports `markdown_pages`;
  the tutorial's build runs the same generator on the lessons and puts
  each article into the lesson's empty `<section data-lesson>` in
  `index.html`, which keeps the editor, the pager and the frame. The
  lesson's `<h2>` gets `tabindex="-1"`, because the script focuses it, and
  the headings lose their generated anchors, which the hand-written lessons
  did not have.

- The landing page's words are Markdown in `apps/site/content/index.md`:
  the description, the heading, the tagline and a paragraph of the two
  links, written as raw `<a class="read-link">` because the generator drops
  Markdown links whose target it does not build. The site build writes its
  source with the same generator, and `apps/site/landing.ts` frames it as
  `layoutDocsPage` frames a documentation page: the sharing metadata, the
  masthead, the engraving, and the links as the calls to action. The
  `ui.core` server renderer has no tags for `figure`, `picture` or `source`
  and no serializer to text, so the Markdown path fits better.

- The playground's example menu labels come from a Markdown index,
  `apps/playground/examples/index.md`: second-level headings name the
  fields, third-level headings the topics, and each item is
  `[title](NN_field/<module>.agda): description`. `docs_site.catalogue`
  reads it into entries and `catalogue-stream`, compiled into the same
  `docs_site.mjs`, streams them. `apps/playground/src/example_index.ts`
  turns them into the labels, rejecting items of another shape, a module
  listed twice, and a field under two sections. The build writes
  `src/generated/example_labels.ts`, committed because the browser bundle,
  the type check and the Node browser tests import it before any build runs;
  a unit test fails while the copy differs from the index. Headers in the
  example modules were not used, because the playground shows those
  sources and its tests depend on their line numbers.

## Alternatives

- Committing the built page sources and checking them with a Dune `diff`
  would keep the site build free of the generator, but every Markdown edit
  would need ag2o and a promotion before the development server showed it.
- The migration's snapshot of the comparison with the hand-written pages
  lost its reference when they were deleted, so it was removed with them.

## Evidence

- Restored from the Markdown lane's work against the split layout of
  [`1368_site_apps`](1368_site_apps.md): 6 / 6 pages equal to the
  hand-written sources by the comparison above.
- With the switch, the six pages of `apps/docs/dist` were built before and
  after from the same commit. With all whitespace removed and the doctype's
  case folded they are byte-identical; a tokenizer that sorts attributes,
  decodes entities and keeps `<pre>` text exact also finds them equal. The
  assets are identical.
- The tutorial's `dist/index.html`, built before and after moving its
  prose to Markdown, is equal by the same two comparisons; its assets are
  identical.
- The landing page's `dist/index.html` is equal before and after by the same
  two comparisons, and its assets are identical.
- The generated labels deep-equal the hand-written table they replace,
  with the same key order: 14 fields and 104 modules.
- Compiling the generator takes about 3 s; generating the six pages takes
  about 1 s in the Vite build.

## Open questions

- The playground's example sources and the rest of its page are still
  TypeScript and HTML.
