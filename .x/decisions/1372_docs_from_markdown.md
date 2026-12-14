# 1372: Write the documentation in Markdown and build it with Agda

The owner asked that the playground and the documentation be writable in
Agda too. `lib/agda/markdown` already parses CommonMark and GFM, renders
HTML with escaping proofs and builds a static site, so the documentation's
pages can come from Markdown through a site generator written in Agda.

## Decision

- The six pages are Markdown files under `apps/docs/content/`, one per page
  at the page's path (`index.md`, `cli/index.md`, …). Front matter gives
  the title and the description; `{#anchor}` keeps each section's
  existing anchor; links name the Markdown file they lead to and are
  rewritten to the page's directory URL.
- `lib/agda/docs_site` (`ag2o-docs_site`, depending on `ag2o-prelude` and
  `ag2o-markdown`) configures `markdown.site.build` with a layout that
  writes only a page source: a `<title>`, a `<meta name="description">` and
  one `<article>`. `layoutDocsPage` in `apps/docs/layout.ts` stays the one
  frame. Raw HTML (the `<dl>` of commands, the coverage table, `<details>`,
  `<kbd>`, the formula index) is rebuilt from the allowlist.
- `./x docs` (`.x/docs/docs_run.ml`) compiles `docs_site.build` with
  `ag2o build --target js`, runs it under Node with the Markdown files in
  the stream format of `markdown.file_map`, writes the built files below
  `_build/docs_agda`, and compares each page with the page source the site
  serves: title, description, element sequence, headings, link targets and
  text words. Its native test records the comparison in a snapshot.

## Evidence

- Restored from the Markdown lane's work against the split layout of
  [`1368_site_apps`](1368_site_apps.md): 6 / 6 pages equal
  (`.x/docs/.snap/comparison.snap`). Building the six pages takes about
  4.5 s, of which compiling the generator is 3 s.

## Open questions

- The site build still reads the hand-written HTML.
