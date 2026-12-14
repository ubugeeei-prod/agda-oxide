# Documentation site

`ag2o-docs_site` builds the page sources of the Ag2O documentation from the
Markdown files in [`apps/docs/content`](../../../apps/docs/content) with
[`ag2o-markdown`](../markdown/README.md).
[Decision 1372](../../../.x/decisions/1372_docs_from_markdown.md) records
the migration.

| Module | Contents |
| --- | --- |
| `docs_site.build` | The site configuration, its layout, and the entry points compiled to JavaScript: `build-encoded` and `catalogue-stream` |
| `docs_site.catalogue` | A catalogue written as Markdown: sections, topics, and items that link to a target and describe it |

A page source is what `apps/docs` frames with `layoutDocsPage`: a `<title>`,
a `<meta name="description">` and one `<article>`. The layout emits only
those; the site's frame stays in TypeScript. Raw HTML in the Markdown is
rebuilt from the allowlist of `markdown.allowlist`.

`build-encoded` takes the Markdown files in the stream format of
`markdown.file_map` and returns the built files in the same format. The
layout drops the `<h1>`'s anchor and the final line feed of each code block,
which the hand-written pages did not have.

`apps/docs` runs a compiled copy of it, `apps/docs/generated/docs_site.mjs`,
which `apps/docs/dune` keeps up to date: after changing this library or
`ag2o-markdown`, run `dune build @apps/docs/runtest` and `dune promote`.
`./x docs` compiles it with the current ag2o and compares the pages with
those the site build last wrote.

`docs_site.catalogue` reads the playground's example index,
`apps/playground/examples/index.md`. Second-level headings name sections,
third-level headings name topics, and each list item is
`[title](target): description`. An item of another shape becomes an entry
with an empty target, so the caller rejects it instead of losing it.
`sections-and-topics` checks a small catalogue by evaluation.
