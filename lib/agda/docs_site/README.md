# Documentation site

`ag2o-docs_site` builds the page sources of the Ag2O documentation from the
Markdown files in [`apps/docs/content`](../../../apps/docs/content) with
[`ag2o-markdown`](../markdown/README.md).
[Decision 1372](../../../.x/decisions/1372_docs_from_markdown.md) records
the migration.

| Module | Contents |
| --- | --- |
| `docs_site.build` | The site configuration, its layout, and `build-encoded`, the entry point compiled to JavaScript |

A page source is what `apps/docs` frames with `layoutDocsPage`: a `<title>`,
a `<meta name="description">` and one `<article>`. The layout emits only
those; the site's frame stays in TypeScript. Raw HTML in the Markdown is
rebuilt from the allowlist of `markdown.allowlist`.

`build-encoded` takes the Markdown files in the stream format of
`markdown.file_map` and returns the built files in the same format.
`./x docs` compiles it with `ag2o build --target js`, runs it under Node,
writes the pages, and compares each one with the page the site serves.
