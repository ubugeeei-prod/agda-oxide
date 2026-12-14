# Markdown

`ag2o-markdown` parses CommonMark with the GFM extensions into an
mdast-compatible tree with source positions and renders it to HTML. It is
inspired by [ox-content](https://github.com/ubugeeei-prod/ox-content):
ox-content's parser borrows slices of one arena-allocated source, and this
one passes located characters, so every node's span is made of positions
the input supplied. Everything is total and checked under `--safe
--without-K` by pinned Agda 2.8.0 and by `ag2o check` in all four evaluation
modes.

| Module | Contents |
| --- | --- |
| `markdown.position` | mdast points, located characters, bounded `Position n`, `locate` |
| `markdown.tree` | The document tree over any position type, `map-document`, `document-points` |
| `markdown.lines` | Line splitting and the scanning helpers |
| `markdown.inline` | Inline parser |
| `markdown.block` | Block parser |
| `markdown.parse` | `parse : String → Document Point`, `parse-bounded` |
| `markdown.escape` | HTML escaping, `Escaped`, `unescape` |
| `markdown.html` | Typed HTML nodes, tokens, `serialize`, `sanitize` |
| `markdown.render` | `document-nodes : Document P → List Node`, `render` |
| `markdown.conformance` | Markdown to HTML cases checked by evaluation |
| `markdown.front_matter` | `key: value` front matter, `read-print` round trip |
| `markdown.site` | The static site generator: pages, navigation, themes, search index, `build` |
| `markdown.file_map` | The stream format of a built site, `decode-encode` round trip |
| `markdown.site_cases` | A two-page site built by evaluation |
| `markdown.batch` | `render-all`: many documents in one call, for compiled use |

## Supported syntax

Blocks: ATX and setext headings, thematic breaks, fenced and indented code,
block quotes, bullet and ordered lists (tight and loose), GFM task items,
GFM tables with alignment, footnote definitions, and paragraphs.
Inlines: backslash escapes, code spans, emphasis and strong emphasis with
`*` and `_`, GFM strikethrough, links and images with inline destinations,
autolinks, GFM extended `http://`, `https://` and `www.` autolinks, footnote
references, and hard line breaks.

Not implemented: CommonMark's full delimiter-run algorithm (a run of one,
two or three delimiters closes at the next run of the same length), link
reference definitions, entity references, raw HTML, lazy continuation lines
in block quotes and list items, and link titles. Unsupported constructs
stay literal text, which the renderer escapes.

## What is proved

* `markdown.escape.escape-escaped`: escaping yields `Escaped` text.
  `escaped-safe` shows that such text holds no `<`, `>` or `"` and that
  every `&` begins one of `&lt;`, `&gt;`, `&amp;` and `&quot;`; `no-lt`
  states the `<` case alone. `unescape-escape` proves that `unescape`
  inverts `escape`.
* `markdown.html`: every text node and attribute value is `Safe`, which
  only `escape` produces. `serialize` is defined as the concatenation of
  tokens, each fixed markup from a closed vocabulary of tags and attribute
  names or escaped content, so all document text reaches the output
  escaped. `sanitize-safe` proves that link and image destinations never
  keep a `javascript:`, `vbscript:` or `data:` scheme.
* `markdown.parse.offsets-bounded`: every point of `parse-chars cs`, which
  `parse` uses, has an offset below `length cs`. `parse-chars` is the bounded
  parse `parse-bounded` with its bounds forgotten: `Position n` carries each
  bound, and the parser is polymorphic in its position type, so it can only
  report positions it was given.
* `markdown.front_matter.read-print`: reading printed front matter gives
  back its fields and the body, for keys that start with a lower-case letter
  and hold no `:`, and values without a line feed.
* `markdown.site.links-resolve`: in every page of `build cfg inputs`, each
  link destination is external, a fragment, or the relative path of a file
  the build generates. Links whose target is not generated lose their link,
  keep their text and appear in `Site.diagnostics`.
  `navigation-resolves` proves the same of every navigation entry.
* `markdown.file_map.decode-encode`: the stream of a built site decodes to
  the same file map.
* Totality: no postulates. The parsers take fuel of one more than the
  number of characters, which every step and nesting level consumes.

`markdown.conformance` holds executable conformance cases whose expected
HTML is what the CommonMark and GFM reference renderers produce for the same
input. They are tests, not proofs about all inputs.

The official examples run in [`.x/fixtures/commonmark`](../../../.x/fixtures/commonmark):
the library compiled to JavaScript by `ag2o build --target js` renders all
652 examples of CommonMark 0.31.2 and the 24 GFM extension examples, and the
HTML is compared byte for byte. The [current counts](../../../.x/fixtures/commonmark/.snap/conformance.snap)
are part of the snapshot.

## The site generator

`build : Config → File-map → Site` is pure. Each `.md` file becomes a page
at the same path with `.html`; its front matter may set `title` and `order`,
otherwise the first heading is the title. Pages are ordered by `order`, then
by path, and every page shows the navigation of all pages. Other files are
copied. The theme supplies the stylesheet and a layout, a function from the
page's `Frame` to HTML nodes; `default-theme` is a minimal one. The build
adds `search.json` with each page's title, path and text. `stream` encodes
the output for a build task to write.

## Embedding the output

`document-nodes` returns typed `Node`s rather than a string, so another
library can embed rendered Markdown in its own HTML tree, for example in a
server-rendered component. `serialize` and `markdown.html.node-tokens`
produce the output in document order, one token at a time, so a caller can
also stream it.

## Checker notes

Ag2O's `--eval-mode projection` evaluates both arms of a function such as
`if_then_else_` whose selected clause returns one of its arguments. When both
arms recurse this is exponential. The parsers therefore choose their next
step by pattern matching (`with` or a helper that matches on a `Bool`),
which both checkers evaluate lazily. See the
[measurements](../../../.x/bench/history/2026_12_14_agda_markdown/README.md).
