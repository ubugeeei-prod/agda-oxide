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
| `markdown.allowlist` | Raw HTML rebuilt from allowlisted tags and attributes |
| `markdown.batch` | `render-all`: many documents in one call, for compiled use |
| `markdown.options` | `Options` (`commonmark`, `github`) and link references |
| `markdown.text` | Unicode classes, character references, label folding, URL encoding |
| `markdown.entities` | The HTML5 named character references |

## Supported syntax

CommonMark 0.31.2: ATX and setext headings, thematic breaks, indented and
fenced code, HTML blocks, block quotes and lists with lazy continuation
lines, link reference definitions, paragraphs; backslash escapes, entity and
numeric character references, code spans, emphasis and strong emphasis by
the delimiter-run algorithm with the rule of three, inline, full, collapsed
and shortcut links and images with titles, autolinks, raw HTML and hard line
breaks. `markdown.options.github` adds the GFM tables, task list items,
strikethrough, extended `www.`, `http://`, `https://`, `ftp://` and email
autolinks, and footnotes; `parse` uses it, `parse-with commonmark` does not.

Raw HTML, inline or as a block, is parsed into `html` nodes and rendered
escaped by default. `render-with allowlisted` instead rebuilds the tags of
`markdown.allowlist` (such as `span`, `sub`, `kbd`, `dl`, `details` and
`table`) with the attributes `class`, `id`, `scope`, `aria-label`, `lang`,
`title` and a sanitized `href`, drops comments and escapes everything
else. Rebuilt tags come from the `Tag` vocabulary and their values are
escaped, so the serialization theorem of `markdown.html` covers the output
unchanged. A tab counts as four columns wherever it
occurs in indentation, rather than advancing to the next tab stop.

The official examples run in [`.x/fixtures/commonmark`](../../../.x/fixtures/commonmark):
the library is compiled to JavaScript by `ag2o build --target js` and renders
all 652 examples of CommonMark 0.31.2 in CommonMark mode and the 24 GFM
extension examples in GFM mode; the HTML is compared byte for byte, without
normalization. 575 / 652 CommonMark and 23 / 24 GFM examples pass. Of the 77
CommonMark failures, 72 expect raw HTML to pass through, which the escaping
renderer does not do by design, 4 need tab stops, and 1 reads a lazy
continuation line as a setext underline. The failing GFM example also expects
raw HTML. The [snapshot](../../../.x/fixtures/commonmark/.snap/conformance.snap)
records the counts per section and every failing example.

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



## The site generator

`build : Config → File-map → Site` is pure. Each `.md` file becomes a page
at the same path with `.html`; its front matter may set `title` and `order`,
otherwise the first heading is the title. Pages are ordered by `order`, then
by path, and every page shows the navigation of all pages. Other files are
copied. The theme supplies the stylesheet and a layout, a function from the
page's `Frame` (title, description, navigation, outline of second-level
headings, content) to HTML nodes; `default-theme` is a minimal one. Links to
`…/index.html` name the directory. Headings get the GitHub anchor of their
text, or the one a trailing `{#anchor}` names. A relative link that climbs
above the site root is kept as written and counted as `outside` by
`links-resolve`, since the build cannot check it. The build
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
