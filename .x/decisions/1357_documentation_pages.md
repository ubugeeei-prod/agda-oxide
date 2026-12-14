# 1357: Split the documentation into pages set as a folio

The documentation was one page under a red header bar, set in Archivo
headings on a flat cream background. The owner found the header loud, the
background cheap, and the site without a coherent world; shell blocks had
no colour, code had no copy button, and there were no previous and next
links. Later requests widened the text column, kept the red stone of the
landing page behind every page, and gave the paper the playground's
stone-slab material.

## Decision

- The documentation is six pages, each a directory with an `index.html`
  under `apps/website/docs/`, in this order:

  | URL | Title | Old anchor |
  | --- | --- | --- |
  | `docs/` | Getting started | `#start` (kept on the page) |
  | `docs/cli/` | Run ag2o locally | `#cli` |
  | `docs/compiler/` | Compiler and proofs | `#tools` |
  | `docs/progress/` | Development progress | `#progress` |
  | `docs/development/` | Agentic Trunk Based Development | `#agentic-trunk-based-development` |
  | `docs/community/` | Community | `#community` |

  [`docs/layout.ts`](../../apps/website/docs/layout.ts) holds this list.
  `vite.config.ts` derives its inputs from it, so a new page is one entry
  and one directory.
- A page's source is plain HTML that mirrors Markdown: a `<title>`, a
  `<meta name="description">`, and one `<article>` that starts with its
  `<h1>`, with sections headed `<h2 id="…">` and code in
  `<pre><code class="language-…">`. The build adds everything else: the
  shared head and sharing metadata, the frontispiece with the numbered
  contents, a folio number, "On this page" from the `<h2 id>` headings,
  and the previous and next links with their targets' titles. The
  Markdown/SSG lane can generate the same article and reuse the frame.
- The old single page's anchors still work. `docs/` carries an inline
  script, generated from the list, that replaces `docs/#tools` and the
  others with their pages before the page paints. Without JavaScript the
  Getting started page lists every page, and the landing page links to
  `docs/progress/` directly.
- The pages belong to the landing page's and the playground's world: the
  handoff's `styles.css` gives the red stone behind the page, a fixed
  frontispiece carries the logotype, the contents in EB Garamond, the
  engraving and the project links, and the text sits on a paper sheet with
  the playground workbench's stone-slab face and mask-box edge (corners cut
  with `clip-path` where mask box images are missing). The slab's face
  repeats down the tall page instead of stretching; the edge stretches so it
  stays continuous.
- Everything but code and the logotype is EB Garamond: headings, menus, the
  margin, labels in the face's own small capitals, old-style figures in
  prose and lining tabular figures in the coverage table. Section headings
  hang a `§` in the margin. Rules are hairlines in the palette's `--line`.
  There is no running-head label: the title and the contents say where the
  reader is, and a quiet folio number ("3 of 6") sits in the paper's corner.
- Prose keeps a 74ch measure; code blocks and tables take the whole text
  column; "On this page" has its own margin column, sticky beside the text.
  The sheet is at most 78rem wide, so on very wide windows the red stone
  shows to its right. Below 1100 px the frontispiece becomes a band above
  the sheet with the contents on one wrapping line, and below 820 px "On
  this page" moves under the title.
- Shell blocks (`sh`, `shell`, `console`) are coloured at build time by an
  owned tokenizer, [`docs/shell_code.ts`](../../apps/website/docs/shell_code.ts):
  prompt, command, flags, strings, comments, variables, operators, and, in
  a console session, output lines. Every colour is one of the Agda palette's
  (`playground/src/themes.ts`), which keeps WCAG AA contrast on the stone.
- Every code block has a Copy button that names what it copies, turns to
  "Copied" and announces it in a status region. A block with prompts or
  output carries its bare commands in `data-copy`, derived at build time,
  so the copy has neither.
- The Japanese tutorial はじめての Agda shares the folio: the same
  frontispiece with its four lessons as the contents, the slab sheet with a
  folio number ("3 / 4") and no label above the title, the lesson beside
  the editor on the paper, and previous and next links that name the
  neighbouring lessons by their headings. Japanese falls back from
  EB Garamond to a system Mincho (Hiragino Mincho ProN, Yu Mincho, Noto
  Serif JP) with no new font download, and the tutorial uses lining
  figures, because an old-style 0 reads as a letter beside kana. Its worked
  answer is an Agda block coloured at build time with a copy button.
- The frame's rules shared by both live in
  `public/design/agda-oxide/folio.css`, after `styles.css`; `docs/docs.css`
  and `tutorial/tutorial.css` keep only their own. The copy buttons are
  `playground/src/code_copy.ts`, beside `code_html.ts`, with each page's
  words; they announce through a polite live region rather than a second
  `status` role.
- The Agda colouring keeps one language server session per build process,
  shared by pages transformed concurrently, because the server accepts one
  `initialize`.

## Evidence

- Unit tests: `docs/shell_code_test.ts` (tokens, continuation, sessions,
  copy text, escaping, palette) and `docs/layout_test.ts` (page list, old
  anchors, frame, neighbours).
- The tutorial's browser test also checks the folio number, the current
  lesson, the named neighbours, and copying the coloured worked answer.
- Browser tests: `docs/browser_test.js` follows every next link, checks the
  current page, the sections list, the old anchors, shell colours, copying
  by pointer and keyboard against the clipboard, and 320 px layouts.
- Screenshots at 390, 1280, 1600 and 2400 px were compared before and after.

## Open questions

- The site is light only, so there is no dark palette for the docs.
- The Markdown/SSG lane's generated copy should reuse `layoutDocsPage`
  rather than a second frame.
