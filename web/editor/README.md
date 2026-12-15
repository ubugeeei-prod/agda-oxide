# The Agda editor

This page edits Agda with a core written in Agda. The text, the line index,
the selections and the undo history are [`ag2o-editor`](../../lib/agda/editor/README.md),
compiled by `ag2o build --target js` into `generated/`. The page
renders, routes input and talks to the checker:

- [`src/core.ts`](src/core.ts) wraps the compiled module with numbers and
  arrays and cuts files into the chunks the core expects.
- [`src/viewport.ts`](src/viewport.ts) renders only the visible lines, one text
  node per line, and colours them with the CSS Custom Highlight API. It
  draws selections and cursors in a separate layer.
- [`src/view.ts`](src/view.ts) handles input through
  `EditContext` where the browser has it and a hidden textarea elsewhere.
- [`src/main.ts`](src/main.ts) connects the playground's checker worker
  for diagnostics and semantic tokens. Until the tokens of the current
  revision arrive, [`src/lexer.ts`](src/lexer.ts) colours the visible
  lines.
- Hover, Ctrl/Cmd+click and F12 for definitions, and completion from the
  checker's symbols and the keywords use the same worker. Space or Tab after
  `\abbreviation` applies the playground's input method; undo restores the
  abbreviation. Alt or Ctrl moves and deletes by words. Alt+Z, or the
  button, wraps lines in documents of up to 20,000 lines.
- [`bench.html`](bench.html) hosts this editor or Monaco for
  [`.x/bench/editor/browser_bench.mjs`](../../.x/bench/editor/browser_bench.mjs).

The playground keeps Monaco until the coordinator agrees to replace it on
the basis of the benchmarks.
[Decision 1362](../../.x/decisions/1362_agda_code_editor.md) records the
design.

The browser tests run in Chromium, through EditContext, and in WebKit,
through the textarea fallback (the `editor` and `editor-webkit` projects).

`dune build @web/editor/generated` builds the core and its TypeScript
declarations before the web checks and build.
