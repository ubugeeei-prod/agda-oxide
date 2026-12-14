# A code editor written in Agda

The owner asked for "something like Monaco but better, in Agda". It should
be hosted in the playground, use current browser APIs, and perform well
enough in a browser to serve as a benchmark for the JavaScript and Wasm
backends. This record surveys the state of the art and Monaco's
architecture. It then fixes the design of `ag2o-editor` and of its host
page, and defines the benchmarks that will decide whether it replaces Monaco
in the playground. Monaco stays until the coordinator agrees on the basis
of those results.

## Survey

### Monaco and VS Code

- **Text.** VS Code 1.21 replaced an array of line objects with a piece
  tree: a piece table in a red-black tree, where each node caches the length
  and the line-feed count of its left subtree
  ([Lyu, "Text Buffer Reimplementation", 2018](https://code.visualstudio.com/blogs/2018/03/23/text-buffer-reimplementation)).
  - The old model took about 600 MB for a 35 MB file with 13.7M lines. The
    piece tree stays "very close to the original file size", and files load
    in 64 KB chunks.
  - Each buffer keeps its line starts, so a line lookup is O(log n).
  - V8's 256 MB maximum string length ruled out a single-string buffer.
  - The source is in
    [`pieceTreeTextBuffer/`](https://github.com/microsoft/vscode/tree/9e3d39123a1eaea5dfd14fa2f27e54392b08a52f/src/vs/editor/common/model/pieceTreeTextBuffer).
- **Rendering.** Each view line is an HTML string with one
  `<span class="mtk…">` per token part
  ([`viewLineRenderer.ts`](https://github.com/microsoft/vscode/blob/9e3d39123a1eaea5dfd14fa2f27e54392b08a52f/src/vs/editor/common/viewLayout/viewLineRenderer.ts#L1021)).
  - Rendering stops after 10,000 characters of a line, and tokenization
    after `maxTokenizationLineLength` = 20,000
    ([`editorConfigurationSchema.ts`](https://github.com/microsoft/vscode/blob/9e3d39123a1eaea5dfd14fa2f27e54392b08a52f/src/vs/editor/common/config/editorConfigurationSchema.ts#L95-L98)).
  - Files over 20 MB or 300K lines switch to "large file optimizations",
    which turn off features
    ([`textModel.ts`](https://github.com/microsoft/vscode/blob/9e3d39123a1eaea5dfd14fa2f27e54392b08a52f/src/vs/editor/common/model/textModel.ts#L188-L191)).
  - VS Code is moving rendering to the GPU: first WebGPU
    ([1.96](https://code.visualstudio.com/updates/v1_96), with a DOM
    fallback for long lines, decorations and wrapping), then a Rust→Wasm
    renderer that used 27–57% less CPU time to scroll
    ([1.149](https://code.visualstudio.com/updates/v1_149)).
- **Tokenization.** Tokenization runs per line, time-sliced on the main
  thread in idle callbacks that "yield every 1-2ms"
  ([`textModelTokens.ts`](https://github.com/microsoft/vscode/blob/9e3d39123a1eaea5dfd14fa2f27e54392b08a52f/src/vs/editor/common/model/textModelTokens.ts#L462-L500)).
- **Input.** Input came from a hidden `<textarea>`: "The focus will always
  be in the textarea"
  ([`textAreaEditContext.ts`](https://github.com/microsoft/vscode/blob/9e3d39123a1eaea5dfd14fa2f27e54392b08a52f/src/vs/editor/browser/controller/editContext/textArea/textAreaEditContext.ts#L179-L180)).
  - IME composition bugs and screen-reader control led to an EditContext
    implementation ([issue 222010](https://github.com/microsoft/vscode/issues/222010)).
    It became the default in [1.101](https://code.visualstudio.com/updates/v1_101).
  - The textarea path remains for browsers without EditContext.
- **Bundle size.** A user report measures Monaco 0.57's main-thread
  JavaScript at 3.9 MB (987 KB gzipped)
  ([monaco-editor issue 5507](https://github.com/microsoft/monaco-editor/issues/5507)).
  This is not an official figure.

The dated parts are therefore:

- one DOM span per token;
- a textarea input model, still the fallback;
- main-thread, line-by-line tokenization with hard cutoffs;
- a mutable model that background work cannot snapshot cheaply;
- a large monolithic bundle.

Monaco already has the piece tree, viewport rendering and EditContext,
which this design keeps.

### Other editors and data structures

- **CodeMirror 6.** The document is an immutable tree of lines, with up to
  32 children per node
  ([`text.ts`](https://github.com/codemirror/state/blob/main/src/text.ts)).
  - Changes are change sets in the coordinates of the original document,
    with `compose`, `invert` and position mapping with a bias
    ([guide](https://codemirror.net/docs/guide/)).
  - Collaboration is central-authority OT on those change sets. CRDTs were
    rejected because their per-character metadata has no upper bound
    ([Haverbeke, 2020](https://marijnhaverbeke.nl/blog/collaborative-editing-cm.html)).
  - CodeMirror uses EditContext on Chrome 126+, after several bug-fix
    releases
    ([changelog](https://codemirror.net/docs/changelog/),
    [forum](https://discuss.codemirror.net/t/experimental-support-for-editcontext/8144)).
  - Lezer reparses incrementally and reuses subtrees
    ([Lezer](https://marijnhaverbeke.nl/blog/lezer.html)).
- **Zed.** The rope is a `SumTree` of chunks: a B+ tree whose summaries form
  a monoid (bytes, UTF-16 length, lines). Any summary dimension can be
  searched in O(log n), and snapshots are shared with background parsers
  ([Zed, 2024](https://zed.dev/blog/zed-decoded-rope-sumtree)).
- **xi-editor.** Its rope combines node summaries bottom-up, as a monoid
  ([rope science](https://xi-editor.io/docs/rope_science_01.html)).
- **Background.**
  - Ropes: Boehm, Atkinson and Plass,
    [*Ropes: an Alternative to Strings*](https://doi.org/10.1002/spe.4380251203), 1995.
  - Join-based balanced trees: Blelloch, Ferizovic and Sun,
    [*Just Join for Parallel Ordered Sets*](https://arxiv.org/abs/1602.02120), SPAA 2016.
  - Finger trees: Hinze and Paterson,
    [*Finger trees*](https://www.cs.ox.ac.uk/publications/publication3989-abstract.html), JFP 2006.

### Collaborative editing

- **OT with a central server.** Clients send index-based operations, the
  server orders them, and clients rebase their pending work.
  - [Google Wave OT](https://apache.googlesource.com/incubator-retired-wave/+/refs/tags/wave-0.4-rc1/whitepapers/operational-transform/operational-transform.html)
    and CodeMirror use this design.
  - It needs no per-character identity.
- **CRDTs.**
  - [YATA/Yjs](https://github.com/yjs/yjs): its overhead was measured at
    53% of the text on a real trace
    ([Jahns, 2020](https://blog.kevinjahns.de/are-crdts-suitable-for-shared-editing/)).
    A [Lean proof of convergence](https://github.com/iasakura/lean-yjs)
    exists.
  - Fugue minimizes interleaving
    ([Weidner and Kleppmann](https://arxiv.org/abs/2305.00583)).
- **Eg-walker.** Eg-walker stores plain index-based operations in an event
  graph. It builds CRDT state only transiently, to merge concurrent
  branches. It needs an order of magnitude less steady-state memory than
  CRDTs and merges long branches orders of magnitude faster than OT
  ([Gentle and Kleppmann, EuroSys 2025](https://arxiv.org/abs/2409.14252)).

### Browser APIs

- **EditContext** decouples text input from a contenteditable DOM. It
  shipped in Chrome and Edge 121. Firefox and Safari have not shipped it
  ([W3C draft](https://www.w3.org/TR/edit-context/),
  [MDN](https://developer.mozilla.org/en-US/docs/Web/API/EditContext_API),
  [Chrome](https://developer.chrome.com/blog/introducing-editcontext-api)).
  `textupdate` does not fire for Enter, so editors also handle the
  `beforeinput` event `insertParagraph` (VS Code issue 222010).
- **The CSS Custom Highlight API** styles ranges without touching the DOM.
  It is Baseline: Chrome 105, Safari 17.2 and Firefox 140
  ([spec](https://www.w3.org/TR/css-highlight-api-1/),
  [MDN](https://developer.mozilla.org/en-US/docs/Web/API/CSS_Custom_Highlight_API)).
  - The specification recommends `StaticRange`, because live ranges must be
    updated on every DOM mutation, and Blink's
    [intent to ship](https://groups.google.com/a/chromium.org/g/blink-dev/c/Q21BQb-zV0w)
    says the same.
  - WebKit's repaint cost grew with the number of ranges
    ([bug 323171](https://bugs.webkit.org/show_bug.cgi?id=323171), half
    fixed).
  - No primary source measures highlights against spans. Our own benchmark
    has to.
- **Paint measurement.** `content-visibility` skips rendering of off-screen
  content ([web.dev](https://web.dev/articles/content-visibility)). The
  [Event Timing API](https://w3c.github.io/event-timing/) measures from an
  event to the next paint.
- **Wasm GC** is part of WebAssembly 3.0
  ([announcement](https://webassembly.org/news/2025-09-17-wasm-3.0/)) and
  ships in Chrome 119, Firefox 120 and Safari 18.2.

## Decisions

### Text: a persistent piece rope with a line index

`editor.rope` stores the text as an AVL tree whose leaves are pieces
`(buffer, start, size, breaks)`. Each node caches its height, its length in
UTF-16 code units and its line breaks.

- **Concatenation** is Blelloch, Ferizovic and Sun's join without a middle
  key. `split` and `replace` are built on it, and so are the line queries
  `line-start` and `line-of`.
- **Pieces** follow Monaco's piece tree: a buffer is a host string measured
  once (its length and the offsets of its breaks).
- **Persistence** follows CodeMirror and Zed: every edit returns a new tree
  that shares the untouched subtrees, so undo entries, the checker worker
  and a background highlighter can hold snapshots for free.

One constraint of safe Agda chose the leaves. Agda can make strings with
`primStringFromList`, but `--safe` provides no law relating the characters
of the result to its input. A core that built strings could not prove what
they contain. The core therefore never creates text: every piece is a slice
of a string the host supplied, and the host reads a slice with
`String.prototype.slice`.

UTF-16 code units are the unit of every offset. The DOM, EditContext and the
playground's language server (`positionEncoding: "utf-16"`) all count them,
so no conversion is needed anywhere. The host normalizes line endings to
`\n` on load, as Monaco does, and restores the file's convention on save.

The host passes a file as chunks of at most 1024 code units and 64 lines,
cut after a line feed and never inside a surrogate pair. The
[measurements](../bench/history/2026_12_14_agda_editor_core/README.md) chose
these bounds. Recursion on a chunk is bounded by its length.

Proved, against `flatten`, the list of code units a rope stands for:

- **Caches.** Every cache agrees with the text (`size-correct`,
  `breaks-correct`).
- **Edits.** `⊕`, `split` and `replace` compute the expected list (by
  `take` and `drop`) and keep every cache valid.
- **Line index.** `line-start j` is the offset just after the j-th break,
  and `line-of i` is the number of breaks before offset i.
- **Measuring.** Measuring a string and searching its break offsets agree
  with its code units.

Balance is not proved: heights only steer cost.

### Edits: a change algebra ready for collaboration

A change is a sequence of replacements. Each replacement names the offset,
the removed text and the inserted text, so it is invertible without the
document.

- **Composition** is concatenation. It is associative, with the empty change
  as its unit.
- **Inversion** reverses the sequence and swaps removed and inserted text.
- **Laws.** On the list model, `apply (invert c) (apply c t) ≡ t` whenever
  `apply c t` succeeds, `invert (c ∙ d) ≡ invert d ∙ invert c`, and
  `invert ∘ invert ≡ id`. On ropes, `replace` followed by its inverse
  restores the text.
- **Multi-cursor edits.** The host gives a transaction as disjoint ranges in
  the coordinates of the original document, as CodeMirror's change sets do.
  The core orders them from the last to the first, so that each one keeps
  its coordinates.
- **Cursor mapping.** Positions map through a change with an explicit bias
  (before or after an insertion at the same offset). Selections are mapped,
  sorted and merged after every transaction.

The representation is index-based, as OT uses. That is deliberate.

- A central-authority rebase, as in Wave and CodeMirror, needs only these
  operations and position mapping.
- Eg-walker records exactly such operations in its event graph. It merges
  concurrent branches with a transient CRDT, and only while it merges.
- The editor core therefore carries no per-character identifiers. A
  collaborative layer can choose OT or Eg-walker without changing the core.
- Deleted text is a persistent subtree, so keeping it in undo entries costs
  O(log n).

### Undo

The history is two stacks of transactions with the selections before and
after each. Consecutive typing within a time window and on adjacent offsets
joins one entry; the host passes timestamps, so the core stays pure. Undo
applies the inverse change and restores the earlier selections, and redo
reapplies the change.

### Input: EditContext first

Where `EditContext` exists, the host attaches one to the editor element and
keeps its text and selection in step with a window of the document around
the cursor. It turns `textupdate` events into transactions and draws
composition ranges from `textformatupdate` with highlights. It also reports
the caret through `updateControlBounds` and `updateSelectionBounds`, and
handles `beforeinput` for Enter, deletion and history.

Elsewhere, Firefox and Safari today, a hidden `<textarea>` receives input
and composition events. It is positioned at the caret so that the IME
candidate window appears in place.

For accessibility, the editor element has `role="textbox"` and
`aria-multiline="true"` and is labelled. A visually hidden live region
announces the current line and diagnostics. The rendered lines remain real
text in the DOM, so screen readers and find-in-page see the visible window.

### Rendering: only visible lines, colour from highlights

- **Visible lines.** The view renders the lines in the viewport plus a
  margin, one text node per line, inside a spacer with the document's full
  height. Line height is fixed until wrapping is added.
- **Colour.** Syntax and semantic colour use the CSS Custom Highlight API.
  The host keeps one `Highlight` per token type, filled with `StaticRange`s
  over the visible text nodes, and styles each with `::highlight(name)`.
  Text nodes are never split per token.
- **Overlays.** Selections and cursors are absolutely positioned elements in
  a separate layer. They are measured from the text, but they never change
  the text's layout. Diagnostics use highlights for their squiggles and the
  gutter for their markers.
- **GPU.** WebGPU or canvas rendering is out until measurements show that
  DOM text with highlights cannot meet the frame budget. VS Code's GPU
  renderer exists because of span-per-token DOM cost, which this design
  avoids.

### Highlighting

The first colours come from a small lexical pass over the visible lines, so
the editor is never uncoloured. Semantic tokens come from ag2o's language
server through `textDocument/semanticTokens/full`, as the playground
already requests them. They apply to the revision the server checked, and
are mapped through any later changes by the same position mapping as
selections. ag2o's lexer is the reference for token classes. Moving it
into the worker as an incremental tokenizer is a follow-up.

### Checking

The hosted editor uses the playground's existing worker protocol: `didOpen`
and `didChange` with full text, debounced; hover, definition, semantic
tokens and document symbols through `navigate`; and diagnostics from
`publishDiagnostics`. The page materializes the full text only for the
worker, from the rope's segments. Incremental `didChange` ranges are a later
step, because the server rechecks whole modules today.

### Execution target

The core is compiled to JavaScript by `ag2o build --target js` now, and to
Wasm GC when the backend emits strings. The page uses only exported
functions over data, so it is independent of the target.

The core depends only on `ag2o-prelude`. When the UI runtime moves to Wasm
GC (lane C), the editor's chrome can move to `ui.core` views. The text view
stays a host component, because it owns the EditContext and the highlights.

### Benchmarks

Monaco and the Agda editor are measured in the same page under Playwright
with Chromium, using the harness under `.x/bench/editor/`. Inputs:

- `agda-oxide/semantics/core/unify.agda`, about 132 K code units;
- `agda-oxide/semantics/core/eval.agda`, about 157 K code units;
- a synthetic 10 MB file;
- a synthetic file of 1,000,000 lines.

| Benchmark | Measured as |
| --- | --- |
| Keystroke to paint | Event Timing `duration` for each of 200 typed characters, and `requestAnimationFrame` after dispatch; median and p95 |
| Paste | A 100 KB paste: time to the next paint |
| Scroll | A programmatic scroll through the file: frames over 16.7 ms and the total time |
| Open | `setValue` or load to first paint, for each input |
| Multi-cursor | 10,000 cursors (one per line), one typed character: time to paint |
| Memory | `performance.measureUserAgentSpecificMemory()` where available, else `heapUsed` after GC, after open and after 1,000 edits |

The core operations are measured separately under Node by
[`core_bench.mjs`](../bench/editor/core_bench.mjs). Its first results are in
the [benchmark history](../bench/history/2026_12_14_agda_editor_core/README.md):

| Input | Insert one unit | `line-start` |
| --- | ---: | ---: |
| 132 K code units | 5–6 µs | under 1 µs |
| 1M-line file | 9 µs | 5 µs |

A 10,000-cursor edit takes 39–54 ms. A 1M-line file keeps 77 MB of break
offsets, because naturals are `bigint`s.

### First results against Monaco

The page is [`apps/website/editor/`](../../apps/website/editor/README.md),
beside the playground. Monaco stays in the playground. The
[benchmark history](../bench/history/2026_12_14_agda_editor_core/README.md#against-monaco-in-chromium)
has the full table, which
[`browser_bench.mjs`](../bench/editor/browser_bench.mjs) produced in
Chromium 159.

- **10,000 cursors.** A keystroke takes 28–52 ms against Monaco's 119–312 ms.
- **100 KB paste.** 8–13 ms against 12–133 ms.
- **Opening 1M lines.** 199–216 ms against 381–390 ms.
- **Heap after edits.** Lower on every input.
- **Single keystrokes and scroll steps.** Both editors reach the next frame
  (16.7 ms).
- **Opening 10 MB.** About 450 ms against Monaco's 141–146 ms.
- **Heap after opening large files.** Larger than Monaco's.

The bundle is a fraction of Monaco's. The page's own chunk is 32 KB
(10 KB gzipped), and the Agda core is 57 KB before minification. Monaco's
chunk in the same build is 3.3 MB (847 KB gzipped).

Both losses come from the representation of naturals and from measuring
each chunk through a list of characters. They are the first targets for the
backend.

Before Monaco is replaced, the editor still needs:

- hover, go to definition and completion;
- the playground's input method for Agda's Unicode;
- word-wise movement;
- line wrapping;
- a WebKit run (EditContext is absent there, so the textarea path needs a
  test).

### Feature parity (amended)

The page in `apps/editor` now covers the features listed above. Each has a
Playwright case, run in Chromium with EditContext and in WebKit (Desktop
Safari) through the textarea fallback.

- **Hover and definition** ask the playground's worker
  (`textDocument/hover`, `textDocument/definition`) for the revision it
  checked. Definition is bound to Ctrl/Cmd+click and F12. A definition in
  another document (a builtin module) is ignored for now.
- **Completion** offers the document symbols of the last check, then
  keywords. It opens as a name is typed or with Ctrl+Space, and accepts
  with Enter or Tab.
- **The input method** reuses the playground's `input_method.ts` table, now
  exported. Space or Tab after `\abbreviation` translates it. A
  translation, like an accepted completion, is committed by the core's
  `insert-apart` as a history entry of its own, so undo restores the
  abbreviation. `editor.examples` checks this by evaluation.
- **Word movement and deletion** use Alt or Ctrl with the arrow keys and
  Backspace. They split words where Agda splits names: at whitespace and
  `.;{}()@"⦃⦄`. They are host functions over the line's text, because
  word classes need characters that the core does not read.
- **Wrapping** is toggled with Alt+Z or the page's button. It gives each
  line `ceil(length / columns)` rows of a monospaced width and keeps a
  prefix sum of rows. Lines wrap by CSS (`pre-wrap`, `break-all`) at exactly
  that width. Cursors and selections are measured from the text with
  `Range.getClientRects`, so they stay on the right row.
  - The prefix sum is rebuilt on every change, so wrapping is refused above
    20,000 lines.
  - A rows summary inside the rope, like Zed's SumTree dimensions, would
    remove the limit. That is the open question on visual lines below.

### Measuring without a list of characters: a backend primitive

Opening 10 MB is the remaining loss against Monaco. `measure` reads a chunk
through `primStringToList`, so the compiled code builds a list cell per
character and then walks it. The same work fused into a loop over the string
measured as follows, on the 10 MB input under Node on a loaded host:

| Measuring 10 MB | Time |
| --- | ---: |
| Compiled `open-text` today (a list of characters per chunk) | 811 ms |
| The same steps fused into a loop over the string, `bigint` offsets | 147 ms |
| Fused, with offsets as JavaScript numbers in a packed array | 34 ms |

Monaco's whole open of that file took 141–190 ms. No foreign binding is
needed, and none is allowed, since `ag2o-editor` is `--safe`. The fix is an
optimization in the backend that keeps the program's meaning:

- **String-fold fusion.** Consider a definition `g` whose first argument
  has type `List Char`. Its clauses match that argument only as `[]` and
  `c ∷ cs`, and it calls itself only as `g cs …` in tail position, with
  `cs` and nothing built from it. A call `g (primStringToList s) a…` then
  compiles to a loop over the code points of `s`, with
  `codePointAt` and an index advanced by one or two units. The loop binds
  `c` to each code point as a one-character string, and `[]` is the end of
  the string. The list is never built.
  - The result is the same, because `primStringToList s` is exactly the list
    of `s`'s code points and `g` only consumes it once, front to back.
  - The Wasm backend can do the same over a host string with the JS String
    Builtins of Wasm 3.0.
- **Small naturals.** The same loop with offsets as numbers is another four
  times faster. The Wasm lane's small naturals with a `bigint` fallback
  give that, and pack the break offsets for the heap row. Both backends now
  have them ([decision 1365](1365_wasm_strings.md#naturals-amended),
  [decision 1397](1397_javascript_small_naturals.md)).

When fusion lands, `editor.units` will compute the break offsets as a left
fold with an accumulator, so that both of its scans have this shape. Today
they are a structural right fold. `measure-correct` will be re-proved for
that form.

## Open questions

- **Packed break offsets.** The break offsets of a buffer are a list of
  `bigint`s. Small naturals as JavaScript numbers, or a Wasm GC array, would
  cut the 1M-line heap by an order of magnitude.
- **Batched change sets.** Multi-cursor edits apply one `replace` per
  cursor. A change set applied in one tree walk would bound a 10,000-cursor
  edit by the tree's size, not by cursors × height.
- **Balance.** Proving the AVL invariant would bound heights, not only
  record them.
- **Collaboration.** The rebase of concurrent changes (TP1) is not proved.
  An Eg-walker integration would need the event graph and its merge in the
  core.
- **Line wrapping and variable line heights** need a second summary (visual
  lines) in the tree, as Zed's SumTree does.
