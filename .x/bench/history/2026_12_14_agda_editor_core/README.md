# The editor core compiled to JavaScript

These figures measure `ag2o-editor`'s rope
([decision 1362](../../../decisions/1362_agda_code_editor.md)), compiled by
`ag2o build --target js`, on the core operations of the editor benchmarks.
The host is Apple Silicon with Node 26.13.1, and the machine was shared, with
a load average between 10 and 50. Each figure comes from one run after
compilation, so treat it as indicative.
[`core_bench.mjs`](../../editor/core_bench.mjs) reproduces the runs.
Every run first compares the loaded rope with the source text.

## Choosing the leaf representation

The first leaf kept only a host string. Each query converted the piece's
string with `primStringToList`, computed code units and scanned them. With
2048-unit chunks, each `line-start` cost 130–220 µs and each one-unit insert
110–430 µs on `unify.agda`.

The current leaf keeps a measured buffer, as Monaco's piece tree buffers keep
their line starts. The buffer holds the string, its length in code units and
the offsets of its breaks. Once measured, a query only compares offsets.

| Leaf | `line-start` | Insert one unit |
| --- | ---: | ---: |
| String scanned on each query (2048 units) | 130–220 µs | 110–430 µs |
| Measured buffer (1024 units, 64 lines) | 0.7–4.8 µs | 4.6–9.1 µs |

Chunk length mattered little once breaks were precomputed: 256, 1024 and
2048 units were within the noise of this host. The number of lines per chunk
did matter. Without a line cap, a 1M-line file put 512 breaks in each chunk,
and `line-start` scanned them linearly at about 40 µs. Capping chunks at 64
lines brought it down to 4.8 µs. The prelude's `min` and `max` recurse on
unary naturals and overflowed the stack on 130K-unit offsets, so the core
compares with `_<ᵇ_` instead.

## Measured buffers, 1024 units and 64 lines per chunk

| Input | Units | Lines | Chunks | Load | Insert one unit | `line-start` | `line-of` | Read a 60-line window | Insert at every cursor | Rope heap |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `unify.agda` | 131,911 | 3,700 | 133 | 9.7 ms | 5.8 µs | 0.70 µs | 0.80 µs | 38 µs | 15 ms (3,700 cursors) | 0.5 MB |
| `eval.agda` | 156,844 | 4,134 | 158 | 9.8 ms | 4.6 µs | 0.76 µs | 0.74 µs | 30 µs | 15 ms (4,134 cursors) | 0.3 MB |
| Synthetic, long lines | 10,000,000 | 163,935 | 10,246 | 286 ms | 6.1 µs | 1.5 µs | 1.5 µs | 5.2 µs | 39 ms (10,000 cursors) | 15.2 MB |
| Synthetic, `x\n` | 2,000,000 | 1,000,001 | 15,625 | 111 ms | 9.1 µs | 4.8 µs | 5.1 µs | 7.9 µs | 54 ms (10,000 cursors) | 77.2 MB |

- **Height.** After 10,000 inserts and the cursor edits, the trees were 16
  or 17 levels high over 10–26K leaves, within the AVL bound of
  1.44 log₂ n.
- **Window reads.** Reading a window costs two `line-start` calls and one
  `segments` walk. It is slower on the Agda files because their pieces are
  fragmented by the 10,000 random inserts that precede it.
- **Multi-cursor edits.** These apply one `replace` per cursor, from the last
  cursor to the first. A batched change set that walks the tree once is the
  next step.
- **Load.** Loading converts each chunk to a list of characters. It
  dominates the 10 MB load, at 29 ns per code unit.
- **Retained heap.** Each break offset is a list cell holding a `bigint`,
  about 77 bytes per line. A 1M-line file therefore keeps 77 MB, where
  Monaco keeps a `Uint32Array` of 4 MB. Packed offsets need a backend
  representation for small naturals, as decision 1341 already proposes, or a
  Wasm GC array.

## Against Monaco in Chromium

[`browser_bench.mjs`](../../editor/browser_bench.mjs) loads
`apps/website/editor/bench.html` with each editor, in a fresh page per
input. Both editors use the same frame (1000 × 700 px), font, size (14 px)
and line height (22 px). Monaco has no minimap and uses the playground's
Agda tokenizer. The setup was Chromium 159 headless under Playwright 1.65,
on the same loaded host (load average 18–33). Two runs gave the ranges
below.

| Input | Editor | Open | Keystroke median | Scroll step median / p95 | 100 KB paste | Keystroke at 10,000 cursors | Heap after open | Heap after edits |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `unify.agda` | Agda | 37–40 ms | 13–15 ms | 16.5–16.7 / 18.3 ms | 8–11 ms | 28–32 ms | 0.6 MB | 8.3 MB |
| `unify.agda` | Monaco | 43–57 ms | 13–16 ms | 16.6–16.7 / 19–20 ms | 17–18 ms | 119–126 ms | 1.7–2.1 MB | 21–22 MB |
| `eval.agda` | Agda | 37–40 ms | 13–15 ms | 16.7–16.8 / 19–20 ms | 11–12 ms | 35 ms | 0.7 MB | 8.6 MB |
| `eval.agda` | Monaco | 40–51 ms | 13–15 ms | 16.6 / 19–20 ms | 17–18 ms | 133 ms | 2.3 MB | 22–24 MB |
| 10 MB | Agda | 442–457 ms | 11–14 ms | 16.4–16.7 / 18–20 ms | 9–10 ms | 47–52 ms | 28.9 MB | 40.0 MB |
| 10 MB | Monaco | 141–146 ms | 13 ms | 16.7–16.8 / 20–21 ms | 12–27 ms | 134–145 ms | 23.6–24.2 MB | 47 MB |
| 1M lines | Agda | 199–216 ms | 10–13 ms | 16.5–16.7 / 18–20 ms | 12–13 ms | 46 ms | 45.4 MB | 58.6 MB |
| 1M lines | Monaco | 381–390 ms | 13–16 ms | 16.7 / 23–30 ms | 125–133 ms | 311–312 ms | 27–28 MB | 105–106 MB |

- **Keystroke and scroll** latencies end at the next frame, so both editors
  sit at the 16.7 ms frame floor. Neither has a long task there; p95 is
  where they differ.
- **10,000 cursors.** A keystroke takes 28–52 ms here against 119–312 ms
  for Monaco. The core performs one transaction in loops, and the view
  draws only the visible cursors.
- **Opening 10 MB** is 3× slower than Monaco, because each chunk is
  converted to a list of characters to measure it. Opening 1M lines is
  faster: the core keeps a few hundred bytes per chunk, where Monaco builds
  a line structure that also trips its large-file mode (over 300K lines).
- **Heap after opening** is larger for big files. The break offsets are
  lists of `bigint`s, as the Node figures above show.
- **Heap after edits** is smaller than Monaco's for every input. The
  multi-cursor edit's undo entry shares the removed text with the tree.

### After feature parity

On a busier host (load average 37), with hover, completion, wrapping and
measured carets in the view, the shape held. `unify.agda`: open 37 ms
against 46, a keystroke at 10,000 cursors 36 ms against 150, and a paste
9.5 ms against 18.5. 10 MB: open 528 ms against 190, which is the remaining
loss. 1M lines: open 239 ms against 451, and a paste 13.6 ms against 133.

### Measuring without materialising characters

Under Node, measuring the 10 MB input took 811 ms in the compiled
`open-text`. The same steps fused into a loop over each chunk took 147 ms
with `bigint` offsets, and 34 ms with number offsets in a `Uint32Array`.
Decision 1362 specifies the string-fold fusion that would give the first,
and small naturals the second.

### With string-fold fusion

With string-fold fusion (`ab87c73ea`) and the break scan written as a left
fold, both scans of `measure` compile to loops over the string
(`size_of$chars0_1` and `feeds_onto$chars0_1`), and no list of characters
is built. On a quieter host (load average 4), loading with `core_bench.mjs`
compared as follows. The build before fusion was the one measured above.

| Input | Before fusion | Fused |
| --- | ---: | ---: |
| 10 MB, long lines | 336 ms | 161–215 ms |
| 2 MB, 1M lines | 106 ms | 79–80 ms |
| `unify.agda` | 4.2 ms | 2.6 ms |

The hand-fused loop above took 147 ms with `bigint` offsets. The remaining
cost is the `String.fromCodePoint` and `bigint` conversion of each code
point, which small naturals address.

## Backend observations

- **Dead allocation from `with`.** A `with` on a constructor pattern
  rebuilds the matched node in the generated helper even when nothing reads
  it, as in `split-with-12`. That costs one object per level of `split`.
- **Loops written with `with`.** The backend compiles a `with` to a separate
  function, so a loop that recurses through one becomes mutual recursion.
  Only self tail calls become loops, so the stack overflowed when the first
  `normalize` merged 10,000 cursors. Through `editor.host`, 10,000 cursors
  on a 10,000-line file now take 22 ms to select, 54 ms for typing, 63 ms for
  a backspace, 33 ms for undo and 44 ms to move down.
- **Unary unfolding of `literal + neutral`.** Ag2O unfolds `55296 + x` into
  unary form during conversion and exhausts its budget, where Agda does not.
  The surrogate encoding therefore writes `x + 55296`.
