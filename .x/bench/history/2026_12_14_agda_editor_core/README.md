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
