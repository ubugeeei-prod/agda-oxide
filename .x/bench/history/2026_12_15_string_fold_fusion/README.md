# String-fold fusion in the JavaScript and Wasm backends

[Decision 1362](../../../decisions/1362_agda_code_editor.md) asks the
backends to compile a fold over `primStringToList s` to a loop over the
code points of `s`. `Erase.string_fold` recognises a definition whose first
parameter is a list it splits once and consumes only through self tail
calls on the rest. Both emitters compile `Call (g, String_to_list s :: …)`
of such a `g` to a loop that reads each code point (`codePointAt` in
JavaScript, the string's code units in Wasm, in both string modes) and
builds no list. Other calls of `g` are unchanged.

In `ag2o-editor`, `editor.units.size-of` has this shape and is fused.
`feeds-of` is a right fold that conses an offset per line break, so it is
not; `measure` still builds a list of characters for it.

## Measurement

`.x/bench/editor/core_bench.mjs` on the rope compiled with `--target js`,
loading the 10 MB synthetic input (`synthetic:10000000:long`). "Before" is
the same module with the fused call replaced by the original
`size_of($toList(…))`, so only the fusion differs. Node 26.13.1, Apple
Silicon, shared host (load average about 7–10), six interleaved runs each:

| Build | Load, ms (sorted) | Median |
| --- | --- | ---: |
| Before | 335.7 339.7 340.3 341.8 346.4 355.6 | 341 |
| After | 273.3 292.7 296.9 297.2 301.4 346.1 | 297 |

The load is 13% faster. A first, noisier round on a more loaded host gave
1,185 against 366 ms for one run. The rest of the 10 MB load is `feeds-of`
and the rope. When `editor.units` computes the break offsets as a left fold
with an accumulator, as decision 1362 plans, both scans fuse; the decision's
hand-fused prototype measured 811 ms against 147 ms with `bigint` offsets.

The browser bench (`browser_bench.mjs`) needs the assembled site, which
this worktree cannot build without installing packages, so it was not run.
