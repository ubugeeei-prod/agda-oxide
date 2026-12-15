# Editor viewport split

Compare the editor at `206ffd917` with the split described in
[decision 1589](../../../decisions/1589_editor_viewport_and_phone_tests.md).
Both production builds used the same compiled Agda core and the same
`agda-oxide/semantics/core/unify.agda` input. Chromium 159.0.8154.6 ran
on a shared Darwin 25.4.0 arm64 host.

Use the Agda editor path of [the browser benchmark](../../editor/browser_bench.mjs)
with the two builds mounted side by side, one fresh page at a time.
Run four pairs twice, reversing the order on even pairs. Each run opens
the file, types 60 characters, scrolls 60 times by 640 pixels, pastes
the first 100,000 code units and types five times at the first 10,000 line
starts or as many as the document contains. Hash the final document with
SHA-256 after the heap measurement. All 16 outputs matched.

The table takes the median of the eight [per-page results](samples.csv)
for each build. Timings include painting. Memory is the change in live
JavaScript heap after garbage collection.

| Metric | Before | After |
| --- | ---: | ---: |
| Open (ms) | 29.65 | 26.25 |
| Typing median (ms) | 14.75 | 14.65 |
| Typing p95 (ms) | 15.70 | 15.75 |
| Scroll median (ms) | 16.60 | 16.65 |
| Scroll p95 (ms) | 17.70 | 18.05 |
| Paste (ms) | 7.80 | 6.80 |
| Multiple cursors median (ms) | 23.05 | 23.10 |
| Heap after open (MB) | 0.595290 | 0.595356 |
| Heap after edits (MB) | 5.561024 | 5.560310 |

The largest increase was 0.35 ms at the scroll p95. Typing and scrolling
medians moved by at most 0.10 ms. The sample is small and sensitive to
frame timing, so these measurements support no general speed claim.
