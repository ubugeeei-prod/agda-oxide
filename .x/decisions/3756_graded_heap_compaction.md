# Check the remaining Graded Heap modules with compaction

Continue the [Heap runs](3754_graded_heap_replays.md) in the
[same export](3735_graded_type_theory_timeouts.md). The first run
of Everything exhausted its heap in Has-box-cong.Equivalent.For-level.
Keep the interfaces that were written before the failure.

Use the same 7 GiB heap limit for the five individual Heap roots.
Enable compaction and use a smaller heap growth factor. Start with
Soundness so later roots can use its interface. The runs differ in
both garbage collection and available interfaces, so the results
do not isolate the effect of either change.

```sh
rtk proxy /usr/bin/nice -n 16 /usr/bin/time -lp agda \
  --library-file=../libs --no-default-libraries "$file" \
  +RTS -M7G -c -F1.4 -RTS
```

Only the first row used the previous `+RTS -M7G -RTS` settings.

| File | Exit | Wall s | User s | Maximum RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `Everything.agda` | 251 (heap) | 1062.81 | 805.66 | 5314904064 |
| `Graded/Heap/Soundness.agda` | 0 | 62.27 | 58.36 | 6488424448 |
| `Graded/Heap/Examples.agda` | 0 | 49.47 | 39.05 | 2237104128 |
| `Graded/Heap/Examples/Linearity.agda` | 0 | 79.20 | 46.30 | 2211381248 |
| `Graded/Heap/Non-interference.agda` | 0 | 141.28 | 118.00 | 6459047936 |
| `Graded/Heap/Non-interference/Examples.agda` | 0 | 68.90 | 54.65 | 2333933568 |

Agda now accepts 30 of 34 timeouts in Graded Type Theory. The
[metric-spaces ledger](../bench/history/2026_12_23_unimath_metric_spaces_index/README.md)
lists 189 outstanding files across the 47 projects. Applying those
30 results and the [literature index](3750_unimath_literature_timeouts.md)
leaves 156 accepted and 33 undetermined. The Ag2O count is unchanged.
Can the same settings finish Definable, both README roots and
Everything?
