# Read Glue applications through the four-argument view

The two path recognizers and the saturated Glue recognizer share the
four-argument view from [decision 1617](1617_four_argument_view.md).
The left path checks the consumer and final point first. Its eliminator
prefix retains the original head test. The right opening checks the
fresh rigid point and the two lambdas before reading the remaining
arguments. Every primitive, capture, and budget guard stays in order.

The compiler checks that the spine view allocates no heap storage.
The opening tests include missing and extra arguments on both sides and
check that each rejection preserves fuel, depth, and solution count.
The full JIT evaluation suite, lint, formatting, and the pinned Agda
specifications pass. The CLI accepts the same cubical example in the
baseline native, current native, and reference modes.

The [paired measurements](../bench/history/2026_12_15_glue_application_views/README.md)
preserve exact allocations, checksums, remaining fuel, and depth.
