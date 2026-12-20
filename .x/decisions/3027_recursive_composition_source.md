# 3027. Check a recursive source type in partial composition

In an inlined composition the hidden source type can itself depend
on a recursive call at a smaller subtree. Recognize the checked
composition telescope and the exact inferred argument. At depth
zero, visit the small source type directly before the inlining step
drops it. Keep the existing check of the result family. Preserve
every recursive call in the termination analysis.

Two nondecreasing examples and an opaque control still fail. Could
another higher-order operator need both of these visits? See the
[measurements](../bench/history/2026_12_21_recursive_composition_source/README.md).
