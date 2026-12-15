# 1814. Separate size comparison from subtyping and solving

Keep the `Sizes` entry points. The comparison module owns size
views, comparison, and polarity analysis for datatype arguments.
The original module owns subtyping, domain checks, and constraint
solving. The same comparisons retain their work charges and
assignment order.

Move the polarity model to the comparison module's Agda file
and re-export its names from `sizes.agda`. Agda 2.8.0 checks both
files with `--double-check`. Agda Oxide checks the same 14 model
definitions as before. The model proves the stated polarity laws.

Keep `sizes_test.exe` and its two suites. The comparison,
constraint, and differential groups preserve the 34 named cases
and 3,000-input comparison with frozen Agda verdicts. Ordered
progress also matches for the meta and instance tests, for 234
cases across the three targets. The pinned build, `@fmt`, `@lint`,
and the nine replay command cases pass.
The longest source file is 638 lines.

The [six sized modules and paired measurements](../bench/history/2026_12_15_size_comparison_modules/README.md)
check compiler behavior and cost on the pinned standard library.
