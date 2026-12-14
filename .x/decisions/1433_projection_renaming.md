# Rename record projection signatures over variables

After checking a module application, inspect the values of its section
arguments. When they all force to variables in scope, substitute the
corresponding slots under each projection's binders. This retains the
checked signature without quoting the expanded hierarchy of record
indices. A section prefix, defined slots, delayed local types, rewriting
or operand capture keeps the previous path. Inferred hidden arguments
must resolve to plain variables as well.

The depth-12 control in applied_modules_test.ml has 15 definitions.
In reference mode with one job, the minimum step budget went from
8,884 to 704. One step less failed with resource exhaustion in each
build. At depth 16 maximum RSS in bytes was 24903680, 10846208,
10862592 and 24903680 in before/after/after/before order.
Agda 2.8.0 --double-check and all four modes accepted both the deep
and correctly indexed examples and rejected the wrong level.

[Package measurements](../bench/history/2026_12_15_projection_renaming/README.md)
cover Extras, Pseudofunctor and Opposite.
