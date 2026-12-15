# 1667. Separate argument patterns from clause heads

Keep clause head resolution, grouping and field alignment in `Patterns`.
`Patterns_arguments` handles the recursive readings of arguments,
record fields, operator patterns and forced constructors. Keep the
unboxed `argument_form` operation inline and qualified at the boundary.
The two implementations now have 526 and 372 lines. Remove only the
migration allowance for `patterns.ml`.

Move the three constructor-reading cases into a registered argument
suite at their original position. Keep the seeded lambda generator at
the same entry point. The original proof module re-exports the examples
for field, literal, record, qualified and forced constructor patterns.
These examples are specification checks.

The 155 cases for patterns, copatterns, clauses and with-clause relevance
passed. Agda 2.8.0 checked the two roots under `--safe --without-K` with
ignored interfaces. Agda Oxide checked each root in all four modes.
Comparing 25 inputs in four modes preserved declaration counts, steps
and diagnostics. [The original pattern proof](../bench/history/2026_12_15_pattern_modules/README.md)
preserved its step and resource boundaries with a small increase in
reference allocation.
