# Imported scopes and directives

[Decision 1652](../../../decisions/1652_imports_scope.md)

Start at `cd826c3c8` with the [quotation split](../2026_12_15_quotation_modules/README.md)
on both sides. Compare the original and separated imports implementation
using the original `imports_test.ml` entry as a callable function.
Keep all input modules, expected diagnostics and assertions fixed.
Use the same pinned release compiler, machine and counters as the
quotation comparison.

Run fresh processes serially, alternating the first build. Discard one
warmup pair. Within each process warm the full suite, collect a full major
cycle, then time two more passes. Divide the changes in CPU time and
allocated bytes by two. Compare the complete output of each pair.

In [12 pairs](imports.csv), median CPU milliseconds per pass went from
84.747 to 81.612. The median change within pairs was −2.05% with three
slower pairs. Allocation fell from 173,865,448 to 173,859,768 bytes per
pass in every pair. The separately registered suite kept all 42 case
titles in order, 387 test strings and 22 implementation strings.
