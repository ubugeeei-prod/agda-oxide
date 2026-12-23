# Compare and copy equal neighbors once

Types and values often use one part twice in a row, as in `A × A`. In memory
the two uses are one object. Comparing or copying each use doubles the work at
every level, so a definition with 40 levels exhausted the step budget.

- **Compare:** when both arguments are the very objects that were just
  compared, the comparison is skipped. What the first one solved or postponed
  still holds for the second.
- **Copy:** a solution copies such arguments once and uses the copy twice, so
  later comparisons find the sharing too. Copies stay separate while operands
  are captured or rewrite rules are active, as before.
- **Read:** the value of a finished constant is kept for the current
  declaration, so two uses of its name give one object. The table is dropped
  when an assignment is undone.

Condoluci, Accattoli and Sacerdoti Coen, "Sharing Equality is Linear"
(PPDP 2019), compare shared terms in linear time with a table of pairs. A
table for all pairs was tried here. It cost up to 9.7% on real files, and
0.1% on average after tuning, with one file still 2.3% slower. Looking only at the
neighbor needs no table.

Tests that need an expensive comparison built it by repeating one object. They
now put another argument in between or build separate copies.
[Measurements](../bench/history/2026_12_23_equal_neighbors/README.md).
