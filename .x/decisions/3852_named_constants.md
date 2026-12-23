# Solutions name large finished constants

A chain of definitions can use each earlier one twice, for example a pair type
`T n = P (T (n - 1)) (T (n - 2))`. In memory the value of `T n` is a small graph.
A solution copied it as a tree, so 24 levels cost 878,996 steps and 28 levels
0.38 s.

- **Name:** when the value to copy is the very object read for a finished
  constant, the solution holds the constant's name. Agda keeps the name too.
  Only values of at least 256 applications count, among the 16 newest.
- **Keep:** the large values stay available across declarations. The type of
  a finished definition then holds the same object that a later read returns.
- **Drop:** sealing or unsealing a definition empties the table. A value read
  during a trial is not kept, because the trial may take back a solution that
  the value went through.

The table of small constants records the retraction count in each entry. It
was rebuilt at every retraction before.

A graph whose large nodes have no name of their own is still copied as a tree.
[Measurements](../bench/history/2026_12_24_named_constants/README.md).
