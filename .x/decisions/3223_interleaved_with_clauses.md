# Keep adjacent with-clauses together in interleaved blocks

Agda 2.8.0 accepts an ellipsis immediately following a with-split in
an interleaved mutual block. Moving another function between them
leaves the split without its clauses. Remember one head token only
across adjacent with-clauses, clearing it before each declaration.
Use it solely to select the group. Keep the original clause for
ordinary pattern expansion, coverage and termination checks.

The focused suite passed 101 declaration cases, including a reduction
through the second branch, an interrupted split and incomplete
coverage. Agda Unimath's intermediate value theorem went from an
unsupported clause head at 166:5 to 67 definitions in reference
mode. Will all other evaluator modes agree on the entire proof?

See the [control measurements](../bench/history/2026_12_21_interleaved_with_clauses/README.md).
