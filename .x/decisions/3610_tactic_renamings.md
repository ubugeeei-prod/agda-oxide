# Skip plain renamings when retaining tactic operands

The [closed prefix check](3609_closed_tactic_prefixes.md) used one
of its eight slots even for a definition whose entire body was just
another name. Follow those names with a tail call and charge a step
for each one. Retain the same bound for bodies that add operands.
Keep the existing checks on sealing, builtins and rewriting.

The regression interleaves renamings with fixed operands. Agda 2.8.0
with double checking and all four release modes return 121 for chains
of three, eight and nine definitions and reject 211 at depths three
and nine. Before this change, nine withheld the quotation. A two-name
control returns 12 and rejects 22.

The pinned Propositional example still stops at 160:18. A separate
probe drops one fixed argument inside a wrapper and quotes only the
argument supplied by the caller. Can the checker recover the latter
without assuming that the rest of the spine is unchanged? No file
is credited.

See the [control measurements](../bench/history/2026_12_22_tactic_renamings/README.md).
