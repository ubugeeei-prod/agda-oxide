# Wait for an open field of a constructor index

A list index can be headed by cons before the surrounding application
has determined its first element. A pattern lambda checked at that
point needs a runtime solution for a constructor binder. The open
element is still applied to every variable, including an erased tail.

When erasure is enabled, look one constructor deep in an index before
checking the split. Delay the lambda if an immediate field is flexible.
Charge the field walk to evaluation and keep the ordinary forced check
if no operand resolves the field. Index unification and the checks on
runtime solutions are unchanged.

The regression applies a parenthesized partial application to a list
proof. Agda 2.8.0 accepts the natural result and rejects a universe in
its place. The old checker rejected the first example during the split.
Both outcomes now agree. [Release checks and timing](../bench/history/2026_12_19_cubical_mini_list_predicates/README.md)
cover the original list equivalence and its pairwise importer.
