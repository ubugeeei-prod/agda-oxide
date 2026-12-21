# 3493. Wait for the enclosing use before a nested local split

An unpatterned local definition can pass its expected type to
a helper in a nested where block. When the domain is still open,
the inner block can reach its last retry before the enclosing
expression supplies the type. This happens at the nested split
in TypeTopology's proof that join preserves binary meets.

Use the existing postponement queue for the outer definition
when its signature still has an open meta and its local block
has a clause with a parenthesised first argument. Check the
whole block on retry, including coverage and termination. The
syntax only selects the checking order. The constructor cannot
choose a type. Keep the final retry mandatory and leave
shadowing lets, erased positions and field groups alone.

The regression compares a computed field and checks four
rejections. What accounts for the remaining step cost in the
duality proof? See the
[measurements](../bench/history/2026_12_22_nested_local_splits/README.md).
