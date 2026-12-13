# Keep arguments after a parenthesized operator

Group.Free line 185 applies a mixfix constructor pattern to further
arguments. Resolve its holes first, then append arguments through
the regular pattern parser to retain visibility and names. Use the
same dispatch for pattern synonyms. Sections remain invalid.

The pattern suite checks a trailing application and rejects excess
arguments at arity checking. The Agda model covers operand order.
No new syntax for sections is proposed.
[Free group checks and measurements](../bench/history/2026_12_13_free_groups/README.md)
