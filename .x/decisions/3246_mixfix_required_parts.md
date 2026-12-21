# 3246. Check for required parts before reporting a mixfix conflict

An overloaded operator part can belong to multiple notations.
For expressions, filter a conflicting notation only when the atom
sequence lacks a necessary part. Count parts in joined sections,
ignore placeholder spaces and charge for each inspected atom and
name. Keep constructor patterns and qualified tail handling intact.

The parser must still resolve a complete reading and the checker
must verify the result. Can precedence eliminate further conflicts
where all parts are present? See the
[measurements](../bench/history/2026_12_21_mixfix_required_parts/README.md).
