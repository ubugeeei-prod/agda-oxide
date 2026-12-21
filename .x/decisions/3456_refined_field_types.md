# 3456. Retain completed calls in field types after a later split

In the last local clause of `Groups.Large`, splitting the nested
pair of an equivalence and a homomorphism revisits types from the
earlier split. A sample showed `Context.refine` rebuilding the
proof inside the family. The same expansion occurs in a dependent
pair when a natural number was split first.

Use the [existing readback of completed calls](3290_top_level_split_targets.md)
only when the refresh extends past the split slot into an earlier
definition or refinement. Re-evaluate the resulting terms with the
new environment. Only the short, ordinary unique contexts already
eligible for prefix analysis can take this path. Keep partial records,
Cubical, lines, endpoints, capture and rewriting on the previous path.
The readback still falls back on escaping operands. The four evaluators
check the earlier index and reject both a different index and a hole. See the
[measurements](../bench/history/2026_12_21_refined_field_types/README.md).
