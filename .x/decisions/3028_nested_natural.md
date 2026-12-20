# 3028. Refine a nested eta field with a natural literal

The [two adjacent splits](3024_adjacent_indices.md) can determine
a nested projection with an evaluated natural number. The evaluator
stores closed builtin naturals as literals. Let the nested eta
refinement compare their builtin type with the expected field type
before rebuilding either record. Keep relevance, projection identity,
domain conversion and index usability checks. Other literal types
are outside this rule.

Can the same builtin representation explain further blocked splits? See the
[measurements](../bench/history/2026_12_21_nested_natural/README.md).
