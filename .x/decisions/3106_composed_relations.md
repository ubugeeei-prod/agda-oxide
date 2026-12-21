# 3106. Compare a binary relation under composition

The two sides of a transport may supply the same relation through
a named wrapper and through composition. Expose only a checked,
unsplit body with the original operands. Bound the telescope at
32 and require the same outer call and inner relation on both sides.
Keep this path in ordinary lossy inference without rewriting or
operand capture. Use the existing rollback-capable comparison for
the exposed calls and retain the original pair for ordinary forcing
on failure. How far does this extend to compositions hidden behind
further aliases? See the
[measurements](../bench/history/2026_12_21_composed_relations/README.md).
