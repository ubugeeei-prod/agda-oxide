# Share bounds from opening a transport through closing its components

[Closing dependent pairs](1381_pair_lines.md) left the evaluator repeatedly
looking for the fresh interval point in shared proofs. Outside a conversion,
each large traversal built its own table of visited values. Opening the
family and closing its components lost each other's work.

Use the [existing exact bounds](0984_operand_bounds.md) for the dynamic
extent of an outermost transport or transported projection. Only start
a scope outside an existing one during unique inference without rewriting
or operand capture. Opening caches and other observations remain disabled.
Reuse a nested table only under the existing solution guard. Retain the
256-visit activation threshold, 256 slots, identity check and accounting
for every hit. Restore both the table and the solution stamp on exceptions
as well as success. The sparse rename policy stays unchanged.

With a resident completed subtree of size n, k further reads take k visits
instead of repeating the n visits each time. Collisions and evictions can
still cause new walks. The test checks 512 reads and the cost of the next
read after exit. It exercises disabled scopes and exhaustion during a walk.
The existing TransportScope model in eval.agda assumes exact contributions.
It does not prove that a runtime scope preserves those assumptions.

[Measurements](../bench/history/2026_12_15_line_bounds/README.md) show a 73.0% step reduction
to a common checkpoint. Pentagon still exhausts 100M steps and reaches
a higher memory peak at that cutoff. Which subtrees dominate the later
declaration, and can the checker avoid constructing them?
