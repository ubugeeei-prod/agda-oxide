# Bound retry searches through applied maps and their proofs

The circle construction pairs an applied map with two proofs.
Checking whether to retry this record expanded the same arguments
through both proofs. A diagnostic traversal reached 25 million
application visits during settlement. Bounding the search for this
pair alone moved the exhaustion to its enclosing pair with a lambda.

Recognize the applied variable or blocked call before forcing it.
Use the existing 1,024-visit search for that pair and its immediate
wrapper. Keep the parent pending at the cutoff. The search cannot
certify that a parent is closed when it runs out of visits. Keep
the previous guards for opaque blocks, faces, endpoint readback,
operand capture and rewriting.

All four evaluators cover the last complete search and one extra
visit for each shape, the reversed wrapper, an opaque block and a
hole before and after solving. The focused suite passed 194 cases.
A diagnostic run now reaches the imported Circle.Induction module,
where repeated searches for a blocked transport and a retained call
still exhaust the default budget. Neither root counts as covered.

See the [control measurements](../bench/history/2026_12_22_applied_map_proofs/README.md).
