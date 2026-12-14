# Check complete dependent fields in their constructor branch

In the dependent binomial theorem the clauses give both projections for
`inl x`, then both for `inr x`. Grouping all first projections together
hides even the preceding clause while the second projection is checked.
The constructor `map-raise` needs the level determined by that clause.

Split the argument first and use the existing projection lambda checker
at the refined type. Require a defined eta record, a single parenthesized
constructor pattern with variable or wildcard children and complete runs
of fields in declaration order. Each run must start with a distinct
constructor. Require identical argument tokens within the run. The
ordinary split checker is responsible for coverage and typing. A later
clause cannot supply a missing field or introduce a binder into a
different branch.

Keep field helpers unless a later field applies a constructor with
parameters. The [measurements](../bench/history/2026_12_15_branch_fields/README.md)
show the cost of checking separate projection lambdas. Plain values and
constructors without parameters avoid that work. See also the
[ordering controls](0896_copattern_laws.md).

Can the projection checker reuse the split across branches while
retaining exactly the earlier clauses available at each source position?
This remains open for interleaved incomplete runs and nested patterns.
