# Find refined clauses by position

A clause that an earlier one may refine is checked in its own context first.
Finding the last such clause compared every pair of clauses, which exhausted
the step budget for a function with 25,600 clauses.

An earlier clause can refine a later one where it has a constructor and the
later one has a variable, below the same constructors. That is a question
about positions, so the patterns of the earlier clauses are kept in one tree,
as in a discrimination tree, and each clause is looked up once. Maranget's
matrices ("Warnings for pattern matching", JFP 2007) specialize rows by
constructor in the same way.

A pattern whose name several constructors share is kept under all of them
together. Adding it under each multiplies with the depth of the pattern.

The former definition by pairs is the oracle of a randomized test.
[Measurements](../bench/history/2026_12_23_clause_and_import_growth/README.md).
