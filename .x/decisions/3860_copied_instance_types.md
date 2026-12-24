# Compute the type of a copied instance once

[Decision 3299](3299_named_module_functions.md) keeps the names of module
arguments in the types of the copied members. A type that names a function does
not carry the function's result.

An instance search opens the type of every candidate again. If that type names a
record, each search computes the record's fields again. In
`Graded/Modality/Extended/K-not-allowed/No-erased-matches` of graded-type-theory,
one instance of `Extended-modality Trivial` took 22,705 steps per search, and the
module ran out of steps from `40b2129d0` on.

The copy of an instance now gets its unfolded type. Unfolding may take 65,536
steps (`instance_steps`). If that is not enough, the type keeps the names as
before. Unfolding took at most 22,666 steps in that module, once per copy.

Rejected variants:

- Naming only functions, or unfolding all members of a module applied to a
  record. Either accepts the module, but a small member of a record module then
  takes up to 20 times the steps (10,586 instead of 542 in the
  [example](../bench/history/2026_12_24_graded_regressions/README.md#names-are-still-useful)).
- Unfolding only types of up to 1,000,000 nodes. The module still ran out of
  steps. The type of this instance has 1,131,129 nodes as a tree and shares most
  of them.

Of the 171 members of `Extended-modality`, this instance alone decides whether
the module passes.
