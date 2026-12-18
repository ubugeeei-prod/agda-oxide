# Match opaque functions on empty eta records

The right unit rule in Calf compares the return postulate to a lambda
returning the unique unit constructor. [Argument comparison](2437_continuation_arguments.md)
left this undecided and prevented the required reduction.

For a defined record with eta and no projections the final argument
is unique. After checking the head and arity, compare all preceding
arguments against the original patterns. The result check already
restricts these patterns to repeats, so this cannot introduce bindings
under a fresh local. Keep other eta domains undecided.

The singleton regression checks both sides of the overlapping rule
choice against Agda 2.8.0. Rewriting, evaluation, unification and
declaration tests pass. See the [Calf measurements](../bench/history/2026_12_19_singleton_continuations/README.md).

When a record has fields, which projected arguments can be compared
without reconstructing their dependent types?
