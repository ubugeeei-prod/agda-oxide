# Transport enclosing arguments used by later rewrite proofs

The Rf determinism proof in NonCumulative.Ascribed.Soundness.Realizability
uses evidence indexed by two earlier rewrite endpoints. Looking only at
the immediately following equation changes one index and misses the other.

For non-reflexive rewrites in local definitions, include named arguments
of the remaining equations in the existing capture selection. The traversal
charges each visited expression to the checker budget. Retain the current
callee prefix and only pass a proof when its type changes.

Agda 2.8.0 with double checking and the release checker agree on the
two-index example and reject the shifted first index. The previous
checker left both indices unchanged. Abstraction, auxiliary,
elaboration and differential tests passed. The pinned Realizability
module checks 467 definitions. Mint.Completeness.Nat progresses from
line 278 to line 288, across an intervening with clause.

See the [control measurements](../bench/history/2026_12_18_later_rewrite_arguments/README.md).
