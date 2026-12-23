# Keep the free suffix after a constructed middle field

A split in Graded.Heap.Typed.Reduction leaves a pair with a free
first field, a constructor applied to arguments in the second field
and an untouched suffix. The type of `sym B≡Gu` needs a projection
of that suffix. The fresh typed metavariable only received the head.

Use the existing rule for a fixed function when the middle field is
a constructed value with arguments. Both pairs must support eta with
relevant fields. Both tail projections must belong to their respective
pairs and the path must start from the same slot. Keep the checks on
operand capture and rewriting. Leave ordinary fresh metas and existing
spines alone.

The regression failed on the missing suffix before this change. It
also checks another owner, each wrong projection and both shorter and
longer paths. All 27 context cases and 9,044 tests in the incremental
check passed. The [specialization proof](3846_dependent_pair_suffix.md)
covers the dependent sum model.

See the [control measurements](../bench/history/2026_12_24_constructed_pair_middle/README.md).
