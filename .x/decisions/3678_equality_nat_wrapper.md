# Check Nat.Wrapper in Equality

Check Equality's Nat/Wrapper.agda as a root. The import through
Bag-equivalence completes within its normal budget after
[earlier bucket protection](3675_earlier_erasure_buckets.md).
At the binary wrapper the result type repeats variables from the
context. The proof supplied to the n-ary operator provides two mapped
projections and the empty tail of the vector. Use the
[nested inverse](3676_nested_pair_units.md) and
[mapped fields](3677_mapped_pair_fields.md) to infer the function.

Agda 2.8.0 accepted the pinned source. Reference, cached, native and
projection mode agree on 1,889 definitions with the default limits.
Does Nat.Binary also check when selected as the root? Count only
Nat.Wrapper in this increment.

See the [replay and cumulative inventory](../bench/history/2026_12_23_equality_nat_wrapper/README.md).
