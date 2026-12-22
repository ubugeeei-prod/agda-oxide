# 3505. Preserve calls in the iterative ordinal construction

Checking the iterative ordinal construction requires
three related changes in ordinary lossy inference.

* Extend the [selector rule](3499_projected_record_products.md)
  to a binary constructor already exposed as the first
  field on each side of a selector with two parameters.
  Check the field identity within each pair. The images
  still have to agree by ordinary conversion.
* In a nested inferred type, expose the function type
  before preserving its domain and codomain calls.
  Keeping the original predicate could let an ignored
  record label contribute to inference. Read back the
  two indices of a local lambda codomain under the
  [same guards](3360_inferred_relation_indices.md).
* While computing pruning support, retain a completed
  map repeated in the final index of a checked binary
  relation. The retained arguments may contribute
  additional variables. This can keep an input but
  cannot justify dropping a new one. Assignment and
  postponed constraints still use ordinary conversion.

Which of the remaining iterative set constructions
can now be checked under the same budget? See the
[measurements](../bench/history/2026_12_22_iterative_ordinal_calls/README.md).
