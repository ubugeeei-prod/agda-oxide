# 3019. Preserve free projections between indexed pair fields

A split can fix an index and a later witness by constructors over
other bound variables. For a fresh typed hole only, pass the free
fields in between and the canonical tail after the witness. Check
the eta record, both relevant fields, the owner and every path.
Keep the whole argument on failure, during capture or under rewriting.

The [shorter inverse](2971_copied_pair_tails.md) could not encode
the six projections in this tail. Extend the bounded binary path
encoding to depth eight. Preserve separate keys for neighboring
variables and reject all prefix collisions in either order. Test every
binary path at each supported depth and reject a ninth projection.

Can the same checks handle two successive indexed refinements? See the
[measurements](../bench/history/2026_12_21_indexed_pair_tails/README.md).
