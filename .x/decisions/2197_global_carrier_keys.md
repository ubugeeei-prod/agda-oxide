# Check carrier keys before trying global instances

A registered instance for `C Set` was silently selected for
`C (Set → Set)` when the class parameter was irrelevant. Agda 2.8.0
rejects this search in both directions. It still accepts a directly
supplied witness or a local instance argument, since the underlying
types are definitionally equal by irrelevance.

The distinction comes from
[Agda's instance lookup](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/InstanceArguments.hs#L256-L257)
and the [keys assigned by splitTermKey](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/DiscrimTree.hs#L113-L193).
A global candidate has a rigid sort or function key even for an
irrelevant argument. Keep the existing class table and inspect only
these conflicts during lookup. Comparison for overlap specificity
continues to use conversion.

Require the same defined, unsealed class and a checked universe
domain at the conflicting argument. For the query, the head of an
applied or projected local remains rigid. For the candidate, keep
only the bare local case. Skip unknown keys, hidden definitions,
rewriting and operand capture. Charge for each pair examined and
for each binder skipped while checking the domain. Neither walk
retains a list.

The filter does not replace typed comparison. Restricting that
comparison to path heads accepted an ambiguous postulated relation
with both a direct instance and a pointwise wrapper. Keep the
reduced counterexample in the test suite.

[Verification and costs](../bench/history/2026_12_16_global_carrier_keys/README.md)
