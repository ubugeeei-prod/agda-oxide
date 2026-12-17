# Parse joined closing parts after a qualified operator

In Equality's `Function-universe`, `Eq.⟨ _≃_.to p ,_⟩` supplies the
first field of the equivalence constructor. The constructor belongs to
a module whose opening list omits it. The qualified head introduces
the two closing delimiters for this expression, but a lookup for an
unqualified operator containing both parts cannot find the constructor.

When ordinary name and section lookup find nothing, classify a token
with an internal hole as joined if each nonempty part belongs to the
current delimiter set and neither end is open. Supply no candidates.
Only the qualified head can match these parts in order. They cannot
start an unqualified operator. Keep the pattern grammar unchanged.

Agda 2.8.0 with double checking accepts the reduced pair example and
rejects an incorrect equality, a qualified suffix and a different
closing delimiter. All 29 operator cases pass. This is executable
conformance evidence. [The package check](../bench/history/2026_12_17_qualified_suffix/README.md)
still stops on an implicit argument in the next clause.
