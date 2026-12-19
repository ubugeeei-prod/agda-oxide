# 2834. Track both endpoint faces through joins and meets

The projected composition at PinSn line 271 has extent
`(i ∨ ~ i) ∨ (~ i ∧ i)`. Both endpoints are present and the
uniform part along i is empty. The [join traversal](2171_repeated_endpoint_joins.md)
declined the meet.

For a lattice expression over the fresh coordinate and its complement,
compute a two-bit set of covered endpoints by union and intersection.
This calculation only decides eligibility for the existing transport
rule. It does not equate the boundary with the full interval. Reject
other leaves and preserve the shared allowance of 31 internal nodes.
Exhaustion invalidates the result even if a previous subtree already
covered both endpoints.

The reduced example transports a circle element across the composition.
A different target element is still rejected. The full PinSn equality
still needs a computation on a parameterized higher inductive type. See the
[control](../bench/history/2026_12_20_cubical_endpoint_meets/README.md).
