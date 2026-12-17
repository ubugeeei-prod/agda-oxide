# Keep recursive constructor fields out of projection inference

Agda 2.8.0 excludes recursive functions from projection likeness in
`Agda/TypeChecking/ProjectionLike.hs` (see `recursive` in the pinned
[Agda source](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/ProjectionLike.hs#L368)).
Our projection test already rejects a body that mentions its own head.
Leaving the candidate flag in place until that test runs also prevents
the evaluator from deferring a call.

In TypeTopology, J-∀-shift-selection passes a pair containing its own
recursive call to a function. Eagerly constructing that pair evaluates
the tail again before the consumer can inspect either field. K-AC-N
hits the depth limit during conversion.

When termination checking is disabled, exclude a plain singleton
clause from projection candidates if a named consumer receives a
constructor with a direct self call as a field. Inspect only the three
application spines and the leading binders. The walk charges argument
visits and never unfolds terms or follows solutions. This sufficient
test leaves direct loops, splitting clauses and normal termination
checking unchanged. Existing evaluator checks still decide whether
a pending call is allowed. No step or depth limit changes.

Agda 2.8.0 with double checking and the new native cases agree on
selecting the first field of a pair whose second field recurses.
Both reject an incorrect result and reject the definition when
termination checking is enabled. A separate native control demands
a direct loop and checks for a resource diagnostic. These are
executable tests. The [package measurements](../bench/history/2026_12_17_recursive_fields/README.md)
leave three InfinitePigeon files open.
