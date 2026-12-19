# 2769. Reconstruct nested pairs under a unary constructor

The finite set eliminator leaves the equation
`?m p.fst p.snd.fst p.snd.snd = wrap p`. Ordinary pattern inversion
knows how to read each of the three paths separately. The right side
still needs the whole receiver.

Expand just the single argument of a unary constructor, requiring
all three projections in order on the same in-scope variable. Check
the declared projections, eta and relevance at both levels. This
step runs outside rewriting and operand capture. Run the existing
assignment check on the complete spine and the expanded value.
The original postponed equation is still subject to conversion.

Agda 2.8.0 and the release checker infer the missing function in
the reduced example. Both reject a switched result, a missing
component and a component taken from another variable. See the
[control](../bench/history/2026_12_19_wrapped_nested_pairs/README.md).
