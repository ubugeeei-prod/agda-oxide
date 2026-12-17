# 2356. Recover a pair carried inside a constructor payload

In [sphere cohomology](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/ZCohomology/Groups/Sn.agda#L97),
the motive for the inner eliminator has both projections of a pair.
The other side of its equation wraps a binary constructor containing
the original pair and a point. The [unary rule](0912_wrapped_eta_pair.md)
only recognized the whole pair directly under the wrapper.

Inspect one additional binary constructor. Either operand may be the
source variable. Do not traverse arbitrary constructor trees or force
the other operand. Rename the entire result through the existing inverse
so a sibling depending on an out-of-scope variable blocks the solution.
The original projection order, eta, relevance and frozen-goal checks
still apply. Keep the one-layer retained-call view separate from the
full spine used by inversion.

The original checker left the motive open on the reduced example.
Agda 2.8.0 and the four Ag2O modes now agree on both projection orders
and reject an incorrect computation, a scope escape, distinct sources
and a duplicate projection. The colocated specification computes both
payload positions. It does not prove the implementation correct.

See [Cubical and performance checks](../bench/history/2026_12_17_cubical_tagged_pair/README.md).
