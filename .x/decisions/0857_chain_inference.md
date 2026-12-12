# Use the next type in a reasoning chain

At `82abfa3d`, the [corrected Cubical source](0705_square_endpoint_oracle.md#upstream-correction-and-remaining-inference-failures)
still failed at line 189. Inferring the intermediate type from a nested
pair in the first isomorphism specialized its family to the particular
fields supplied there. The next step gives the intended family explicitly.

Recognize a three-operand application whose last operand is another
three-operand use with the same operator name. For a dependent type
argument, continue planning after checking the type. If exactly two
ordinary, independent operands remain waiting, check the suffix first
and apply both checked terms in source order. The name comparison only
chooses a checking order. Both terms still have to check against their
respective domains. The suffix is checked once.

In the reduced case, Agda 2.8.0 with double checking and agx agree on
the nested pair and its computation by reflexivity. Changing the first
index to its successor or returning an equality proof instead of a
natural in the last step fails in both. See the [paired control](../bench/history/2026_12_12_chain_inference/README.md).

Together with [reciprocal level bounds](0854_local_level_bounds.md),
this lets all four agx evaluators check the 82 definitions of
Equiv.Properties at Cubical `f92da774`. The copy with the explicit
arguments from 0705 also passes. All four still reject the conflicting
corner at 195:74 in v0.9. Keep these two measurements separate.
