# Check hidden pair endpoints before their projections

In TypeTopology's concrete decreasing lists, the proof of the
singleton case compares two dependent pairs with the same list
but different decreasingness witnesses. Checking reflexivity of
the lists first let lossy comparison identify the entire pairs.

For a single-constructor relation with two indices, recognize an
application whose final proof follows two implicit endpoints and
whose result uses these endpoints in order. With one or two explicit
parameters before those endpoints, check each parameter in order
and let the existing application planner reach the target before
checking the final identifier. Keep the checks on the argument,
the result and all hidden obligations.

Agda 2.8.0 accepts the reduced case with distinct second components
and rejects the version with distinct first components at reflexivity.
The test checks both outcomes. The original source now checks all 500
definitions in every evaluation mode.

See the [control measurements](../bench/history/2026_12_21_projected_endpoint_targets/README.md).
