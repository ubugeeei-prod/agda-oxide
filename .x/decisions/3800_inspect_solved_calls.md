# Inspect deferred calls exposed by one solution

After [one solution read](3776_pending_pattern_calls.md), the same
completed function can appear on both sides. A syntactic comparison
misses arguments that agree only up to eta. The general conversion
then forces the two deferred results, even when their arguments
could have discharged the equation without solving anything.

Use the same inspection as the direct call comparison after the
syntactic test. Keep the original orientation. Only solving mode can
take this extra path. Inspection compares argument spines without
assigning metas. If a replay is required, fall back to ordinary
conversion. Failure to prove equality of inputs says nothing about
the equality of the outputs.

The regression test failed on the old path. In all four evaluators
the two orientations now leave the results deferred when the last
argument is eta-expanded. Distinct functions still force the images
and fail. An unconstrained argument unused by the body remains
unsolved even when the images agree. Check the pending equations
and depth after the comparisons.

The pinned Pisano example now reaches the last line of its last
proof. Both builds still exhaust the checker budget. Keep the
file outside coverage. What causes the extra memory use when
checking the final divisibility argument?

See the [control measurements](../bench/history/2026_12_23_inspect_solved_calls/README.md).
