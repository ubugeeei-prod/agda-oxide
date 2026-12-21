# Infer local pair operations under first projections

Two definitions of the same relation can expose first projections
before conversion sees their pair arguments. A comparison of just
the projected values may leave the second field of a metavariable
unknown. In lossy mode, try the existing local operation inference
on both receivers when the common head is the relevant first
projection of their two-field eta record. Commit the trial only if
the receivers and the original equation both convert. Retain the
original clause inspection bound.

Agda 2.8.0 with double checking accepts the reduced example.
The focused native suites cover distinct relation names and reject
the bare pair with no corresponding operation. In reference mode
the product rule on proper closed intervals now checks 50 definitions
past line 279. Can the real analysis index import all these rules?

See the [control measurements](../bench/history/2026_12_21_projected_pair_operations/README.md).
