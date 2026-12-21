# Retain parameter calls in inferred local record types

The second projection of a local dependent pair can have an inferred
type such as a pair of predicates on an order. Fully expanding both
predicates loses the common order argument before lossy unification
sees the witness. In a nested, deferred where signature expose a checked
call's record head first. For a completed eta record, quote the parameters
with the existing let readback. Keep the existing restrictions on faces,
trials and unfolding.

Retaining the outer family itself also solved the missing label of a
bundle when the family only mentioned its carrier. Agda 2.8.0 leaves
that label unresolved. The regression checks the recovered bundle by
reflexivity for a pair of named predicates and rejects both a bare
predicate and a pair built from the carrier and reflexive equality.
The failure at line 431 of TypeTopology's Ordinals.MultiplicationProperties
motivated this test.

See the [control measurements](../bench/history/2026_12_21_local_record_parameters/README.md).
