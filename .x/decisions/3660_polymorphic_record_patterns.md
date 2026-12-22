# Wait for a polymorphic map's record input

At 380:108 in Erased.Stability, an inferred family supplies the input
of a callback under a hidden erased binder. Opening the outer pair
left a flexible second field applied to the first projection. The
nested constructor then had no record type from which to read the
pattern directive.

Inspect the explicit domain under the hidden binder. While that
domain is flexible, defer the lambda to the ordinary replay path.
The next operand can then determine the input family. This works
whether the source spells out the implicit binder or leaves it out.
Replay still checks the directive and rejects runtime use of an
erased field.

All 15 reduced examples agreed on acceptance with Agda 2.8.0 with
double checking in all four modes. The focused suites, incremental
workspace check, 477 safe specifications and both Equality tactic
controls passed. Function-universe user CPU fell 1.0% in the first
round and rose 14.3% in the second. Mean instruction counts varied
by less than 0.1%. Other jobs shared this host.

The pinned reference check now finishes 3,019 definitions. Do the
other evaluators also finish within the default budget? Keep this
change separate from success accounting.

See the [control measurements](../bench/history/2026_12_23_polymorphic_record_patterns/README.md).
