# Opaque instance fields

[Eight fresh reference checks](controls.tsv) of Numeric.Rational.Properties
with one worker checked 38 definitions per run. A at `c3bd2d7d8`
and B with [sealed projection handling](../../../decisions/2704_opaque_instance_fields.md) averaged 4.045 and
4.040 seconds of user CPU, peaking at 104,136,704 and 104,366,080
bytes RSS. The oracle ran concurrently.

Definitions (60), metaprograms (135), reflection differential (1),
instances (150) and elaboration (151) passed. Structures.n-Type
reaches the dependent pair example at line 328 and remains uncounted.
