# Hidden instance tactics

[Eight reference processes](controls.tsv) ran Numeric.Rational.Properties
with one worker using A at `3cb4f9690` and B at `485707169` with
[instance tactics](../../../decisions/2701_instance_tactics.md).
Both checked 38 definitions in every process. Mean user CPU time
was 4.433 s and 4.403 s respectively. Peak RSS was 105,922,560
and 104,333,312 bytes. Other package checks ran concurrently.

Metaprogram (131), instance (150), expression (161), elaboration (151)
and both differential checks passed. A standalone read now succeeds.
The negative control no longer proves an unequal result.
