# Nested indices in cubical instance trials

The [nested index check](../../../decisions/2738_nested_instance_indices.md) rules out a constant product when a
varying cardinality occurs in a wrapped function type. Bishop.Weak
still reports a pending method at 48:16 and is excluded from coverage.

The [ABBA ABBA control](controls.tsv) checks Bishop.Manifest in fresh
release processes with one worker, compact diagnostics, the src root,
default limits and reference evaluation. Both builds report 114
definitions. Mean user time was 4.355 s at 199aa2283 (A) and 4.305 s
after the change (B). Peak RSS was 200,966,144 and 200,933,376 bytes
respectively. Other work overlapped the measurements.
