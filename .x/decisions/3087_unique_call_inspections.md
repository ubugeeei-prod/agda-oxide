# 3087. Reuse successful call inspections at the same binder level

The same calls can occur in several arguments below a binder. Extend
the existing bounded table for successful read-only comparisons to
unique inference. Match both input objects in their original order,
the same inspector, context and binder level. Preserve the replay bit
and the original level-zero restriction for lossy inference. Record
nothing on mismatch, retraction, new solutions or argument reads.

Does this also remove repeated work in parameterized ends? See the
[measurements](../bench/history/2026_12_21_unique_call_inspections/README.md).
