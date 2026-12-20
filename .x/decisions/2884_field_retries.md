# 2884. Reuse completed function field comparisons during settlement

Homology spends over eight million steps rechecking a single
multiplication law while another field of the same record is still
pending. A repeat visit to the same field of an unchanged obligation
checks the same equation under additional assignments. Substitution
preserves a completed equality.

Keep at most sixteen witnesses within one settlement. Identify a
field by physical parent obligation and the nonzero sequence of its
constructor positions. Append six bits per index and disable reuse on
overflow. Keep only successful comparisons against a function type
that spent at least 16,384 steps, assigned nothing, kept the same
postponed list and crossed no retraction. Check the retraction count
again on use. Restrict this to Cubical lossy checking without capture
or rewriting. A hit charges a step. The traversal still checks quantity,
adopts new field obligations and visits other fields.

Tests cover pending equations, assignments, retractions, distinct
parents, path overflow and failed comparisons. Comparisons of group
laws at different positions still dominate the rest of Homology. See the
[measurements](../bench/history/2026_12_20_cubical_homology_fields/README.md).
