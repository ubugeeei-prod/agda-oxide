# Verify the Linearity example through completion

The [earlier check](2618_linear_or_affine_nr.md) of a different
modality left Linearity uncounted. Here Agda accepts the same
Linearity source in the pinned export. Allow more wall time for
each isolated process without changing the checker's resource limits.
Count only the completed checks with matching definition counts.

The [four measurements](../bench/history/2026_12_19_linearity_nr/README.md)
show why the first external timeout was insufficient. The high
resident memory cost remains an open performance issue.
