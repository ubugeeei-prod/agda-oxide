# Reflected member types

The [two ABBA comparisons](controls.tsv) use release builds of
`a7886ad47` (A) and the member prefix change (B). Each fresh reference
process checked Cubical Mini's `Data.Reflection.Instances.Discrete`
with the manifest source root, one job, compact diagnostics and
default limits. All returned 353 definitions.

Mean user CPU time was 3.740 s for A and 3.725 s for B. Peak RSS was
178,896,896 and 179,044,352 bytes respectively. Both differences are
within observed run variation. This control adds no package paths.
