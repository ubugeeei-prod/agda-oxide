# Projected datatype heads

Release builds A (bb38af040) and B (the [projection change](../../../decisions/2585_projected_datatypes.md))
agreed on the 77 recorded Cubical Mini paths and their definition
counts. No paths were added. All [eight alternating runs](controls.tsv)
of Foundations/HLevel/Base.agda checked 60 definitions with the
pinned src root, reference mode, one job, compact diagnostics and
default limits.

Mean user CPU time was 0.1550 and 0.1525 seconds at 0.01 second
resolution. Peak resident size rose from 39,141,376 to 39,223,296
bytes. Other checks ran concurrently.
