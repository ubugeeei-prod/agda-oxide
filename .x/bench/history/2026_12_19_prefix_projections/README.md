# Delayed prefix projections

Release A (`3ebadc061`) and B (the [prefix change](../../../decisions/2575_checked_prefix_projections.md))
checked the pinned PS-Lenses FilterExample.agda with both manifest roots,
reference mode, compact diagnostics, one job and the default limits.
The [eight fresh processes](controls.tsv) all returned 457 definitions.
Mean user CPU went from 1.1775 to 1.1800 seconds and peak resident
size from 215,023,616 to 215,072,768 bytes. Other work ran concurrently.
