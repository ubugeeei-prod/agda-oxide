# Inferring local aliases of projections

The release builds before (`fieldScope`, 28cc899d4) and after
(`inferProj`) inferring the entire projection checked TypeTopology
`Groups.Image` and `Groups.Kernel` together in fresh processes. Both
used the manifest source root, reference evaluation, one job and compact
diagnostics. The harness required byte-identical output for both roots.

[First run](controls.tsv) and [repeat](repeat.tsv) use ABBA order.
Wall times ranged from 1.20 to 1.31 s before and 1.19 to 1.24 s after.
Peak RSS reached 126,861,312 and 127,696,896 bytes respectively. Retired
instructions overlap. These short runs establish no speedup.
