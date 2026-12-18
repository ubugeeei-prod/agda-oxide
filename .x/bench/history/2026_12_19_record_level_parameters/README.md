# Record level parameters in Cubical Mini

[Checking record arguments](../../../decisions/2601_record_level_parameters.md)
moves Data.Container.Instances.Map from a warning at line 14 to missing
Abstract-Container evidence at line 25. No path is added to the inventory.

Release builds A (4d1c49b45) and B (this change) produced identical
output for the 130 previously accepted Cubical Mini paths. The
[alternating controls](controls.tsv) checked 34 definitions in
Foundations/Equiv/Fibrewise.agda in fresh reference processes with one
job, compact diagnostics, the src root and default limits. Mean user CPU
times were 0.7075 and 0.7125 seconds at 0.01 second resolution. Maximum
resident sizes were 71,450,624 and 71,630,848 bytes. Other checks ran
concurrently. All 82 declaration tests and the mutual block differential
passed.
