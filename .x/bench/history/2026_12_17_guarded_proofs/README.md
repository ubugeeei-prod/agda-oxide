# Guarded application of a local proof

Each release build checked the [four Calf inputs](inputs.txt) together with
the same include paths and options as the [proof domain controls](../2026_12_17_proof_domains/README.md).
The pinned builds of 1e204e1d2 (rigid) and the guarded binder change (args)
returned identical output throughout.

[Darwin time -l](controls.tsv) reported 0.55 and 0.59 seconds before,
1.15 and 0.53 seconds after. Mean user time was 0.49 seconds in both
pairs. Maximum RSS was 91,013,120 and 90,587,136 bytes respectively.
The first candidate took longer in elapsed time during concurrent checks.
