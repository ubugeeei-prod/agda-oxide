# Delay a record binder on a blocked domain

The [Calf controls](../2026_12_17_guarded_proofs/README.md) compare
release builds of e31a45cb8 (tagged) and the record binder change (pair).
The latter includes the module rename in e4eadef26. Each ABBA group
checked identical output.

The [first group](controls.tsv) took 0.49 and 0.48 seconds before,
0.48 seconds twice after. The [repeat](repeat.tsv) took 0.48 seconds
throughout. Peak RSS across both groups increased from 89,178,112 to
89,473,024 bytes. These controls measure overhead on existing successes.
