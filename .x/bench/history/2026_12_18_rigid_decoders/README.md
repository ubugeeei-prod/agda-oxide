# Pruning below a decoder

The [four Calf controls](../2026_12_17_guarded_proofs/README.md)
compare the pinned release builds of e97a39064 (constant) and this
change (decoder). Both ABBA groups checked identical output.

The [first group](controls.tsv) elapsed times were 0.48 and 0.49 seconds
before, 1.27 and 0.50 after. The [repeat](repeat.tsv) took 0.50 seconds
throughout. Peak RSS across both groups rose from 89,604,096 bytes to
89,899,008. The first candidate observation was slower.
