# Compare a projection in a rewrite pattern

The [four Calf controls](../2026_12_17_guarded_proofs/README.md) used
the pinned release compiler at f63a7300b (proof) and with the projection
matcher (project). Each ABBA group checked identical output.

In the [first group](controls.tsv), the baseline ran twice in 0.48 s and
the candidate took 1.17 and 0.48 s. The [repeat](repeat.tsv) took 0.48 s
twice before and 0.48 and 0.49 s after. Peak RSS across both groups was
89,505,792 bytes before and 89,227,264 after. No speedup is claimed.
